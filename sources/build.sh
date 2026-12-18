#!/usr/bin/env bash
# Run from anywhere. Each named source directory is an independent AMS article.
set -euo pipefail
cd "$(dirname "$0")"
base=$(cd .. && pwd)
export SOURCE_DATE_EPOCH=1797552000 FORCE_SOURCE_DATE=1 TZ=UTC
mkdir -p "$base/pdf" "$base/tex"
if [ "$#" -eq 0 ]; then set -- criteria fourier spectrum thirds prefixes geometry process; fi
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
for n in "$@"; do
    case "$n" in
        criteria|fourier|spectrum|thirds|prefixes|geometry|process) ;;
        *) echo "Unknown article $n" >&2; exit 2 ;;
    esac
    build="$scratch/$n"
    mkdir "$build"
    cd "$base/sources/$n"
    # Only the two source files are inputs to the standalone build.
    cp main.tex byline.tex "$build"
    cd "$build"
    if ! latexmk -norc -pdf -file-line-error -halt-on-error -interaction=nonstopmode main.tex >latexmk.log 2>&1; then
        tail -40 latexmk.log >&2
        exit 1
    fi
    if grep -nE 'Warning|warning [(]|Underfull|Overfull|Missing character|undefined references|multiply defined' main.log; then
        echo "Review the final TeX diagnostics for $n" >&2
        exit 1
    fi
    cp main.pdf "$base/pdf/$n.pdf"
    # GNU tar. No PDF, working log or local path in the source archive.
    tar --format=ustar --owner=0 --group=0 --numeric-owner --mode=0644 \
        --mtime="@$SOURCE_DATE_EPOCH" -cf - main.tex byline.tex |
        gzip -n -9 > "$base/tex/$n.tar.gz"
    printf '%-10s ' "$n"
    pdfinfo main.pdf | grep '^Pages:'
done
