#!/usr/bin/env python3
"""Build the reader's guide and the bookmarked preprint volume from standalone PDFs."""
import collections
import os
from pathlib import Path
import re
import tempfile
import subprocess
import sys

import pymupdf as pdf

BASE = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(BASE / "checks"))
from catalogue import TITLES, require

GUIDE_COUNT = 3
OUT = BASE / "pdf"
BUILD = None
TAG = "https://article.invalid/"


def guide(starts):
    BUILD.mkdir(parents=True, exist_ok=True)
    (BUILD / "starts.tex").write_text("".join(
        "\\newcommand{\\start" + key + "}{" + str(page + 1) + "}\n"
        for key, page in starts.items()))
    env = os.environ.copy()
    env.update(SOURCE_DATE_EPOCH="1797552000", FORCE_SOURCE_DATE="1", TZ="UTC")
    env["TEXINPUTS"] = str(BUILD) + os.pathsep + env.get("TEXINPUTS", "") + os.pathsep
    cmd = ["pdflatex", "-file-line-error", "-interaction=nonstopmode", "-halt-on-error",
           "-output-directory=" + str(BUILD), "guide.tex"]
    with (BUILD / "build.log").open("wb") as log:
        for _ in range(2):
            subprocess.run(cmd, check=True, stdout=log, cwd=BASE / "guide", env=env)
    log = (BUILD / "guide.log").read_text()
    issues = re.findall(r"^.*(?:Overfull|Warning|Missing character|undefined references).*$", log, re.M)
    require(not issues, "\n".join(issues))
    intro = pdf.open(BUILD / "guide.pdf")
    require(len(intro) == GUIDE_COUNT, "Guide page count changed")
    return intro


def relink(source, volume, start, starts):
    outgoing = []
    for num, page in enumerate(source):
        dest = volume[start + num]
        for link in page.get_links():
            uri = link.get("uri", "")
            action = {"from": link["from"]}
            if uri.startswith(TAG):
                action.update(kind=pdf.LINK_GOTO, page=starts[uri[len(TAG):]], to=pdf.Point(0, 0))
            elif uri.startswith(("https://","http://")):
                action.update(kind=pdf.LINK_URI, uri=uri)
            else:
                n = link.get("page", -1)
                require(0 <= n < len(source), f"Unresolved link in {source.name} page {num+1} {link}")
                action.update(kind=pdf.LINK_GOTO, page=start+n, to=link.get("to", pdf.Point(0,0)))
            dest.insert_link(action)
            outgoing.append((start+num, action.get("uri",action.get("page"))))
    return outgoing


def main():
    with tempfile.TemporaryDirectory(prefix="series-guide-") as tmp:
        assemble(Path(tmp))


def assemble(folder):
    global BUILD
    BUILD = folder
    sources = {name:pdf.open(OUT / (name+".pdf")) for name in TITLES}
    starts = {}
    offset = GUIDE_COUNT
    for name, doc in sources.items():
        starts[name] = offset
        offset += len(doc)
    intro = guide(starts)
    volume = pdf.open()
    volume.insert_pdf(intro, links=False)
    outline = [[1, "Contents", 1], [1, "What the thresholds measure", 2],
               [1, "How the proofs fit together", 3]]
    for i, (name, doc) in enumerate(sources.items(), 1):
        require(len(volume) == starts[name], "Page offset mismatch")
        volume.insert_pdf(doc, links=False)
        outline.append([1, f"{i:02d}  {TITLES[name]}", starts[name]+1])
        for depth, title, p in doc.get_toc():
            require(1 <= p <= len(doc), "Invalid bookmark")
            outline.append([depth+1, title, p+starts[name]])
    expected = relink(intro, volume, 0, starts)
    for name, doc in sources.items():
        expected.extend(relink(doc, volume, starts[name], starts))
    added = 0
    for name, doc in sources.items():
        start = starts[name]
        for num,page in enumerate(doc):
            outpage = volume[start+num]
            if num:
                head = [b for b in page.get_text("blocks") if b[3]<78 and b[2]-b[0]>105]
                require(len(head)==1, f"Missing running head on {name} p. {num+1}")
                outpage.insert_link(dict(kind=pdf.LINK_GOTO, page=0, to=pdf.Point(0,0),
                                           **{"from":pdf.Rect(head[0][:4])}))
                expected.append((start+num,0))
            if num >= len(doc)-3:
                for target, title in TITLES.items():
                    if target==name:
                        continue
                    for rect in page.search_for(title):
                        outpage.insert_link(dict(kind=pdf.LINK_GOTO, page=starts[target],
                                                   to=pdf.Point(0,0), **{"from":rect}))
                        expected.append((start+num,starts[target]))
                        added+=1
    require(added>=13, "Missing companion links")
    print(f"Added {added} links from the bibliographies to companion papers.")
    volume.set_toc(outline, collapse=1)
    volume.set_metadata(dict(title="Exact sums and random series", author="Elad Cohen",
                             subject="Entropy, Fourier decay and the geometry of expansions. Seven preprints."))
    output = OUT / "collection.pdf"
    volume.save(output, deflate=True, garbage=4, no_new_id=True)
    with pdf.open(output) as rebuilt:
        require(len(rebuilt) == offset, "Incorrect final page count")
        require(rebuilt.get_toc() == outline, "Bookmark mismatch")
        actual = [(i, l.get("uri",l.get("page"))) for i, p in enumerate(rebuilt)
                  for l in p.get_links()]
        require(collections.Counter(expected) == collections.Counter(actual), "Broken internal or external link")
        require(sorted(j for i, j in actual if i == 0 and isinstance(j, int)) == sorted(starts.values()), "Broken table of contents")
        require(all(TAG not in str(j) for _,j in actual), "Placeholder URL survived")
        for name, doc in sources.items():
            for j in range(len(doc)):
                require(rebuilt[starts[name]+j].get_text() == doc[j].get_text(),
                        f"Page text mismatch for {name} page {j+1}")
        print(f"Collection of {len(sources)} papers, {len(rebuilt)} pages, {len(outline)} bookmarks, "
              f"{len(actual)} links. Destinations and page text verified.")
        for name in TITLES:
            i = starts[name]
            print(f"{i+1:3d}–{i+len(sources[name]):3d}  {TITLES[name]}")


if __name__ == "__main__":
    main()
