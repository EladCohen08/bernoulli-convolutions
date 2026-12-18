"""Compare the submission sources, abstracts and links without running TeX or Lean."""
from pathlib import Path
import re
import tarfile

from catalogue import BASE, TITLES, require

REPO = "https://github.com/EladCohen08/exact-sums"
EDITION = REPO + "/blob/review-2026-12-18/"


def paper(key, title, index):
    source = BASE/"sources"/key
    text = (source/"main.tex").read_text(encoding="ascii")
    metadata = (BASE/"metadata"/(key + ".txt")).read_text(encoding="ascii")
    with tarfile.open(BASE/"tex"/(key + ".tar.gz"), "r:gz") as archive:
        require(sorted(archive.getnames()) == ["byline.tex", "main.tex"], f"Unexpected files in {key}")
        for member in archive:
            require(member.isfile() and archive.extractfile(member).read() == (source/member.name).read_bytes(),
                    f"Source mismatch in {key}/{member.name}")
    require(text.count(r"\input{byline.tex}") == 1 and r"\section*{AI use declaration}" in text,
            f"Missing byline input or disclosure in {key}")
    require(metadata.splitlines()[1].replace(r"\'e","é") == title, f"Metadata title differs in {key}")
    abstract = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", text, re.S)
    require(abstract and " ".join(abstract[1].split()) == metadata.split("Abstract\n")[1].split("\n\n")[0],
            f"Metadata abstract differs in {key}")
    require(f'<a id="{key}"></a>' in index and EDITION+"INDEX.md\\#"+key+"}" in text
            and EDITION+"VERIFICATION.md}" in text, f"Proof links missing in {key}")
    for target in re.findall(re.escape(EDITION)+r"([^}]+)", text):
        require((BASE/target.split(r"\#")[0]).is_file(), f"Missing supplement in {key}: {target}")
    cited = {k.strip() for group in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", text)
             for k in group.split(",")}
    bib = re.findall(r"\\bibitem\{([^}]+)\}", text)
    require(len(bib)==len(set(bib)), f"Duplicate bibliography entry in {key}")
    require(cited==set(bib), f"Citations and bibliography differ in {key}: {cited ^ set(bib)}")
    return len(bib)


def main():
    index = (BASE/"INDEX.md").read_text()
    count = sum(paper(key, title, index) for key, title in TITLES.items())
    print(f"Verified {len(TITLES)} source archives, titles, abstracts, disclosures, proof links "
          f"and {count} cited bibliography entries.")


if __name__ == "__main__":
    main()
