#!/usr/bin/env python3
"""Check the standalone PDF pages against the volume, including text, rendering and links."""
from pathlib import Path
import re
import subprocess
import sys

import pymupdf as pdf

sys.dont_write_bytecode = True
from catalogue import TITLES, require
from publication import AUTHOR, EDITION

ROOT = Path(__file__).resolve().parents[1]
PDF = ROOT/"pdf"
PAGES = {n: len(pdf.open(PDF/(n+".pdf"))) for n in TITLES}
NAME = dict(criteria="RandomSeries.square_integrability", fourier="Astra.sahlsten",
            spectrum="axis_spectrum", thirds="Translate.two_thirds_power", prefixes="beta_counts",
            geometry="spectrum_or_interior", process="information_limit")


def links(page, offset=0):
    result = []
    for a in page.get_links():
        rect = a["from"]
        require(not rect.is_empty and page.rect.contains(rect), "Link outside paper")
        key = tuple(rect)
        if a["kind"] == pdf.LINK_URI:
            uri = a["uri"]
            require(uri.startswith("https://") and ".invalid/" not in uri, f"Unexpected URI {uri}")
            item = (uri, key)
        else:
            require(0 <= a["page"] < len(page.parent), "Missing link destination")
            target = page.parent[a["page"]]
            require(target.rect.contains(a["to"]), "Destination outside paper")
            item = (a["page"]+offset, key + tuple(a["to"]))
        result.append(item)
    return result


def page_checks(doc):
    require(doc.metadata["author"] == AUTHOR, f"Wrong PDF author in {doc.name}")
    require(AUTHOR.upper() in doc[0].get_text().upper().splitlines(),
            f"Missing visible byline in {doc.name}")
    for p in doc:
        text = p.get_text()
        require(len(text.strip()) > 500, f"Unexpected short page {p.number+1}")
        require(not re.search(r"[\x00-\x09\x0b-\x1f\x7f\ufffd\ue000-\uf8ff]|\?\?", text),
                f"Control or replacement character or unresolved label on page {p.number+1}")
        for x,y,r,b,*_ in p.get_text("blocks"):
            require(50 <= x < r <= p.rect.width - 50 and 35 <= y < b <= p.rect.height - 35,
                    f"Text outside print margins on page {p.number+1}")
    data = subprocess.check_output(["pdffonts",doc.name],text=True)
    rows = data.splitlines()[2:]
    require(rows and all("Type 3" not in r and re.search(r"yes\s+yes\s+yes\s+\d+\s+\d+\s*$",r)
                        for r in rows), f"Non-outline font or missing Unicode map in {doc.name}")
    return len(rows)


def main():
    volume = pdf.open(PDF/"collection.pdf")
    require(volume.metadata["title"] == "Exact sums and random series", "Missing collection title")
    fontcount = page_checks(volume)
    toc = volume.get_toc()
    require(all(0 < n <= len(volume) for _,_,n in toc), "Bad bookmark")
    require(len(volume) == 3+sum(PAGES.values()) and len(toc) == 10+sum(len(pdf.open(PDF/(name+".pdf")).get_toc()) for name in TITLES), "Wrong page or outline count")
    lookup = {}
    offset, starts = 3,[]
    for key in TITLES:
        lookup[key]=offset
        offset+=PAGES[key]
    offset=3
    for index, (name,title) in enumerate(TITLES.items(),1):
        with pdf.open(PDF/(name+".pdf")) as article:
            require(len(article) == PAGES[name] and article.metadata["title"] == title,
                    f"Paper title or length mismatch for {name}")
            page_checks(article)
            metadata = (ROOT/"metadata"/(name+".txt")).read_text()
            require(f"Comments\n{len(article)} pages." in metadata, f"Wrong page count for {name}")
            urls = {link.get("uri") for page in article for link in page.get_links()}
            require(EDITION+"INDEX.md#"+name in urls and EDITION+"VERIFICATION.md" in urls,
                    f"Missing link from {name} to its proofs")
            require([1,f"{index:02d}  {title}",offset+1] in toc, f"Missing bookmark for {name}")
            require(NAME[name] in "\n".join(p.get_text() for p in article),
                    f"Unsearchable formal identifier in {name}")
            starts.append(offset)
            for j, original in enumerate(article):
                merged = volume[offset+j]
                require(original.get_text()==merged.get_text(), f"Text mismatch in {name} page {j+1}")
                require(original.get_pixmap(colorspace=pdf.csRGB,annots=False).digest ==
                        merged.get_pixmap(colorspace=pdf.csRGB,annots=False).digest,
                        f"Rendering mismatch in {name} page {j+1}")
                left,right = links(original,offset),links(merged)
                if j:
                    head=[b for b in original.get_text("blocks") if b[3]<78 and b[2]-b[0]>105]
                    require(len(head)==1, "Missing header")
                    left.append((0,tuple(head[0][:4])+(0,0)))
                if j >= len(article)-3:
                    for tgt, tit in TITLES.items():
                        if tgt==name:
                            continue
                        for rect in original.search_for(tit):
                            left.append((lookup[tgt],tuple(rect)+(0,0)))
                require(len(left) == len(right), f"Link count mismatch in {name} page {j+1}")
                for (dest,a),(dest2,b) in zip(left,right):
                    require(dest == dest2 and len(a) == len(b) and
                            all(abs(x-y)<0.001 for x,y in zip(a,b)),
                            f"Link position or target mismatch in {name} page {j+1}")
            offset += len(article)
    require(sorted(a["page"] for a in volume[0].get_links() if a["kind"] == pdf.LINK_GOTO) == starts, "Wrong first-page links")
    for p in range(3):
        links(volume[p])
    internal = sum(a["kind"] == pdf.LINK_GOTO for p in volume for a in p.get_links())
    urls = [a["uri"] for p in volume for a in p.get_links() if a["kind"]==pdf.LINK_URI]
    print(f"Verified the visible byline and PDF author on the cover and all {len(starts)} articles.")
    print(f"All {len(starts)} articles match the volume in text, page rendering at 72 dpi and link destinations.")
    print(f"{len(volume)} pages, {len(toc)} bookmarks, {internal} internal links, {len(urls)} web links to {len(set(urls))} distinct URLs.")
    print(f"All {fontcount} fonts in the collection are embedded outline subsets with Unicode maps.")
    print("No control characters, unresolved labels or content blocks outside the print margins.")
    print("The URL check compares link targets. It does not test website availability.")


if __name__ == "__main__":
    main()
