"""Typeset the review papers with Python 3.11+, Pandoc 3.9 and Tectonic 0.17."""
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
TEMP = HERE.parent / "tmp" / "typeset"
PDF = HERE.parent / "output" / "pdf"
PAPERS = {
    "families": ("Torus-families", "families.tex", None, None),
    "125": ("Torus-125", "prime-cubes/appendix-125.md",
            r"I\quad Appendix", "The exceptional width 125"),
    "ternary": ("Torus-ternary", "ternary/paper.md",
                r"II\quad Powers of three", "Least periods at widths 81 and 243"),
}


def convert(path, series, title):
    raw = path.read_text("utf8").lstrip()
    raw = re.sub(r"^#+ [^\n]+\n", "", raw, count=1)
    if path.name == "appendix-125.md":
        raw = raw[raw.index("This appendix uses"):]
    if path.name == "paper.md":
        raw = raw[raw.index("## Abstract"):]
    # The standalone PDF does not resolve source-relative links.
    # Readers can follow all file and line links in the Markdown edition.
    raw = re.sub(r"\[([^\]\n]+)\]\((?!https?://)[^)\n]+\)", r"\1", raw)
    body = sp.check_output(["pandoc", "-f", "markdown+tex_math_dollars+pipe_tables-implicit_figures-smart",
                            "-t", "latex", "--wrap=none", "--syntax-highlighting=none"],
                           input=raw.encode()).decode().replace("\r\n", "\n")
    body = re.sub(r"\\(?:sub)*section\{(.+?)\}\\label\{([^}]+)\}", r"\\section{\1}\\label{\2}", body)
    body = body.replace(r"\begin{verbatim}", r"{\footnotesize" + "\n" + r"\begin{verbatim}")
    body = body.replace(r"\end{verbatim}", "\\end{verbatim}\n}")
    if path.name == "appendix-125.md":
        body = body.replace(r"\section{8. Reproducing", r"\newpage\section{8. Reproducing")
    return (r"\def\paperTitle{" + title + "}\n" + r"\def\seriesTitle{" + series + "}\n" +
            r"""
\input{review-style.tex}
\setcounter{secnumdepth}{-1}
\makeatletter
\renewcommand\section{\@startsection{section}{1}{0pt}{-2ex plus -.5ex minus -.3ex}
  {.6ex plus .1ex}{\normalfont\large\sffamily\bfseries\color{teal}}}
\makeatother
\begin{document}
\mast{\paperTitle}
""" + body + "\n" + r"\end{document}" + "\n")


def render(key):
    name, file, series, title = PAPERS[key]
    base = TEMP / key
    base.mkdir(exist_ok=True, parents=True)
    target = base / (name + ".tex")
    if series:
        target.write_text(convert(HERE / file, series, title), "utf8")
    else:
        shutil.copyfile(HERE / file, target)
    shutil.copyfile(HERE / "review-style.tex", base / "review-style.tex")
    sp.run(["tectonic", "--keep-logs", target.name], cwd=base, check=True)
    PDF.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(target.with_suffix(".pdf"), PDF / (name + ".pdf"))


if __name__ == "__main__":
    for key in sys.argv[1:] or PAPERS:
        render(key)
