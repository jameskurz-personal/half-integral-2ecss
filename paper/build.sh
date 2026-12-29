#!/bin/sh
# Build with pdfLaTeX and BibTeX, checking the final pass and the bibliography.
set -eu
cd "$(dirname "$0")"
run() {
    pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null || {
        tail -40 main.log
        exit 1
    }
}
run
bibtex -terse main
run
run
run
if grep -nE '^!|Warning|undefined|multiply defined|Rerun to get|Overfull|Underfull|Missing character' main.log ||
   grep -nE 'Warning--|error message' main.blg; then
    exit 1
fi
grep '^Output written' main.log
rm -f main.aux main.blg main.out main.toc
echo 'clean build'
