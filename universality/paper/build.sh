#!/bin/sh
# Typesets the paper: ./build.sh  (needs a TeX distribution with latexmk)
cd "$(dirname "$0")" || exit 1
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build paper.tex > build.log 2>&1 || { tail -30 build.log; exit 1; }
grep -n 'undefined\|Overfull\|multiply' build/paper.log
cp build/paper.pdf ../S_combinator_universal.pdf
