#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798329600 FORCE_SOURCE_DATE=1 TZ=UTC
export TEXMFVAR="$PWD/texcache" TEXMFCONFIG="$PWD/texconfig" TEXMFOUTPUT="$PWD"
for i in 1 2; do pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex > "pass$i.log" 2>&1; done
sha256sum main.pdf
