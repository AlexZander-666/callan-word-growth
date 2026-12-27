# A word rule for each Callan growth operation on 23-1-4 avoiders

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Statement and evidence index](INDEX.md) · [Lean entry point](lean/P32.lean)

Given a word and one specified root interval, which child does the Beaton–Britt bijection assign to it? For example the first two singleton intervals at 123 give 1423 and 1324 in that order. Swapping these two and their inverse keys preserves both the set and every round trip. Theorem 1 specifies the individual edges for all lengths, including the separate operation of adjoining a leaf.

The test compares signed sums of contributions from pairs of positions. At the minimum of the shared interval one scan uses a strict bound and the other an inclusive bound. Candidate orders can be tried exhaustively. The paper gives an upper bound of O(N! N⁴) operations and O(N) words of working storage for the word algorithms. N is the longer length.

## Try an edge

Use Python 3.12 from the repository root.

```sh
cd tests
python3 -B - <<'PY'
import direct, select_word
for engine in (direct, select_word):
    assert engine.child((1,2,3), (1,1)) == (1,4,2,3)
    assert engine.parent((1,4,2,3)) == ((1,2,3), (1,1))
    assert engine.parent(()) is None
PY
```

The input contract is an avoiding permutation of 1 through n and, for a forward query, a legal key. Keys are 'leaf' and one-based (a,j). Positions in code are zero-based. The two modules use exhaustive and prefix-filtered search respectively. The tree oracle in tests/reference.py is used for independent comparisons only.

## Verify a clean checkout

Start in the root of a fresh checkout or extracted archive. Install the Lean toolchain in lean/lean-toolchain, Bash, Python 3.12 and GNU core utilities. There are no external Lean packages. Standard library objects come with the pinned toolchain. On Linux the following run uses one Lean worker. The caller can also pin it to one available CPU with taskset.

```sh
sha256sum --strict -c SHA256SUMS
bash scripts/verify.sh
```

The script requires lean/.lake and build-record to be absent. It checks the source inventory, rebuilds, regenerates the declaration list, audits Lean types and transitive axioms, compiles Claim.lean, replays modules individually with leanchecker, then checks the Python examples and edge comparisons. Logs appear in build-record. With the evidence commit present it also checks the recorded hashes and compares the full type and axiom output and module list. Timing fields in independent runs can differ. To repeat, use another fresh copy. For paper compilation run `bash paper/build.sh` in a separate copy with pdfLaTeX and the packages listed in main.tex. A different TeX installation may change the PDF bytes.

## Authorship and terms

Bowen Zuo coordinated the research and Xiaojuan Luo supervised the mathematical direction. Bowen Zuo provided the ideas, decisions and methods. AI assisted with writing code and preparing the manuscript. 由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。

Copyright 2026 Bowen Zuo and Xiaojuan Luo. Original code, tests and verification scripts are licensed under [Apache-2.0](LICENSE). The paper, including its TeX source, is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party papers are cited by link and are not distributed with this repository.
