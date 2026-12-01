# An exact certificate for the eleven-point powerset partition game

## Problem Statement

Partition all nonempty subsets of a nonempty finite set into $m$ nonempty blocks. Pick the first point freely. At each later move, choose a point from a member disjoint from the chosen points whose block has some member meeting them. Wiesner asks whether there is a terminal play activating at least $\lceil m/2\rceil$ blocks. [MathOverflow 455120](https://mathoverflow.net/questions/455120)

## Main Result

The conjecture holds for every ground set of size at most eleven. The certificate proves the remaining cases, with eleven points and 25 through 61 blocks. [Ten-point result](https://github.com/Thaumy810975/powerset-partition-game-ten) · [Few-block result](https://github.com/Thaumy810975/powerset-partition-terminal-covers) · [Many-block result](https://github.com/Thaumy810975/powerset-partition-game-density)

## How to Verify

Compile with `c++ -std=c++20 -O3 verify.cpp -o verify` and run `./verify`. Compare the output with [certificate.txt](certificate.txt), ending in `PASS: all eleven-point cases with 25 through 61 blocks`. The optional `./verify --direct` mode independently counts candidate witness sets by direct submask enumeration and returns the same certificate. The [English PDF](proof.pdf), [LaTeX source](proof.tex) and [Chinese proof](中文证明.md) give the argument. Rebuild the PDF with `tectonic proof.tex`.

## Proof Overview

A hypothetical counterexample permits only short plays, limiting the total number of witnesses for moves. A smallest cover by reachable terminal sets tags each point and assigns a common signature to every block. Within each profile, an injection bounds how many subsets may lie within a given distance of a block union. These bounds rule out most profiles. The remaining cases use exact block allocation, overlap between candidate unions, or fifteen forced singleton blocks.

## AI Assistance Disclosure

Zhang Weizhi (Capital Medical University) directed the project. OpenAI Codex developed the proof, wrote and ran the checker, and drafted the materials. The certificate uses exact integers with no external solver. Independent human review has not been recorded.

The code is under the [MIT license](LICENSE). The notes, PDF and public certificate are under [CC BY 4.0](LICENSE-CC-BY-4.0.txt).
