# Simultaneous minima for five-mark difference triangle sets

Verification materials for [Matthew Ayers, *Simultaneous minima for five-mark difference triangle sets*, aiXiv:2612.04734v1](https://aixiv.online/abs/2612.04734) (14 December 2026). [Author ORCID](https://orcid.org/0009-0005-3721-4410)

## What the proof establishes

A family of $n$ five-mark rulers has $10n$ positive distances. They must all be distinct across the family. The scope $D$ is the longest ruler and $S$ is the sum of the ruler lengths.

[Theorem 1](https://aixiv.online/pdf/2612.04734v1#page=1) gives simultaneous minima for $n = 10 \cdot 41^a \cdot 61^b$, where $a$ and $b$ are any nonnegative integers. The construction attains $D=10n$ and $S=9n^2+3n/2$. See [MixedFive.simultaneous](MixedFive.lean#L970) for the exact statement.

[Page 3](https://aixiv.online/pdf/2612.04734v1#page=3) addresses the question at the end of [Section 8 of Orden’s revised preprint](https://doi.org/10.5281/zenodo.25180008). Along the exact family, $S/(11n^2)=9/11+3/(22n)$, so the ratio approaches $9/11$. Corollary 3 separately extends the approximation to every order. These are mathematical limits in the [staircase code model](https://arxiv.org/pdf/2312.13415v5#page=21). The full conjecture on exact attainment at every admissible order remains open.

## Reproduce the checks

Run from the repository root with Python 3.9 or later. No third-party packages are required.

    python3 verify.py
    python3 verify.py 41 41 41
    python3 verify.py 41 61 --out example.txt

The default checks the five certificate arrays, the two additional examples and six products. The second command streams 689,210 rulers. The last writes the 25,010 rulers to a new file. The program refuses to overwrite an existing file. Large requests above three million rulers are excluded in this example program. The theorem has no size cutoff.

Each line of a ruler file contains five marks, including zero. Each line of a matrix file is a column of five integers. The arithmetic is over the integers. Only the coordinate indices in the split use residues modulo five.

| File | Paper | Check |
| --- | --- | --- |
| data/A41.txt, data/A61.txt | Table 1 | All distances through 4p except multiples of p, each once |
| data/M41.txt, data/M61.txt | Table 2 | Each pair of positions gives the whole centered interval, each value once |
| data/B10.txt | Table 3 | Ten-ruler base, total length 915 |
| data/F12.txt, data/F20.txt | Table 3 | Additional examples with total lengths 1,314 and 3,630 |

The first column of Table 3 is due to Khansefid et al., reproduced in the [appendix of Shehadeh et al.](https://arxiv.org/pdf/2312.13415v5#page=34). The other inputs were found in this project. [Garcia-Milà](https://doi.org/10.5281/zenodo.25168208) previously established equality for the 12- and 20-ruler cases. The infinite construction uses the ten-ruler base. The programs verify the resulting certificates without rerunning the discovery search.

## Check the formal proof

Use [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) with `lean` and `leanchecker` on PATH. In a POSIX shell run

    export LEAN_PATH="$PWD"
    lean -o MixedFive.olean MixedFive.lean
    leanchecker MixedFive
    lean -o Examples.olean Examples.lean
    leanchecker Examples

MixedFive.simultaneous proves both exact minima for all nonnegative exponents. MixedFive.finite12 and MixedFive.finite20 prove the additional examples. The only expected axiom dependencies are propext, Classical.choice and Quot.sound. The proofs import only Std and the included module. No network access or Mathlib is needed once the toolchain is installed.

Lean checks the exact family and finite examples. Page 3 contains the written proofs of the limiting ratios and the approximation for arbitrary orders. No hardware implementation was tested.

## Expected results

| Factors applied | Rulers | Scope | Total length |
| --- | ---: | ---: | ---: |
| 41 | 410 | 4,100 | 1,513,515 |
| 61 | 610 | 6,100 | 3,349,815 |
| 41, 41 | 16,810 | 168,100 | 2,543,210,115 |
| 41, 61 or 61, 41 | 25,010 | 250,100 | 5,629,538,415 |
| 61, 61 | 37,210 | 372,100 | 12,461,312,715 |
| 41, 41, 41 | 689,210 | 6,892,100 | 4,275,094,850,715 |

The factors are applied in order. The two mixed products have the same objectives and need not have the same rows. To verify file integrity before generating any output, run `shasum -a 256 -c SHA256SUMS`.

## Contributions

Matthew Ayers initiated the project and chose to pursue the infinite family. OpenAI Codex ran the searches, developed the constructions and proofs, wrote and tested the programs, and drafted the paper.
