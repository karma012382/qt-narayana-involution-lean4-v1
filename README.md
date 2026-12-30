# Exchange involutions for the q,t-Narayana polynomials

For the q,t-Narayana polynomials we give involutions that exchange area and bounce inside each fixed rectangle. At widths four and five the construction is direct: noncrossing partitions become multisets of noncrossing chords of a pentagon and of a hexagon, and a reflection of the polygon exchanges the two statistics. These are the next two cases of Open Problem 4.1 of Cainelli et al. [1], who settled width three. For every width k one finite table, depending only on k, gives an exchanging involution at all heights; the table pairs terms of equal rank, and its existence for general k is deduced from the known q,t-symmetry [4,5]. We also determine the reduced denominator of the generating series in the excess length. Lean proves the exchange at widths four through seven without assumptions and reduces general exchange to a finite balance identity. A direct construction for every width, as asked in qtBench Problem 4 [2], remains open.

Kangsu Kim (KΛRMA Research)  
ORCID 0009-0003-3133-8151  
KARMA082@proton.me  
Version 1.0.1 · 2026-12-30 · MIT

## Results and files

The finite signed matching and first return work at each fixed width. The reduced denominator is over the rational function field in q and t. The inner-product step uses [4, Theorems 6.1 and 6.2] and [5, Theorem 5.1]. Table 2 of [2] records a proposal by OpenAI for Problem 4, without code and still under assessment by the authors of [2]. [Problem statement](https://github.com/SwagCai/qtBench/blob/main/problems/exchanging_bijection/polyomino_area_bounce_exchange/problem.md)

| Source under lean/ | Scope |
|---|---|
| WidthFour/Result.lean and WidthFive/Result.lean | Unconditional polygon maps on partitions for all admissible lengths |
| WidthSix/Result.lean | Unconditional exchange in column coordinates |
| Narayana/Width7Unconditional.lean | Unconditional exchange, partitions and polyominoes |
| Narayana/Symmetry.lean | Equivalence between symmetry and finite balance (4) |
| Narayana/PoleNonzero.lean | Nonzero signed sum underlying (3) |

Search for `allK_involution_conditional` for the general theorem. The uniform Python map can differ from the polygon maps. The default check covers widths 1 through 7 and excess lengths 0 through 4, totaling 26,754 points. To use the construction at other sizes, call `tau_nc` on a tuple of increasing blocks ordered by their minima. The table can grow rapidly with width.

## Reproduce

Read [the paper](MANUSCRIPT.pdf) or its [Markdown source](MANUSCRIPT.md). Unpack into a clean directory. From its root use Python 3.10 or later with the standard library. Run the checks before adding files. The first checks the complete manifest and exact integer computations. The second changes a mathematical input in memory and should exit with status 1. The third builds every module in a temporary directory using elan with Lean 4.37.1 installed.

```sh
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
python -I -B -X utf8 lean/build.py
```

Expected normal output includes `FloatOps=0 BAD=0 EXIT=0`. The core-only proofs use no axioms. The build has 112 modules and about 23 minutes of processor time. It prints dependency reports for the marked declarations.

## AI use

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.

## References

[1] E. Cainelli, L. Luccioli, A. Iraci, M. D'Adderio and G. Paolini. Mapping Uncharted Symmetries: Machine Discovery in Combinatorics. [arXiv:2605.19063](https://arxiv.org/abs/2605.19063), Section 4 and Appendix A.4.

[2] E. Cainelli, L. Luccioli, A. Iraci and G. Paolini. AI Discovery in Combinatorics: From Problems to Solutions and Back to Bigger Problems. [arXiv:2610.16555](https://arxiv.org/abs/2610.16555), Appendix B, Table 2. See qtBench Problem 4.

[3] M. Dukes and Y. Le Borgne. Parallelogram polyominoes, the sandpile model on a complete bipartite graph, and a q,t-Narayana polynomial. [arXiv:1208.0024](https://arxiv.org/abs/1208.0024).

[4] J.-C. Aval, M. D'Adderio, M. Dukes, A. Hicks and Y. Le Borgne. Statistics on parallelogram polyominoes and a q,t-analogue of the Narayana numbers. [arXiv:1301.4803](https://arxiv.org/abs/1301.4803).

[5] M. D'Adderio and A. Iraci. Parallelogram polyominoes, partially labelled Dyck paths, and the Delta conjecture. [arXiv:1712.08787](https://arxiv.org/abs/1712.08787).

[6] M. D'Adderio, A. Iraci and A. Vanden Wyngaerd. Decorated Dyck paths, polyominoes, and the Delta conjecture. [arXiv:2011.09568](https://arxiv.org/abs/2011.09568).

[7] J. Haglund. The q,t-Catalan Numbers and the Space of Diagonal Harmonics. AMS, 2008, Chapters 2 and 4.

[8] A. M. Garsia and S. C. Milne. Method for constructing bijections for classical partition identities. Proc. Nat. Acad. Sci. USA 78 (1981), 2026-2028.

[9] N. A. Loehr. An outrageous bijective proof of the q,t-symmetry property of Macdonald polynomials. [arXiv:2612.15693](https://arxiv.org/abs/2612.15693).

## Contact

If you build on these results, please cite this release and let us know: https://thebenchmarque.com/karma-research#krForm
