# Bases over a fixed field under multiple choice

Zirun Nie · Qiuzhen College, Tsinghua University · 15 December 2026 · Version 1.0

[Paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/fixed-field-bases/) · [TeX source](paper.tex) · [Lean proofs](lean/README.md) · [Citation](CITATION.cff)

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/fixed-field-bases/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/fixed-field-bases/tree/bac479e26552ea0b784cf393cc0bfdc2c0570eb6). The manuscript remains at version 1.0. Its statements and the scope of the formalization are unchanged. Historical checksums and version-specific scripts apply to the original snapshot.

## Vector space bases over a fixed field and the axiom of choice

Does the existence of bases over one fixed field imply the axiom of choice?

C.-M. Tran’s Tianyuan Problem 6.1 asks about one prescribed scalar field. Guo and Cançado have treated ordinary pure ZF. This paper studies what remains when Foundation is omitted, including in set theory with atoms.

Assume multiple choice. For a fixed field K, the existence of a basis for each increasing union of a sequence of finite-dimensional spaces is equivalent to the existence of a well-orderable basis for every K-space. The exact condition is that every set embed into the product of an ordinal and the set of finite tuples from K. For well-orderable K this gives choice.

In pure set theory with Aczel’s Anti-Foundation Axiom, the unrestricted basis assertion for any one field implies choice without assuming multiple choice. With Foundation simply omitted, a relative consistency example gives a field in each characteristic over which all vector spaces have well-orderable bases, even though a sequence of pairs has no choice function. Those fields are not well-orderable. Whether the basis assertion for the rationals or the field with two elements suffices to derive multiple choice in this last setting remains open here.

## Two sharp estimates for finite records

A basis can mix different stages. Fix an earlier stage, wait until the vectors seen so far span it, then wait for one new vector. Theorem 4.2 shows that each such passage at least doubles the orbit of the restricted basis and normalized linear form. After k passages there are at least 2ᵏ distinct records. Independent flips of pairs attain equality over every field, including in characteristic two.

Theorem 4.4 determines exactly which groups occur as stabilizers of records of codimension c. For a group H of order h, the integer h must be nonzero in K, and c must be h − 1 plus a sum of copies of h and of differences h − [H : L] for subgroups L of H. Every admissible pair occurs at the first block of a full witness. The stabilizer has order at most c + 1. For fixed K and c this bound is attained in some system if and only if c + 1 is nonzero in K. A cyclic group of that order realizes equality. In characteristic two this happens precisely at even codimensions.

## 固定域上的向量空间基与选择公理

固定一个域，所有向量空间都有基能推出选择公理吗？

本文研究去掉基础公理的情形，允许有原子。在多重选择公理下，即使只对能写成递增有限维子空间序列之并的空间要求有基，也能得到所有空间都有可良序的基。若固定的域可良序，这就推出选择公理。

在满足 Aczel 反基础公理的纯集合论中，固定任意一个域，所有向量空间有基就推出选择公理。单纯去掉基础公理时，文中给出相对一致性反例，反例采用不可良序的域。有理数域或二元域的有基命题能否单独推出多重选择，文中仍留作开放问题。

第 4 节证明了任意特征下都能达到的指数下界，并刻画每种余维下所有可能的稳定子。若记录中向量所张成子空间的余维为 c，则稳定子阶数至多为 c + 1。固定域 K 和余维 c 后，存在取等的记录当且仅当 c + 1 在 K 中非零。取这一阶的循环群就能实现等号。例如在特征二的域上，恰好偶数余维可以取等。

## Original question and earlier work

[Tran, Problem 6.1](https://arxiv.org/pdf/2608.26628v2#page=10) · [Morillon, Question 1](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0903/moril.pdf) · [Guo](https://arxiv.org/abs/2612.11596) · [Cançado](https://github.com/frederico-cancado/AC-zoo-results/blob/main/articles/2026-12-07-fixed-field-bases/fixed-field-bases.md) · [Fernandes, Mezabarba and Rodrigues](https://arxiv.org/abs/2609.20140)

## Verification and scope

Lean verifies finite projections, the construction of the normalized linear form from a quotient basis, the exponential bound and its sharpness, the finite-list obstruction and the change of coordinates for a given injective code. The record covers 110 named proofs in 13 modules. These proofs use ordinary Lean and mathlib with classical choice. The stabilizer classification in Theorem 4.4, the implications in set theory without Foundation, the coding by scalar tuples, transfinite arguments and consistency construction are proved in the manuscript.

[Lean statements and reproduction](lean/README.md) · [Lean record](lean/verification-4.37.1.json)

The separate finite computations test all 4,096 binary labelings of the orderings of a pair and a triple, projected subgroups for two small block systems, scalar codes over three finite fields and finite membership graphs. For two binary levels they exhaust 60,153 records over the fields with two and three elements. On one three-point block over the binary field they exhaust 3,654,560 records. Exactly 14 have stabilizer of order three, in codimensions two, four and five.

Run `python verify.py` with Python 3.10 or later and the standard library. [Finite test program](verify.py) · [Recorded output](verification.txt). To build the paper, run XeLaTeX on `paper.tex` until the references agree, with Times New Roman and TeX Gyre Termes Math installed.

I proposed investigating open problems in mathematical logic and asked for comparison with the original questions and previous solutions. Astra, an AI assistant from OpenAI, selected the fixed-field problem, developed the proofs, checked the sources and wrote the manuscript. In formalizing the finite-list argument, Astra replaced a stabilization argument by the sharp orbit estimate of Theorem 4.2. Astra then obtained the stabilizer classification in Theorem 4.4 and completed the Lean proofs and the accompanying finite computations.

## Citation

Zirun Nie. Bases over a fixed field under multiple choice. Preprint, version 1.0, 15 December 2026. https://ghoulrabbit.github.io/fixed-field-bases/

[Version 1.0](https://github.com/GhoulRabbit/fixed-field-bases/tree/v1.0)

PDF SHA-256 2c48479fd2de7b48043c5199f3d2960c3eb1e385ecd7270ff632802660f1ad05
