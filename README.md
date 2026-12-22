# Quotients and retracts of class-two groups of bounded exponent

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2 · 2026-12-12 · [Version 1, 2026-12-06](https://github.com/GhoulRabbit/nilpotent-group-quotients/tree/7238b48c91536d8bda09938adfb9c5ddbf08b386)

[Paper page](https://ghoulrabbit.github.io/nilpotent-group-quotients/) · [Full text (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification.txt)

## Split epimorphisms and the complexity of Hopficity

Can the epimorphism relation be invariantly universal even if every surjection splits? How complex is Hopficity for profinite groups of bounded exponent?

Yes. For each prime p, a family in a countable power of UT₃(Fₚ) realizes every analytic quasi-order up to Borel bireducibility on isomorphism-invariant Borel classes, both for continuous quotients of closed subgroups and for countable, locally finite, residually finite groups. All epimorphisms between members of the respective family split. With one target fixed their spaces realize closed families of witnesses times Baire space. Sections of given maps admit a Borel choice with an exact criterion for continuity in the compact model. Hopficity is complete coanalytic even with smooth isomorphism. The exponent is p for odd p and four for p = 2. For topologically finitely generated profinite sources the quotient relation is relatively G-delta and the bound is sharp.

[Gao, Li, Nies and Paolini on epimorphisms](https://arxiv.org/abs/2511.06517) · [Genevois and Paolini, Theorem 1.5](https://arxiv.org/abs/2612.16651) · [Camerlo, Marcone and Motto Ros, Theorem 4.2](https://arxiv.org/abs/1003.4932) · [Pinsky on Hopficity](https://arxiv.org/abs/2303.00839) · [Paolini and Shelah, Theorems 1.5 and 1.6](https://arxiv.org/abs/2303.03778)

## 分裂满射与 Hopf 性质的描述复杂度

二步幂零群的每条满射都有右逆，商群关系还会有多复杂？判定有界指数的预有限群是否为 Hopf 群有多难？

构造取在有限海森堡群的可数直幂里，给出闭子群与可数离散子群两个版本。每条满射在它挑出的子群上都是同构，仍能在同构不变的 Borel 类上同时用商群关系与收缩子群关系实现任意解析拟序。固定一个目标群，找满射可以编码任意闭集中的见证。已给出满射时能以 Borel 方式选右逆，并精确判定紧群情形何时连续。即使同构有光滑分类，判定每条满自同态都单射仍是完全余解析问题。

## Formal verification

Lean verifies induced embedding if and only if a continuous surjection preserving the product law exists, splitting of every such map, uniqueness on the selected coordinates, composition, injectivity and the graph criterion for Hopficity over finite discrete fields. The normal form, discrete sums and descriptive set theory are proved in the manuscript.

Lean 4.19.0 rebuilt all 17 modules in an empty object directory. The verification record reports the axiom dependencies of 108 declarations. [Main file](lean/TwoMain.lean) · [Scope and reproduction](lean/README.md)

## Acknowledgment

I asked for stronger results and formal verification. Astra, an AI assistant from OpenAI, developed the construction, proofs and text of both versions, checked the literature and wrote the Lean development. The distinction between finding a quotient and splitting a given map guided this revision.

## Citation

Zirun Nie. Quotients and retracts of class-two groups of bounded exponent. Preprint, version 2, 2026-12-12. https://ghoulrabbit.github.io/nilpotent-group-quotients/ [Citation file](CITATION.cff) · [First version](https://github.com/GhoulRabbit/nilpotent-group-quotients/tree/7238b48c91536d8bda09938adfb9c5ddbf08b386).
