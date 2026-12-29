# A finite orbit bound for filtered bases

These files verify the finite restriction and linear algebra arguments specified below in Sections 3 and 4 of the [paper](../paper.pdf). In particular they prove the bound in Theorem 4.2, its sharpness over every field, the escape from a finite list in Corollary 4.3 and the change-of-coordinates criterion in Section 4.4.

## Precise statements

All declarations below lie in the `Symmetry` namespace. The field is an arbitrary Lean type `K` with a field structure. No characteristic assumption occurs in the orbit bound, the construction of a functional, or the example giving equality.

* [Projection](Projection.lean) proves `LocalSystem.attained` and `LocalSystem.onto`. Restriction maps compose and take permitted configurations to permitted configurations on a directed family of finite domains. The intersection of all the images is attained by one image, and the stable sets restrict onto one another. This is the finite-set content of Lemma 3.1.
* [RestrictionGroups](RestrictionGroups.lean) starts with finite groups of strictly increasing order, a trivial initial group, compatible surjective restriction homomorphisms and a faithful action of the group at stage j + 1 on a finite set. It proves that a kernel moves a point, constructs the diagonal actions and identifies their cells with the original kernel orbits in `System.cell_eq`. The permutation groups in the paper act freely, which suffices for faithfulness here since each set of enumerations is nonempty.
* [Towers](Towers.lean) obtains the moving permutations from extension of finite prefixes. Its `Tower.growth` and `Tower.exponential` use the image of the terminal group at a single prefix. `System.obstruction` in [RestrictionGroups](RestrictionGroups.lean) returns an element of the original finite group.
* [StageMotion](StageMotion.lean) numbers levels from zero. The first n levels are j < n. Thus the coordinate type at j is the paper's T at j + 1. A record is a set of vectors and a table of scalar weights. The weights of a linear form are its values on the unit vectors. The motion acts on both parts by the inverse permutation of the coordinates. Restriction keeps vectors supported below n and truncates the weights.
* [Stages](Stages.lean) defines each stage by finite support below its cutoff and zero sum on every cell. On such vectors the support restriction agrees with intersection with the earlier stage. `FullBasis` asks for linear independence and span equal to the union of the stages. `FullBasis.covered` and `FullBasis.later` derive the two successive cuts. No assumption that the basis restricts to a basis at every stage is used.
* [CellVectors](CellVectors.lean), [Normalization](Normalization.lean) and [FilteredSpaces](FilteredSpaces.lean) establish disjoint-support independence, the common nonzero quotient class and the normalized functional. `witnesses_of_bases` takes bases of V and of U modulo the kernel of the prescribed map on the cell sums. `filtered_witnesses` derives the pair from the filtered basis hypothesis after proving the required filtrations, including the quotient filtration. `Tower.witnesses` combines these witnesses with exponential growth.
* [BreakStep](BreakStep.lean) shows that for r ≤ s < m, covering stage r by the vectors visible at s and adding at least one new vector by m forces a change of record. `Step.outside` proves that the sum of all new vectors is outside stage r. `Step.separate` uses the two cell sums, zero for the vector and one for the weights, to force an element fixing the first r levels and changing the record at m.
* [OrbitGrowth](OrbitGrowth.lean) proves `Chain.exponential`. After k such passages at least 2^k translates of the terminal record are distinct. The input is a finite chain of tests on independent vectors and normalized weights on that prefix. This part requires neither a spanning basis of the whole space nor a choice of an infinite sequence of group elements. `Many` means an injection from a finite indexing type into the translates, with explicit representatives. `finite_obstruction` uses a full basis and normalized weights for just one member of the finite list.
* [PairBasis](PairBasis.lean) and [Sharp](Sharp.lean) treat binary strings grouped in pairs by their final bit. The differences form a basis, and the weights are one on the first member and zero on the second. `PairExample.sharp` proves that the independent flips give at least 2^n and fewer than 2^n + 1 distinct records. This also covers n = 0.
* [Labels](Labels.lean) proves `Frame.same_table` and `Frame.same_label` for enumerations of the finite prefix. The latter accepts any scalar code injective on the tables of this family. `System.quantitative` exhibits 2^k representatives in the original group whose records are distinct in every coordinate system at once. `System.separating_table` gives a group element that changes the full table in every coordinate system.

## Scope and trust

The formal proofs are in ordinary Lean with mathlib. They use classical choice. They make no claim to formalize a model of set theory without choice or Foundation. The passage from the original labels to the restriction system, the explicit coding by finite scalar tuples, the stabilizer classification in Theorem 4.4, the recursion over lists of labels and the implications and models in Sections 5–7 are in the paper. The [Python checks](../verify.py) give separate finite tests.

## Lean 4.37.1

13 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

The following 22 declarations now depend on `Classical.choice`.

* `Symmetry.Before.mono`
* `Symmetry.Fixes.mono`
* `Symmetry.Fixes.record`
* `Symmetry.Fixes.trivial_on`
* `Symmetry.Frame.encode_push`
* `Symmetry.Frame.record_act`
* `Symmetry.LocallyFull.mono`
* `Symmetry.Many.one`
* `Symmetry.act_injective`
* `Symmetry.act_mul`
* `Symmetry.act_one`
* `Symmetry.act_take`
* `Symmetry.has_name`
* `Symmetry.push_apply`
* `Symmetry.push_before`
* `Symmetry.push_injective`
* `Symmetry.push_mul`
* `Symmetry.push_one`
* `Symmetry.stable_new`
* `Symmetry.stable_weight`
* `Symmetry.take_take`
* `Symmetry.trim_act`

88 previously checked axiom sets are unchanged.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/fixed-field-bases/tree/bac479e26552ea0b784cf393cc0bfdc2c0570eb6).
