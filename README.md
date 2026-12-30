# Gravity at opposite poles of a convex body

Solution for [Physics Commons PC-91424](https://openrsi.foundation/openrsi-physics/#commons/p/PC-91424) by Jing-Hong Han, College of Science, China Agricultural University. See the [problem snapshot](official.json) and [proposers' note](https://github.com/DelicateNorman/gravity-opposite-poles/blob/15296f0f114b312759b380eaac514756a4e6aa04/proof.pdf) by Xinglang Zhang and Zhiqing Cui.

**[Theorem](submission/PC91424.lean).** For every prescribed positive volume and both pole weights strictly positive, the optimal body is unique. Its centered circular cross-sections have a concave radius. There is at most one affine belt. Off the belt the field on the radius is constant.

## Reading order

1. [Three-dimensional comparison](Physical.md) reduces the original gravity integrals to radius optimization, including strictness and endpoint equality. [Reduction and large volumes](Large.md) proves the sectional reduction, establishes the free radius, and gives a separate result for normalized volume at least $17/54$. The last result serves as an independent check in this range.
2. [Admissible inflections and the belt](Inflection.md) treats the entire positive multiplier axis. Sections 1–3 locate all concave portions of the free curve whose tangent has two positive intercepts. Section 4 gives existence, the variational inequalities and the component count.
3. [Complementarity](Variation.md) gives a second proof of the straightness assertion in Section 4 by a perturbation of the support slope.
4. [Stability and uniqueness](Uniqueness.md) gives the strict second-variation bound along an affine belt. A compact continuation argument then shows uniqueness for each penalty. Applying that conclusion at the multiplier of a fixed-volume maximizer gives uniqueness at fixed volume.
5. [Scalar uniqueness proof](Tilt.md) proves uniqueness at fixed multiplier without continuation. This is the route used in the final Lean proof for the radius problem.
6. [Formal reduction](Reduction.md) follows the proof in Lean, including the direct first variation at fixed volume and the infimum argument for continuation.

The integrated second-variation argument uses the homogeneity idea from equation (7) in the proposers' note. Its asymmetric extension uses a far-pole derivative estimate and two one-sided tests split at the interior zero of the integrated residual. The proof does not use any numerical fit.

## Formal coverage

The [radius theorem](submission/RadiusSolution.lean) proves existence, strict optimality, uniqueness and the single-belt conclusion for every continuous nonnegative concave radius at every positive volume and every weight strictly between zero and one. [pc91424](submission/PC91424.lean) quantifies over all compact convex bodies of the prescribed physical volume, with both poles and the slab constraint. [poleIntegrable](submission/PhysicalGravity.lean) checks the singular kernels separately. [strictRearrangement](submission/Rearrange.lean) proves the equality case for actual sets.

| Entry | Statement |
| --- | --- |
| [largeVolume](submission/Optimum.lean) | Existence and strict dominance over every other continuous nonnegative radius of the same normalized volume above the sufficient threshold. |
| [doubleInflection](submission/DoubleInflection.lean) and [boundary identities](submission/BorderSigns.lean) | Normalized derivative equations, exceptional branch exclusion and derivative signs. |
| [bestExists](submission/RadiusExistence.lean) | A maximizer exists in the continuous concave radius problem at every positive volume. |
| [firstVariation](submission/FirstVariation.lean) and [clamped](submission/Clamped.lean) | Derivation of the full cone test from optimality at fixed volume and the regularity and endpoint conditions on the Green potential. |
| [optimizerStructure](submission/FirstVariation.lean) | The single-belt conclusion for every maximizing radius follows from the outer cap geometry. |
| [capsSolved](submission/CapsSolved.lean) | Proof of this geometry and free-profile concavity through the critical level. |
| [allProfiles and lowStationary](submission/AllProfiles.lean) | Existence and the one-belt theorem for all maximizing radii at all volumes, and stationary uniqueness up to the critical multiplier. |
| [uniqueTransfer](submission/AllVolumes.lean) | Uniqueness of stationary radii at each multiplier implies uniqueness for fixed volume. |
| [stationaryCompact](submission/StationaryClosed.lean) and [branchUnique](submission/Branch.lean) | Compactness of the stationary families and reduction of uniqueness to local continuation, isolation and concavity below the threshold. |
| [stationaryUnique](submission/StationLocation.lean) and [radiusExplicit](submission/RadiusSolution.lean) | Unconditional uniqueness at each multiplier and the full one-dimensional optimization theorem, including all small volumes. |
| [tiltReduction](submission/TiltReduction.lean) | Reduction to identifying the sign pattern at joint moment zeros and deriving their outer contacts for stationary profiles. |
| [farBound](submission/FarBound.lean) | A strict bound on the partial derivative contribution of the opposite pole up to any interior local minimum along the line. |
| [stableIntegral](submission/BeltIntegral.lean) | Strict positivity of both leading minors of the negative Hessian on the two affine degrees of freedom given the shape data and two zero integral moments. |

The older continuation proof is a separate argument. Its two local hypotheses are absent from the final scalar proof.

## Reproduction

This is an expert-reviewed question with no official checking program. The supplied Lean proof starts with the physical statement. All additional checks are local. The pinned build uses Lean 4.35.0 and Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. With elan and Bash, run from the repository root

~~~bash
lake exe cache get
lake env bash check.sh
~~~

[check.sh](check.sh) copies the proof modules into a fresh temporary directory and compiles them sequentially. Some polynomial certificates take several minutes. [RecheckAll](RecheckAll.lean) is a separate command-line utility for kernel replay. The proof modules do not import it. The [transcript](check_output.txt) collects the compilation outputs in dependency order from successive batches on the same sources, followed by a joint replay of 2,644 declarations from 153 modules over 28 direct Mathlib imports. The theorem Gravity.pc91424 depends only on propext, Classical.choice and Quot.sound. The transcript includes two unused-name warnings and a tactic suggestion during normalization in PhysicalGravity.lean. All proof goals close.

For an independent algebra check, use Python with SymPy 1.14.0 and run
~~~bash
python inflection.py
python border.py
~~~
The Lean proofs check the identities internally. Neither script is needed to build them.

See [the work log](log.md) and [selected technical trajectory](trace/README.md) for the development history. OpenAI Codex (GPT-6) assisted with mathematical exploration, the written proof, Lean development and verification.
