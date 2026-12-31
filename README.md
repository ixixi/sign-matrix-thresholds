# Harmonic Cutoffs and the Rank Cost of Symmetry in Lifting Sign Matrices

Suppose a sign matrix is unchanged when we permute the underlying set. If we replace its entries by congruent integers modulo four to lower its rank, how much do we lose by insisting that the new matrix keep this symmetry?

At order two the answer depends on parity. For $N=12$, the least rational rank bound that works for every input in the class below rises **from 129 to 134** when the lift must preserve symmetry. At every odd $N\ge5$, the two bounds agree.

[Read the paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean entry point](SignMatrixThresholds.lean) · [Project repository](https://github.com/ixixi/sign-matrix-thresholds)

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in this paper has a Lean proof under its stated hypotheses. The proofs assume no unproved external theorems. The [axiom checks](checks/Verify.lean) report no transitive axiom dependencies beyond `propext`, `Classical.choice` and `Quot.sound`.

## Which signs are allowed?

Index rows and columns by subsets $X,Z$ of an $N$-element set. Invariance under simultaneous permutations means that each entry depends only on three integers.

$$
Y_{X,Z}=f(|X|,|Z|,|X\cap Z|)\in\lbrace -1,1\rbrace.
$$

Fix the two weights and vary the intersection size. For a positive order $m$, take the $m$-th differences on every consecutive window of length $m+1$ along every such line. We require their gcd to be $2^m$, the largest possible positive value. Equivalently, all differences are divisible by $2^m$ and at least one is nonzero. The class is nonempty exactly when $2m\le N$.

When $m+1$ is an odd prime, every line with both weights in $[m,N-m]$ is constant or alternating, and at least one alternates. A line with either weight outside that interval is too short for a window. Its signs can be chosen independently.

A lift is an integer matrix congruent to $Y$ entry by entry modulo four. Write $R_{\mathrm{free}}$ for the least rational rank bound that suffices for every input in the class. Write $R_{\mathrm{inv}}$ for the same minimum when the lift must also be invariant.

## What the gcd determines

For **any invariant integer matrix** on the Boolean lattice, any $N,m\ge0$ and any integer $D$, the following are equivalent.

1. Every consecutive difference of order $m$ on every line is divisible by $D$.
2. There is an invariant integer matrix congruent to the input modulo $D$ whose rational harmonic blocks vanish in every degree $j\ge m$.

Here $D=0$ means equality. If $2m>N$, both conditions hold for every $D$. For sign matrices the extremal class consists precisely of the inputs for which the allowed $D$ are the divisors of $2^m$. Thus for $m\ge2$ the entire tail can be removed modulo four, including when $m+1$ is composite.

The rank formula gives the reason to compare with $g_m=\binom Nm-\binom N{m-1}$ for $1\le m\le N/2$. Each block of degree $m$ occurs $g_m$ times. An invariant lift of rank below $g_m$ must therefore have that block zero. **Vanishing alone does not give the rank bound.** At $(N,m)=(8,4)$ one input admits the cutoff, yet every invariant lift has rank at least $242>14=g_4$. We use $g_m$ only as a numerical threshold for unrestricted lifts.

## Costs at small orders

At **order two**, for every $N\ge4$,

$$
R_{\mathrm{inv}}=N(N-1)+2,\qquad
R_{\mathrm{free}}=R_{\mathrm{inv}}-\begin{cases}
N/2-1&N\text{ even},\\
0&N\text{ odd}.
\end{cases}
$$

The construction saving rank distinguishes two coordinates. For the matching invariant obstruction, we prove that higher harmonic components cannot compensate for the rank forced in the constant and linear blocks.

The symmetry cost persists beyond order two. At **order four and length eight** we prove

$$
R_{\mathrm{free}}(8,4)\le239<242=R_{\mathrm{inv}}(8,4).
$$

Three commuting involutions give 16 orbits on the 70 words of weight four. Three relations among the orbit values leave a fixed space of dimension exactly 13 in the binary degree-three space. The differences span a space of dimension exactly 40. For every input this gives a binary rank bound of $185+13+40=238$. An integer lift of the binary factors, followed by restoring the signs, uses at most one more rank. For the reverse obstruction, one input forces every invariant lift to have rank at least 242. We verify six minors of its harmonic blocks. The exact unrestricted minimum is undetermined here.

At **order three**, for odd $N\ge15$ both minima are $5N^2-13N+2$. At even $N\ge16$ both lie between this value and the value obtained by subtracting $4N+N/2-5$. At $N=16$ this gives $1007\le R_{\mathrm{free}}\le R_{\mathrm{inv}}\le1074$. The exceptional window $(1,-1,-1,1)$ has third difference zero. It contributes a quadratic term, but it cannot extend to a fifth sign. Two rectangular blocks on weights $(2,6)$ and $(3,7)$ exploit these restrictions.

At **order one**, both minima equal $2^N$ for all $N\ge2$.

## Exact rank thresholds

Write $B_i=\binom Ni$ and $g_m=B_m-B_{m-1}$. The two minima always fall on the same side of this threshold in the following cases.

- For the composite window length four ($m=3$), both exceed $g_3$ for $6\le N\le33$ and both are below $g_3$ for $N\ge34$.
- For any prime window length $m+1$ with $2m\le N$, both are below $g_m$ exactly when $m\ge4$ and $8m(N-m+1)<N^2+3N$. Otherwise both strictly exceed $g_m$.

At $(N,m)=(26,4)$ the invariant bound is at most $12{,}144<12{,}350=g_4$. At $(189,28)$ the two sides of the quadratic test are equal and both rank bounds exceed $g_m$.

## Uniform estimates

Let $S_j=\sum_{0\le i<j} B_i$. For $m+1$ an odd prime and $4m\le N$, put $E=(N-4m)N$ for odd $N$ and $E=(N-4m)N-(N-4m)/2$ for even $N$. Then

$$
4S_m+N-2m-1+E\le R_{\mathrm{free}}\le R_{\mathrm{inv}}\le4S_m+(N-4m+3)N-2.
$$

The lower construction works for all $m\ge1$ with $4m\le N$. For $m+1$ an odd prime and $2m\le N$, an invariant lift modulo $2^j$ for $j\ge1$ has a uniform bound of $4S_m+(N-2m+1)B_t$ with $t=\min(j-1,\lfloor N/2\rfloor)$. The paper gives the sharper sum over harmonic degrees that yields the displayed upper bound at $j=2$.

## Open Question

Does $R_{\mathrm{inv}}(N,3)>R_{\mathrm{free}}(N,3)$ hold for some even $N\ge6$? The example $(8,4)$ settles the existence of a positive cost beyond order two. It leaves the case of order three open in this paper. At even lengths we bound the cost by $9N/2-5$ for $m=3$, $N\ge16$, and by $5N/2-1$ for $m\ge4$, $4m\le N$ and $m+1$ prime. Neither estimate applies to $(8,4)$.

## Version and licenses

[YURI ODAGIRI](https://orcid.org/0009-0001-2250-1784) · Preprint · 26 December 2026

[Version DOI 10.5281/zenodo.25648248](https://doi.org/10.5281/zenodo.25648248) · [Hexagon 2612.08202v1](https://hexagonmath.org/abs/2612.08202v1) · [Formalization metadata](formalization.yaml)

The Lean code and registration files are licensed under [Apache 2.0](LICENSE). The preprint and its TeX source remain under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Lean verification

Use Lean 4.35.0 as pinned in [lean-toolchain](lean-toolchain), with the Mathlib revision and transitive dependencies pinned by [lake-manifest.json](lake-manifest.json). From a checkout with Elan installed, run

~~~sh
lake exe cache get
lake build
lake env lean checks/Examples.lean
lake env lean checks/Verify.lean
~~~

The verification file runs `#print axioms` for all 440 explicit public declarations.

~~~lean
import SignMatrixThresholds
#print SignMatrixThresholds.harmonic_cutoff
#print SignMatrixThresholds.maximal_iff_cutoff
#print SignMatrixThresholds.order_two_cost
#print SignMatrixThresholds.order_four_cost
#print axioms SignMatrixThresholds.higher_even_cost
#print axioms SignMatrixThresholds.cubic_crossing
#print axioms SignMatrixThresholds.all_orders_crossing
~~~

| Topic | File and principal declarations |
| --- | --- |
| Harmonic cutoff | [HarmonicCutoff](SignMatrixThresholds/HarmonicCutoff.lean) · harmonic_cutoff, maximal_iff_cutoff, cutoff_counterexample |
| Invariant rank formula | [WeightedBlocks](SignMatrixThresholds/WeightedBlocks.lean) · spectral_formula, truncation_losses |
| Integral affine reduction | [Interpolation](SignMatrixThresholds/Interpolation.lean) · residue_expansion, affine_lift_reduction |
| Unrestricted lifts | [FreeLift](SignMatrixThresholds/FreeLift.lean) · centered_product, free_affine_lift |
| Even-length obstruction | [ShortLengths](SignMatrixThresholds/ShortLengths.lean) · invariant_forced |
| Exact cost at order two | [SymmetryCost](SignMatrixThresholds/SymmetryCost.lean) · order_two_cost, first_free, free_crossing |
| General estimates | [SharperBounds](SignMatrixThresholds/SharperBounds.lean) · precision_bound, cost_single_layer, budgets_together |
| Binary rectangles | [BinaryBlocks](SignMatrixThresholds/BinaryBlocks.lean) · Binary.two_six_rank, Binary.three_seven_rank |
| Order three | [CubicCrossing](SignMatrixThresholds/CubicCrossing.lean) · cubic_bounds, cubic_exact_odd, cubic_crossing |
| Prime windows | [AllOrders](SignMatrixThresholds/AllOrders.lean) · all_orders_crossing, approximation_all, obstruction_all |
| Critical ratio | [Consequences](SignMatrixThresholds/Consequences.lean) · ratio_transition, ratio_crossing |
| Order-four separation | [HigherCost](SignMatrixThresholds/HigherCost.lean) · order_four_cost, higher_even_cost |
| Binary rank at length eight | [EightFreeRank](SignMatrixThresholds/EightFreeRank.lean) · Eight.binary_bound, [EightDims](SignMatrixThresholds/EightDims.lean) · Eight.orbit_data, Eight.orbit_relations, Eight.fixed_dim, Eight.diffs_dim |
| Invariant obstruction at length eight | [EightMinors](SignMatrixThresholds/EightMinors.lean) · Eight.invariant_exact |
| Cost criterion and bounds | [SymmetryQuestion](SignMatrixThresholds/SymmetryQuestion.lean) · HigherEvenCost, positive_cost_iff, even_cost_bound |

## Checking the statements independently

[Challenge.lean](SignMatrixReview/Challenge.lean) imports only Mathlib. It defines the feasible intersection intervals, the scaled harmonic blocks, and the two sets of uniform rank bounds. Each least element is taken over bounds that work for every admissible sign input. The comparison uses the following thirteen statements. The simultaneous obstruction in Theorem 1.3 uses one input for every admissible order at each fixed length. In Theorem 1.6 one input obstructs every lift whenever both minima exceed the numerical threshold.

| Paper | Statements in `SignMatrixReview` |
| --- | --- |
| Theorem 1.2 | `harmonic_cutoff`, `maximal_iff_cutoff` |
| Theorem 1.3 | `order_one`, `order_two`, `simultaneous` |
| Theorem 1.4 and the cutoff witness | `order_four` |
| Theorem 1.5 | `cubic_crossing`, `cubic_bounds` |
| Theorem 1.6 | `prime_crossing`, `obstruction` |
| Theorem 1.7 | `lower_bound`, `uniform_estimates` |
| Theorem 4.3 | `precision_bound` |

[Solution.lean](SignMatrixReview/Solution.lean) imports the proof library and proves the same statements independently. The deliberate `sorry` placeholders occur only in the separate Challenge. The default build target remains the proof library. To compare the statements and proofs using [comparator.json](comparator.json), run

~~~sh
lake build SignMatrixReview
lake comparator
~~~

The [original Lean development](https://github.com/ixixi/sign-matrix-thresholds/tree/f21fa2bac2cc4f77e20fc3c33fccfb3f171f0bec) contains the underlying proofs. Section 12 of the preprint maps the paper to the library. The comparison modules express the same results in terms of the feasible intersection sizes. The proofs derive the harmonic block formulas and rank bounds directly. The [metadata](formalization.yaml) identifies related work on fixed congruence classes and subset intersection matrices. Priority remains undetermined.

## Rebuilding the paper

The figures are drawn in TikZ within the source. With a standard TeX Live installation, run

~~~sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
~~~

## AI assistance

Yuri Odagiri directed the research and checked and understood parts of the paper. AI generated most of the manuscript and the Lean formalization. Only AI agents reviewed the Lean content. The author has not personally checked the Lean formalization.

Reviews by Gemini and Claude informed the paper. GPT-6.3 Astra contributed a review and proposed the order-two constructions. OpenAI Codex (GPT-6.3 Astra) assisted with the proofs, including the order-four example, Lean formalization, reference checks, manuscript and comparison modules.
