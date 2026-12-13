# Integer programming in Lean 4

**The exact solvers compile. The two full bit-time theorems remain open.** Both formalizations start with the requested running-time statement. The project proves the reductions to local implementation obligations. It also proves unrestricted correctness of two coordinate solvers and verifies a shared randomized lattice-search subroutine.

## Verification status

The current [ZIP](IntegerProgramming-Lean.zip) includes the source files and [verification transcript](verification.txt). The checks cover **164 project modules, 5,417 declarations and 60 executable regression tests**. All project files in the two libraries are in the audited import graph. See the [earlier 115-module snapshot](https://github.com/btletwin/ip/tree/74f25b5c3c3adc0398d947c757659ea09d9f66d0) for the previous baseline.

## Start here

[IPGeometry.Goal](Geometry/IPGeometry.lean) requests both algorithms with a uniform single-exponential clock. [IPGeometry.CoveringGoals](Geometry/IPGeometry.lean) records the two geometric prerequisites. [IP.main](IP.lean) proves the unconditional guarantees currently available for the executable coordinate solvers. [IP.answers](IP.lean) extracts the decision, witness and optimization specifications from those guarantees.

| Read from top to bottom | Gaussian fibers | Multiple recursion |
| --- | --- | --- |
| Full target and proof of the reduction | [GaussianMain](Geometry/IPGeometry/GaussianMain.lean) | [MultipleRecursionMain](Geometry/IPGeometry/MultipleRecursionMain.lean) |
| Remaining machine construction, called `Implements` | [GaussianRun](Geometry/IPGeometry/GaussianRun.lean) | [MultipleRecursionRun](Geometry/IPGeometry/MultipleRecursionRun.lean) |
| Charge all nodes from local estimates | [GaussianExecution](Geometry/IPGeometry/GaussianExecution.lean) | [NestedExecution](Geometry/IPGeometry/NestedExecution.lean) |
| Prove the underlying recurrence | [GaussianTree](Geometry/IPGeometry/GaussianTree.lean) | [Nested](Geometry/IPGeometry/Nested.lean) |
| Unconditional exact solver theorem | [IP.Gaussian.main](IP/GaussianMain.lean) | [IP.Nested.main](IP/MultipleRecursionMain.lean) |
| Executable bounded search | [Gaussian](IP/Gaussian.lean) | [Nested](IP/Nested.lean) |

Each running-time file begins with `Goal`, a closed proposition. The next theorem, `reduction`, opens the proof obligations in order. Its local arguments cover failure allocation, correctness of bounded decisions and total cost of a decision tree. The open construction is explicit in its statement. There is no axiom supplying a fast program, geometric conjecture or unverified oracle.

### What each full theorem asks for

One finite program must work for every dimension, every rational input and every real error tolerance `0 < δ < 1/2`. The input includes the objective and a unary precision request `k = ⌈log₂(1/δ)⌉`. [Precision](Geometry/IPGeometry/Precision.lean) proves equivalence with the dyadic problem at every integer `k ≥ 2`.

The program must halt on **every** coin tape within `2^(A*n) * (L+k+2)^C` bit transitions for fixed natural constants `A,C`. Its chance of returning a malformed or incorrect answer must be at most `δ`. [Specification](IP/Specification.lean) shows that the accepted packets give a correct feasibility bit, a witness whenever feasible, and the optimal point or an improving ray in the unbounded case.

### Shared proof path

1. [Runtime.assemble](IP/Runtime.lean) derives the clock and risk bound from a machine simulation, a per-query price and correctness. A decision-price degree `C` gives a total degree `7*C+5`. Failed histories require a separate deadline. The proof derives the success bound from first-failure fractions for the actual coin words.
2. [Trace](IP/Trace.lean) locates the input and one-bit reply of every bounded query on the machine stacks. It charges each disjoint segment its length, with a separate allowance for setup, recovery and output. [Policy](IP/Policy.lean) follows the realized path of adaptive answers. [Budget](IP/Budget.lean) bounds the sum of the query costs on that path.
3. [Certificates](IP/Certificates.lean) checks positive witnesses and negative branch-and-cut proofs against the integer rows. One negative leaf suffices for the odd-sum obstruction below. Completeness by exhaustive subdivision can cost exponentially many leaves in the input length.
4. [MachineRisk](IP/MachineRisk.lean) partitions the fair coin words on first failure. [Risk](IP/Risk.lean) handles the fixed Gaussian allocation and the inverse-square nested allocation. [BitMachine](IP/BitMachine.lean) defines one instruction per transition on four binary stacks and charges halt. It proves that padding after termination preserves the error probability.
5. [Encoding](IP/Encoding.lean) and [QueryPacket](IP/QueryPacket.lean) give executable encoders and parsers. A rational input uses between `L+k+1` and `2L+k+1` bits. The corresponding bounds for a bounded integer request use `Recovery.queryBits` in place of `L`.

## Running the proofs

Use Lean 4.24.0 with Lake. The two `lean-toolchain` files select that version through elan. The root package depends only on Lean and Std. The `Geometry` package imports the root and Mathlib v4.24.0. The manifest pins the commits. On a fresh machine with elan, from the extracted project directory run

```sh
lake build
(cd Geometry && lake exe cache get $(cat cache-modules.txt))
./check.sh
```

The attached [verification transcript](verification.txt) records the local build and audit. The cache command downloads precompiled dependencies for the analytic proofs. The check script builds both libraries, runs the regression tests and prints selected theorem statements and dependencies. It also traverses the dependencies of every declaration imported from the two project libraries, including private helpers, and rejects axioms outside `propext`, `Classical.choice` and `Quot.sound`. To check the solvers alone, use

```sh
lake build
lake env lean Tests/Audit.lean
lake env lean Tests/Smoke.lean
```

## Executable results

The theorem [IP.main](IP.lean) applies to every dimension, every finite list of rational non-strict inequalities and every rational linear objective. Its two conjuncts are `IP.Gaussian.main` and `IP.Nested.main`. There is no supplied oracle, geometric assumption, success event or input magnitude bound in these theorem statements.

* `IP.Gaussian.feasible` and `IP.Nested.feasible` return a Boolean. The corresponding `feasible_iff` theorems give equivalence to existence of an integer solution.
* `IP.Gaussian.solve` and `IP.Nested.solve` maximize the objective. The specification [IP.Rational.Correct](IP/Optimize.lean) covers three outcomes. Infeasibility rules out every integer point. Optimality includes feasibility and domination of every feasible point. Unboundedness includes a feasible base point, a strictly improving integer recession direction and feasible values above every rational threshold.
* [Recovery.run](IP/Recovery.lean) carries the answer, the number of bounded feasibility queries and the maximum query payload. For dimension `n` and binary payload `L = IP.BitSize.input p c`, the number is exactly `3 + 2L + 2n(L+1)`. Each query uses at most `5(L+1) + (2L+2)(L+1)(2L+2)` bits in the defined encoding. The cost of answering each query remains separate.
* [Box.lean](IP/Box.lean) proves a finite radius for unrestricted signed systems by rounding points and slacks along a segment and applying a pigeonhole argument. After clearing denominators the radius is the product of the row terms `1 + |b| + ∑ᵢ |aᵢ|`, minus one. [BitSize.lean](IP/BitSize.lean) controls its binary width.

The project uses structural and well-founded recursion, pattern matching and decidable tests. The authored Lean sources contain no explicit `if … then … else` expressions. The analytic package uses noncomputable real integrals. The executable solvers are in the root package.

### Example

```lean
import IP
open IP

def coeff (a b : Rat) : Rational.Coeff 2 := Fin.cases a (fun _ => b)
def constraints : Rational.System 2 :=
  [⟨coeff 1 2, 5⟩, ⟨coeff (-1) 0, 0⟩, ⟨coeff 0 (-1), 0⟩]

#eval Gaussian.feasible constraints
#eval Nested.feasible constraints
#check IP.main
#print axioms IP.main
```

[Tests/Smoke.lean](Tests/Smoke.lean) checks that both optimizers return the point `[1, 2]` for this system and objective `x + 3y`. Other tests cover signed fractions, impossible parity, unbounded rays, dimension zero and wide intervals.

## The shared value estimate and mask selection

Both drafts use a lattice search. Start with [Search.integer_phase](Geometry/IPGeometry/IntegerPhase.lean) for integer basis input and [Search.phase](Geometry/IPGeometry/PhaseMain.lean) for a rational dual basis with a separation and length bound. The common proof runs down through [Search.adaptive](Geometry/IPGeometry/AdaptiveMain.lean) for the sequence of moves and [Search.main](Geometry/IPGeometry/SearchMain.lean) for a single move. See [Search.value_bound](Geometry/IPGeometry/SearchMain.lean) for a single estimate. The Lean functions `chooseMove` and `valueEstimate` take the rational entries of a dual basis, a move budget `J`, a confidence index `k` and a list of bits. Rank must be positive for these results. The correctness statements require the input entries to represent the given basis.

Here `m` is the lattice rank. The value is the maximum, over positive semidefinite trace-one forms, of the Haar mean of squared distance to the dual lattice. One estimate has relative error at most `ε = 1/(10(J+1))` except on a fraction at most `2^(-k)` of words. The selected mask attains at least `(1−ε)/(1+ε)` of the best candidate value with the same failure bound. Its estimates reuse the same word with confidence index `k+m`. These are fixed-length fair-word experiments. They do not depend on a supplied accuracy guarantee.

| Proof step | Files |
| --- | --- |
| Compare rational estimates for every parity mask and count failed words | [ValueMain](Geometry/IPGeometry/ValueMain.lean), [RealSelection](Geometry/IPGeometry/RealSelection.lean), [TableRisk](Geometry/IPGeometry/TableRisk.lean) |
| Compute the inverse, test the form, and minimize over a finite box of integer translations | [Compute](Geometry/IPGeometry/Compute.lean), [Inverse](Geometry/IPGeometry/Inverse.lean), [RegularTest](Geometry/IPGeometry/RegularTest.lean), [Semidefinite](Geometry/IPGeometry/Semidefinite.lean), [ClosestBox](Geometry/IPGeometry/ClosestBox.lean) |
| Bound error from a common sample, regularization and empirical maximization | [ValueEstimator](Geometry/IPGeometry/ValueEstimator.lean), [ValueAccuracy](Geometry/IPGeometry/ValueAccuracy.lean), [Empirical](Geometry/IPGeometry/Empirical.lean), [EmpiricalGrid](Geometry/IPGeometry/EmpiricalGrid.lean) |
| Decode fair bits and prove simultaneous concentration over all regularized forms | [RandomBits](Geometry/IPGeometry/RandomBits.lean), [ValueSampling](Geometry/IPGeometry/ValueSampling.lean), [UniformEstimate](Geometry/IPGeometry/UniformEstimate.lean), [FormNet](Geometry/IPGeometry/FormNet.lean), [Sampling](Geometry/IPGeometry/Sampling.lean) |
| Identify the Haar integral, prove convergence for singular forms and show the maximum exists | [Attainment](Geometry/IPGeometry/Attainment.lean), [Singular](Geometry/IPGeometry/Singular.lean), [ContinuousValue](Geometry/IPGeometry/ContinuousValue.lean), [TorusGrid](Geometry/IPGeometry/TorusGrid.lean) |
| Update both bases, prove determinant growth and bound the reduced prefix | [DualMove](Geometry/IPGeometry/DualMove.lean), [IndexTwo](Geometry/IPGeometry/IndexTwo.lean), [PhasePrefix](Geometry/IPGeometry/PhasePrefix.lean), [Prefix](Geometry/IPGeometry/Prefix.lean) |

For one estimate let `d = 1000*(J+1)`, `w = m² * (1 + floor(log₂(2*d²*m²+1)))` and `r = 1 + floor(log₂(20*d))`. The proof uses `64*d²*(w+k+1)` draws of `m*r` bits each. [Estimator.table_coin_bound](Geometry/IPGeometry/SampleSize.lean) bounds the total for an entire table by `2^35 * (m+J+k+2)^7` bits. [Smoke.lean](Geometry/Smoke.lean) tests small exact computations, including a sample at 2/3 with value 1/9 on the unit lattice.

**Cost limitation.** The reference search enumerates `(16*d*m^4+m+1)^(m²)` matrix candidates. Closest-vector search enumerates `(2*K+1)^m` translations, with `K` depending on the magnitudes of the basis and its inverse. These searches exceed the paper's budget. The project also proves two ingredients of a faster ellipsoid implementation. A supporting matrix gives a separating inequality at each query, and the near-optimal region contains a ball with an explicit radius. The computation of the endpoint is executable. The rank reduction below proves existence of the next section in real coordinates. Efficient extraction and repeated search across phases still need implementations.

### What one phase proves

The starting lattice is recorded before any moves. For an integer row basis the code computes the dual and a binary upper bound on an initial vector length. The formulas in [PhaseBudget](Geometry/IPGeometry/PhaseBudget.lean) determine a polynomial number of moves from that bound and the dimension. The selector updates its rational input after each move using a fresh block of the original word. [WordRisk](Geometry/IPGeometry/WordRisk.lean) bounds the first failed block without assuming independence of the adaptively chosen bases.

Except for a fraction at most `2^(-k)` of words, one of the following holds.

* The recorded lattice has normalized determinant at most `√m · ballConstant · τ`, where `τ` is the infimum of normalized determinants over all positive-rank sublattices.
* The endpoint has a short-vector span of strictly smaller, positive rank. Intersecting that span with the starting lattice gives a separated lattice whose value is at least four fifths of the starting value.

[PhaseDrop](Geometry/IPGeometry/PhaseDrop.lean) identifies the intersection exactly. [ShortBasis](Geometry/IPGeometry/ShortBasis.lean) proves that sufficiently short vectors span a separated lattice of small covolume. [ShortRank](Geometry/IPGeometry/ShortRank.lean) proves rank loss once the covolume is large. This proof uses all vectors up to the cutoff and leaves the fast LLL implementation open. The two outcomes form a mathematical disjunction. The program does not test for a definite optimizer or compute `τ`.

### Determinant comparison in Appendix A.1

[Density.main](Geometry/IPGeometry/DensityMain.lean) proves `F ≥ 1/(ballConstant² · τ²)` in every positive rank, with `ballConstant = exp(1) · √(4π)`. Every maximizing form has a range spanned by primal lattice points. The exact lattice section in that range has the same value and normalized determinant at most `√r/(2√F)`, where `r` is the dimension of the range.

1. [OptimizerRange](Geometry/IPGeometry/OptimizerRange.lean) identifies the projected dual basis and the saturation of the primal. [RetainingMove](Geometry/IPGeometry/RetainingMove.lean) proves exact retention by some parity kernel for every singular optimizer.
2. [Voronoi](Geometry/IPGeometry/Voronoi.lean) proves that ties have measure zero. [CellIntegral](Geometry/IPGeometry/CellIntegral.lean) relates the integral on the cell to Haar averaging on the quotient. [CellVariation](Geometry/IPGeometry/CellVariation.lean) uses dominated convergence to take the first variation.
3. [CellIsotropy](Geometry/IPGeometry/CellIsotropy.lean) proves the centered covariance is exactly `F · I`. [SymmetricCover](Geometry/IPGeometry/SymmetricCover.lean) and [CellUpper](Geometry/IPGeometry/CellUpper.lean) use this identity to obtain the rank-dependent upper bound.
4. The stronger [Density.DimensionFree](Geometry/IPGeometry/DensityMain.lean) is a proposition. The proof of `Density.of_standard` reduces the remaining uniform upper bound to a fixed dilation covering symmetric isotropic bodies by integer translations. [StandardStable](Geometry/IPGeometry/StandardStable.lean) verifies the standard lattice satisfies the stability hypotheses. The dimension-independent covering is open in this project.

## General geometric prerequisites

The precise all-dimensional targets [Averaged and Stable](Geometry/IPGeometry/CoveringProblems.lean) use Gram determinants in the sublattice span. [CoveringMain](Geometry/IPGeometry/CoveringMain.lean) proves both through dimension one and reduces the remaining claims to dimensions at least two. [AveragedLine](Geometry/IPGeometry/AveragedLine.lean) treats every admissible one-dimensional lattice. [Isotropic](Geometry/IPGeometry/Isotropic.lean) proves the width inequality in every direction and a half-scale cover for every stable one-dimensional lattice.

* [MeanFiber](Geometry/IPGeometry/MeanFiber.lean) passes from finite Minkowski-average covers to the fiber at the limiting mean. [Compose](Geometry/IPGeometry/Compose.lean) combines real covers in arbitrary quotient spaces. [Acceptance](Geometry/IPGeometry/Acceptance.lean) turns a pair of half-covers or a complete dyadic flag into a positive integer certificate.
* [Relaxation](Geometry/IPGeometry/Relaxation.lean) doubles the integral rows and adds one to each right hand side, including the coordinate bounds. The integer solutions are unchanged. If the bounded query has payload `Q`, [RelaxationSize](Geometry/IPGeometry/RelaxationSize.lean) proves the transformed payload is at most `4(n+Q)²`. [InteriorRadius](Geometry/IPGeometry/InteriorRadius.lean) fits a closed ball of radius `2^(-(Q+6))` inside the scaled relaxation around each original feasible point. [QueryScale](Geometry/IPGeometry/QueryScale.lean) computes the first Gaussian scale and bounds its index.
* [LocalCount](Geometry/IPGeometry/LocalCount.lean) uses an upper second-moment bound and integration of translated indicators. If each ball of radius `2√d` meets at most `M` points of the finite set, the whole set in the body has at most `2^(d+1) M` points. [CountingBranch](Geometry/IPGeometry/CountingBranch.lean) converts this result to the bottom-level branch estimate given the local ball count.

## Relation to the manuscripts

| Source | Checked results | Scope |
| --- | --- | --- |
| Gaussian fibers, §§1–3 | [Gaussian.lean](IP/Gaussian.lean), [Projection.lean](IP/Projection.lean), [Wills.lean](IP/Wills.lean), [Gaussian.lean in Geometry](Geometry/IPGeometry/Gaussian.lean) | Enclose candidate integer fibers in projected boxes. Rank axes by dyadic stretches and visit viable fibers in decreasing box weight. The weights and slopes agree with continuous Gaussian formulas for these boxes. |
| Nested projections, §§2 and 4 | [Nested.lean](IP/Nested.lean), [Interval.lean](IP/Interval.lean) | Rank-one transfers pass a coordinate through a chain of central and exterior slabs. The base enumerates integer values. Coverage and pruning preserve all feasible solutions. |
| Nested projections, Lemma 5.1 | [Transfer.lean](IP/Transfer.lean) | In the rank-one case, maximize vertical width using two copies of the system at a common base. Recover a witness, two supporting planes with unit slack and a six-inequality lift. The [real interpretation](Geometry/IPGeometry/Transfer.lean) gives an exact factor-six volume identity on every real base. This is a separate construction with potentially expensive Fourier–Motzkin elimination. |
| Both covering tests | [Cover.lean](IP/Cover.lean) | Compose visible and hidden covers or a chain of covers in rational coordinates. |
| Gaussian fibers, Conjecture 2.1 | [Energy.lean](Geometry/IPGeometry/Energy.lean) | Averaged derivative energy gives a covering for intervals and axis-aligned boxes with the standard integer lattice, allowing nonseparable functions. |
| Gaussian fibers, §§2.1 and 4.3 | [Root.lean](Geometry/IPGeometry/Root.lean), [Exposure.lean](Geometry/IPGeometry/Exposure.lean) | The initial mass of a compact nonempty set inside the root cube lies in `[1,2)`. An exposed section has integral at most the old mass in coordinates satisfying the orthogonal distance identity and volume domination. Lattice normalization is a further step. |
| Gaussian fibers, Lemma 5.1 | [Moments.lean](Geometry/IPGeometry/Moments.lean), [Variation.lean](Geometry/IPGeometry/Variation.lean), [Expansion.lean](Geometry/IPGeometry/Expansion.lean) | On arbitrary compact nonempty convex fibers, translated kernels bound directional moments. Rank-one expansion gives the residual formula for the right derivative, an explicit quadratic remainder, and the mass bounds between the old weight and its Jacobian multiple. |
| Gaussian fibers, §§3.2 and 5 | [Averaging.lean](Geometry/IPGeometry/Averaging.lean), [Sections.lean](Geometry/IPGeometry/Sections.lean) | The total Gaussian weight of a family with compact graph has a right log derivative given by the normalized residual second moment. The finite price passes to the supremum of section masses under the proper-section gap. The stretch transition still requires that gap and the determinant gain. |
| Gaussian fibers, §7 | [Lift.lean](Geometry/IPGeometry/Lift.lean) | A finite tangent grid, slack-box volumes and integrated relative error at most `2/L` for reciprocal accuracy `L ≥ 2`. The lift has `8192 n²L+1` slack variables. [PiBounds](Geometry/IPGeometry/PiBounds.lean) computes a lower approximation of π with error at most 1/t by pairing terms of two arctangent series. The random polytope sampler remains open. |
| Integer programming, §6.2 | [Rounding.lean](Geometry/IPGeometry/Rounding.lean) | Rounding rational entries down to the specified dyadic mesh and adding the diagonal correction gives both inequalities for the Gram form on the hidden space. |
| Both lattice searches | [LatticeSearch.lean](IP/LatticeSearch.lean) | Enumerate parity kernels, prove index two and show preservation of a section in an integral hyperplane. Bound phase length and accumulated loss given the relative-error guarantees and rank decrease. |
| Isotropic coverings, §3.3 and integer programming, §7.1 | [Vanishing.lean](Geometry/IPGeometry/Vanishing.lean) | Derive a finite list of one- and two-coordinate probability vectors from a zero-dimensional minimizer condition. The weighted complex analytic estimate needed to deduce lattice covering is still missing. |
| Integer programming, recovery and failure budgets | [Recovery.lean](IP/Recovery.lean), [Risk.lean](IP/Risk.lean) | Binary search, optimization and first-failure estimates. The risk lemmas require bounds on each randomized call. |

## What the cost proofs establish

[GaussianTree.tree_bound](Geometry/IPGeometry/GaussianTree.lean) bounds depth, level mass, node count and total mass of a tree satisfying the local inequalities in `Recurrence`. Its per-level bound is `2 exp(C n)` with a constant independent of the number of scales. [Nested.scheduled_bound](Geometry/IPGeometry/Nested.lean) gives an explicit polynomial prefactor times a fixed base to the power `n` for a `Run` satisfying local section estimates and the root bounds. The Std package also contains rational versions of the two accounts.

[ProjectionSize.exponential_projection](IP/ProjectionSize.lean) proves a concrete obstruction for the two coordinate implementations. Take the equation `2(x+y) = 2·2^k+1` as two inequalities. It is infeasible over the integers. With the automatically computed radius the bounded query uses at most `4k+28` bits, yet both projected candidate lists contain at least `2^k+2` integers. This holds for either Gaussian coordinate order and every nested height. The theorem counts candidates before recursive feasibility checks. The oblique coordinate `x+y` would immediately detect the obstruction. This example concerns the implemented coordinate searches only.

A large candidate list is compatible with the polynomial query guarantees in `IP.main`. Neither recurrence is asserted for those searches. A bit-time analysis must charge the work inside each query.

### Remaining proof obligations

1. Extend the covering arguments beyond boxes to the full averaged covering problem in the Gaussian draft and the stable isotropic covering required by the nested draft. The long manuscript and the isotropic-coverings manuscript describe analytic arguments that are not fully formalized here.
2. Establish the general branch, exposure, transfer and section-mass estimates for actual geometric states. In particular, coordinate boxes can lose correlations in the original inequalities.
3. Construct and verify the remaining lattice searches, closest-vector routines, covariance and volume sampling, rounding and enumeration with polynomial-bit intermediate data and per-call error and time bounds. The respective lists are Gaussian §2.6 and nested §2.4.
4. Construct the two finite programs and prove their simulations. This includes producing the actual query traces, local work bounds, first-failure partitions, overhead bounds and a deadline on failed paths. The target for Gaussian Theorem 1.1 and nested Theorem 1.2 is randomized time `2^O(n) poly(L, log(1/δ))`, with the nested constant allowed to depend on the covering constant.
