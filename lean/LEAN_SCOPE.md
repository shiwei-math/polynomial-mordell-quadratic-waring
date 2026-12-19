# Lean verification of the quadratic Waring exponent, lattice and order bounds

**COMPLETE PROOF** for the ten locked propositions below. The [paper](../main.pdf)
uses the original upper bound and the new lower bound to compute the
growth exponent in Theorem 1.

## Frozen interfaces

| Specification | SHA-256 | Lock |
| --- | --- | --- |
| [Spec.lean](MordellWaring/Spec.lean) | `037f4ca23b71d54d773c02d66b0fa5d8afb93a2e072d83bdf77b37d85ae9581f` | [SPEC.lock](SPEC.lock) |
| [ExponentSpec.lean](MordellWaring/ExponentSpec.lean) | `c93c2e47ee2fd06072a66e32e45edfcfe90df437987c64155b94ce756f551ccf` | [EXPONENT_SPEC.lock](EXPONENT_SPEC.lock) |

The four original propositions and the six propositions in
`MordellWaring.ExponentSpec` are definitions. Each theorem states its
quantifiers explicitly. Importing [Main.lean](MordellWaring/Main.lean)
exports both groups. [CheckAxioms.lean](MordellWaring/CheckAxioms.lean)
checks the ten declarations against their respective propositions.

`Mat m n R` abbreviates `Matrix (Fin m) (Fin n) R`. The map `realMat` casts each integral entry into $\mathbb R$. Positivity, semidefiniteness, and rank use this real matrix. For the lattice theorems, Gram equalities and minors hold over $\mathbb Z$. Both `N = 0` and redundant columns are permitted.

## Theorems

Write $L_d = \lceil\log_2(2d)\rceil$ and $W(d)=4096d^2 L_d$. The natural-number definitions use `Nat.clog 2 (2 * d)` and integer powers. `MordellWaring.L_ceiling` and `MordellWaring.radix_ceiling` prove the corresponding real ceiling formulas.

### Pair incidences and growth in Theorem 1

Write $d=4^t$, $s=7t$, $m=\lfloor d^2/(128s^2)\rfloor$ and
$H=\lfloor m/256\rfloor$ for $t\ge1024$. For arbitrary dimension $D$, put
$R(D)=D^2/(12845056(\log_2 D)^2)$.

| Theorem in `MordellWaring` | Checked conclusion |
| --- | --- |
| [`signed_count`](MordellWaring/SignedCount.lean) | For $d,L\ge1$ and any $H\ge0$, the set of trace-$L$ integral Grams with an $H$-row integral factor is finite. Its cardinality is at most $2^L\binom{Hd+L}L\le [6(1+Hd/L)]^L$. Zero rows allow shorter factors. |
| [`pair_recovery`](MordellWaring/PairRecovery.lean) | More than half of the ordered $m$-tuples of $s$-subsets are injective and recoverable. Every $s$-set with all distinct pairs covered by the tuple is an entry of that tuple. |
| [`power_obstruction`](MordellWaring/PowerBound.lean) | In dimension $4^t$ there is a positive definite integral Gram of trace $ms+d$ with a binary factor containing an identity block. Every integral factor has more than $H$ rows. |
| [`gram_lower_bound`](MordellWaring/LowerBound.lean) | For each $D\ge4^{1024}$ there is such a positive definite Gram with a binary identity-block factor for which every integral factor has strictly more than $R(D)$ rows. |
| [`gZ_lower_bound`](MordellWaring/LowerBound.lean) | $R(D)<g_{\mathbb Z}(D)$ for $D\ge4^{1024}$, using `WithTop.map` into the extended reals with a top element. |
| [`growth_exponent`](MordellWaring/GrowthExponent.lean) | The quotient $\log g_{\mathbb Z}(d)/\log d$ tends to $2$ along the natural numbers. |

`gZ_coe` identifies `gZ d` with the coercion of `gZ_nat d` for every
dimension. `gZ_nat_spec` proves that this finite value suffices for every
input. `gZ_nat_lower_bound` and `gZ_nat_upper_bound` are its two numerical
bounds.

### Original statements

| Fully qualified theorem | Checked conclusion |
| --- | --- |
| `MordellWaring.mordell_waring_poly` | For $d\ge 1$ every $A\in \mathbb Z^{N\times d}$ has a replacement $B$ with at most $W(d)$ rows and $B^T B=A^T A$. |
| `MordellWaring.short_dual_primitive_embedding` | A positive definite integral Gram matrix satisfying the shortest-projection criterion has a factor with exactly $H$ rows and an explicitly selected square submatrix of determinant $1$ or $-1$. |
| `MordellWaring.large_minimum_and_scaling_embedding` | Squared minimum at least $d^2T$ gives such a primitive factor. For an integral PSD matrix of any size and positive rank $d$, every integer $s\ge dT$ yields a factor of $sG$ with at most $H$ rows. Every failing rank is strictly greater than $\sqrt{s/L_s}/64$ for $s\ge1$. |
| `MordellWaring.order_pythagoras_poly` | For any ring with involution finite free over $\mathbb Z$ of rank $e\ge1$, coefficient matrices on $d\ge1$ variables compress to at most $W(ed)$ rows preserving $A^*A$. Sums of ordinary squares compress to $W(e)$ terms. |

The two modes of the embedding theorems use the following parameters.

| Mode | $M$ | $T$ | $H$ |
| --- | --- | --- | --- |
| `Mode.small` | $4096dL_d$ | $M$ | $64dL_d$ |
| `Mode.linear t ht`, $t\ge1$ | $4096td$ | $M B_0^2$ | $5(t+2)d$ |

Here $B_0=\lceil(4Md)^{1/(2t)}\rceil$. In `linear_thresholds` the two thresholds $d^2T$ and $dT$ are bounded respectively by $C(t)d^{3+2/t}$ and $C(t)d^{2+2/t}$, with $C(t)=(16384t)(16384t)^{1/t}$.

`ShortDual G T` uses a unimodular primal basis change $U$ and an upper triangular real matrix $V$ with positive diagonal. Setting $D=U^T G U$ gives $VDV^T=I$, so $V^T V=D^{-1}$. The columns of $V$ are dual basis vectors in orthonormal coordinates. Removing the first $i$ coordinates projects off the preceding columns. The final quantified inequality in `ShortDual` compares the squared pivot $z_i=V_{ii}^2$ to every projected nonzero integral combination. The threshold is $Tz_i\le1$ at every index. `shortDual_iff_last_record` proves exact equivalence with $q_d\le 1/T$ for positive $T$. `dual_flag` proves existence of the reduced frame for every positive definite integral input. The minimum and scaling theorems discharge the size conditions internally.

## Additional exported consequences

All names below are in the `MordellWaring` namespace.

- `PrimitiveGram.torsion_free` proves injectivity and torsion-freeness of the quotient by the range. `unit_minor_splits` supplies a left inverse over $\mathbb Z$. `scaling_primitive_image` proves that even for a singular input one can choose the scaled factor so its image is primitive.
- `gZ_bound`, `phi_lower_bound`, and `pythagoras_bound` state the numerical inequalities for the least uniform row bound, first failing rank, and Pythagoras number. The definitions take the value infinity if their defining sets are empty. `phi_lower_bound` retains the strict inequality. `failures_iff_posDef` proves that the same failing ranks arise with positive definite inputs of exactly that size. `compress_rank` charges the Waring bound to the actual real Gram rank. The Pythagoras theorem only needs a finite free underlying additive group.
- `order_free_pairings` preserves $\sum_i f_i(x)^* f_i(y)$ simultaneously for every pair $x,y$ on the free right module. `order_rational_pairings` treats a $\mathbb Z$-torsion-free right module $X$ with an $R$-linear equivalence of $X\otimes_{\mathbb Z}\mathbb Q$ and $R^d\otimes_{\mathbb Z}\mathbb Q$. An equivalence over the rationalized order restricts to this hypothesis. `order_module_pairings` uses generators after clearing denominators. `order_generated_pairings` uses the actual additive rank of the subgroup generated by the input forms and keeps each output form in that subgroup. The generated-span witnesses obey the rational-rank bound since the span has rank at most $ed$. This last comparison and the identification of real Gram rank with real column rank are elementary steps in reading the exported results.
- `scalar_squares` works without an involution. For a totally real order of additive rank $e$, `pythagoras_bound` thus has the requested value $4096e^2L_e$. No separate arithmetic classification of orders enters these inequalities.

## Proof guide

1. **Integral pivots.** `RadixFourSquares.lean` divides $p-1$ by $b^2$ at each step. A place contributes one leading coordinate and four coordinates from `Nat.sum_four_squares`, allowing zero coordinates. `radix_four_squares` gives $x_0=1$, $x^Tx=p$ and at most $5(1+\lfloor\log_{b^2}p\rfloor)$ entries. `Chain.kernel_basis` gives short integral columns, squared norm at most $b^2+1$, with unique integral coordinates for every kernel element.
2. **Choosing rows.** `Quadratic.lean` and `BssBarrier.lean` prove the two-point bound, triangular rounding, the inverse-trace shift by a variational inequality, and the Sherman-Morrison update. `round_row` works with each fixed PSD test $P$ and obtains $w^TPw\le5\operatorname{tr}(P)/(4M)$.
3. **Elimination.** `Active.lean` tracks the normalized active Gram $C$, its diagonal bound, and the positive gap $C-(1/2-4k/M)I$ with inverse trace at most $2d$. `Coordinates.lean` and `Pivot.lean` implement an exact completion of squares for one appended coordinate $a$ at a time. The normalization has square $(p+a^2)/p$ for the previous squared norm $p$. This realizes the rank-one costs directly. The reduced dimension uses a Schur complement with the same trace upper bound.
4. **Flags and volume.** `Unimodular.lean`, `Tail.lean` and `DualFlag.lean` choose shortest covectors by minimizing an integral adjugate form and extending primitive directions by unimodular operations. `Projection.lean` gives the projected dual identity as equality of sets in orthonormal coordinates. `CubeBound.lean` applies Mathlib's geometry of numbers theorem to an open sup-norm cube. `Record.lean` groups consecutive equal running maxima $q_j$ to prove $\prod_j(q_j/z_j)\le d^d$.
5. **Row counts.** `DigitBudget.lean` and `Parameters.lean` use integer powers to bound the total digit count, including every prefix. `Assembly.lean` and `Embedding.lean` track the selected unitriangular minor through the induction and undo the unimodular basis change. `ParameterFormulas.lean` proves the stated real exponent estimates.
6. **Uniform conclusions.** `Singular.lean` removes null directions by integral coordinate maps. `Thresholds.lean` proves the minimum, scaling, and failed-rank estimates. `Eutaxy.lean` bounds the number of rows nonzero on a whole restricted lattice by its dimension divided by its squared dual minimum. `Peeling.lean` keeps those rows with all cross terms, reducing the dimension of the remaining problem by strong induction.
7. **Orders.** `Orders.lean` expands both factors in an integral basis and preserves every ordered additive pairing. `RationalModules.lean` clears denominators using localization and `OrderForms.lean` specializes to free modules and generated subgroups. `Consequences.lean` handles the integral splitting and least-value formulations.
8. **Signed factors.** `SignedCount.lean` bounds the sum of absolute values by the trace. A slack coordinate gives a multiset of size $L$ on $Hd+1$ symbols. The support of the absolute values embeds in $L$ bit positions. One term of a binomial expansion and $\exp(1)<3$ give the real bound.
9. **Finite averages.** `FiniteDraws.lean` counts supersets to bound the probability of a specified $r$-subset by $(s/d)^r$. `PairTests.lean` constructs the two truncated tests. `TruncatedMoment.lean` bounds $m(\mathbb E[2^Z]-1)$ by $f/128+1$ for $f$ tested pairs. `FiniteMarkov.lean` gives the bound $2^{2-63f/64}$. For a fixed label $i$ the product runs over the other labels with just $X_i=x$ specified.
10. **Recovery.** `IncidenceSizes.lean` and `IncidenceBounds.lean` give uniform estimates for the finite sums. The proof bounds each term for $r\ge3$ by $2^{-t/8}$ and each union cost for a fixed difference $b$ by $2^{-t/2}$. Each sum has at most $s$ terms. `RecoveryCosts.lean` bounds each of the three failure probabilities by $1/8$. `PairRecovery.lean` uses a maximizing index only to show that an extra clique forces a test to pass.
11. **Lower bound and exponent.** `IncidenceGram.lean` constructs $I+A^{\mathsf T}A$ from the incidence matrix and proves the $m!$ multiplicity bound. `PowerBound.lean` compares the two counts strictly. `LowerBound.lean` adds zero columns to the incidence matrix and uses the full identity in dimension $D$. Restricting columns recovers the smaller Gram. `GrowthExponent.lean` squeezes the logarithmic quotient using $\log x=o(x)$.

## Reproduction and audit

Lean 4.34.1 (commit `5045d0056413266e57c625dcd7c365b10e377c52`), Lake `5.0.0-src+5045d00`, Mathlib `v4.34.1` at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The lockfile `lake-manifest.json` fixes all package revisions.

From an ASCII-only project directory in Windows PowerShell, check the second lock and run

~~~powershell
$expected = (Get-Content -LiteralPath 'EXPONENT_SPEC.lock' -Raw).Trim()
$digest = (Get-FileHash -LiteralPath 'MordellWaring/ExponentSpec.lean' -Algorithm SHA256).Hash.ToLowerInvariant()
if ($expected -cne "$digest  MordellWaring/ExponentSpec.lean") { throw 'Exponent specification mismatch' }
.\Build.ps1
~~~

The script takes the Elan installation from `ELAN_HOME` or `$HOME/.elan`.
Use `-ElanHome` for a different location. The script verifies `SPEC.lock`,
scans the sources, obtains the Mathlib cache, checks the package revisions,
prebuilds dependency chains in sequence and audits the resulting environment.
The separate command above verifies `EXPONENT_SPEC.lock`.

The main commands use a single Lake build. This version of Lake uses the
Lean thread setting.

~~~powershell
$env:LEAN_NUM_THREADS = '4'
lake exe cache get
lake build
lake env lean MordellWaring/CheckAxioms.lean
lake env leanchecker MordellWaring.Main
$env:LEAN_NUM_THREADS = '1'
lake env leanchecker -v --fresh MordellWaring.Main
$env:LEAN_NUM_THREADS = '4'
~~~

| Recorded check | Result |
| --- | --- |
| Sources | 43 Lean files, 4,717 lines. Both specification hashes matched. The source scan found no prohibited tokens. |
| Dependencies | `lake exe cache get` exited 0 with 8,908 files already decompressed. All nine revisions matched the manifest and had clean tracked files. |
| Build | `lake build` exited 0 with 2,934 jobs and no warnings or errors. The build used the existing artifacts for the original dependencies. |
| Frozen statements | `lake env lean MordellWaring/CheckAxioms.lean` exited 0. Ten type checks and 51 dependency reports passed. Every selected declaration used exactly the three standard axioms. |
| All public theorem headers | Of 308 reports, 282 listed all three axioms, 18 listed `propext` and `Quot.sound`, 7 listed `propext` alone and 1 listed `Quot.sound` alone. |
| Kernel replay | Both replay commands exited 0. The fresh run used one thread. |

The distributed script generates logs under `audit/`. The distribution
contains source files only. The reports for the ten locked results were

~~~text
'MordellWaring.mordell_waring_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'MordellWaring.short_dual_primitive_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
'MordellWaring.large_minimum_and_scaling_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
'MordellWaring.order_pythagoras_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'MordellWaring.signed_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'MordellWaring.pair_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
'MordellWaring.power_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'MordellWaring.gram_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MordellWaring.gZ_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MordellWaring.growth_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The bundled `leanchecker` rechecks the target module against its imports
in the ordinary run. The fresh run replays the transitive environment from
an empty kernel environment. Both use Lean's own kernel.

## Boundary of the certificate

These proofs are noncomputable. The certificate covers the signed count
and the pair-incidence argument of Section 2. The independent packing
argument of Appendix A, the bit bound, the shorter pivot and improved
thresholds, Theorem 2 on extremal orders, the obstructions of Section 6,
the numerical examples and Theorems 4 and 5 remain outside this
formalization.

Version 3 keeps the ten locked propositions and the numbering of
Theorems 1 through 5 unchanged. The integral bilinear equality in
Theorem 2, the rank-seven and rank-eight bounds in Theorem 6, and
the method limits in Theorem 7 are outside the Lean certificate.
The manuscript gives the proofs. The [Python verifier](../verify_certificates.py)
and [C++17 search](../ternary_certificate.cpp) check the finite parts
by exact arithmetic.
