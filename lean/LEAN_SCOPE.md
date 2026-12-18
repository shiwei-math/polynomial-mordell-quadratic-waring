# Lean verification of the Mordell, lattice, and order bounds

**COMPLETE PROOF** for the four propositions in the locked specification.
The following tables distinguish these four propositions from the additional
declarations used for Theorems 1 and 2 of the [paper](../main.pdf).

## Frozen interface

`MordellWaring/Spec.lean` has 88 lines. Its SHA-256, also in `SPEC.lock`, is

```text
037f4ca23b71d54d773c02d66b0fa5d8afb93a2e072d83bdf77b37d85ae9581f
```

The four `MordellWaring.Spec` declarations are definitions of propositions. They introduce no proof constants. `MordellWaring/Main.lean` gives the four theorems with the quantifiers written out. `MordellWaring/CheckAxioms.lean` assigns each theorem to its locked proposition, providing a separate type check after compilation.

`Mat m n R` abbreviates `Matrix (Fin m) (Fin n) R`. The map `realMat` casts each integral entry into ℝ. Positivity, semidefiniteness, and rank use this real matrix. For the lattice theorems, Gram equalities and minors hold over ℤ. Both `N = 0` and redundant columns are permitted.

## Theorems

Write $L_d = \lceil\log_2(2d)\rceil$ and $W(d)=4096d^2 L_d$. The natural-number definitions use `Nat.clog 2 (2 * d)` and integer powers. `MordellWaring.L_ceiling` and `MordellWaring.radix_ceiling` prove the corresponding real ceiling formulas.

| Fully qualified theorem | Checked conclusion |
| --- | --- |
| `MordellWaring.mordell_waring_poly` | For $d\ge 1$ every $A\in \mathbb Z^{N\times d}$ has a replacement $B$ with at most $W(d)$ rows and $B^T B=A^T A$. |
| `MordellWaring.short_dual_primitive_embedding` | A positive definite integral Gram matrix satisfying the shortest-projection criterion has a factor with exactly $H$ rows and an explicitly selected square submatrix of determinant $1$ or $-1$. |
| `MordellWaring.large_minimum_and_scaling_embedding` | Squared minimum at least $d^2T$ gives such a primitive factor. For an integral PSD matrix of any size and positive rank $d$, every integer $s\ge dT$ yields a factor of $sG$ with at most $H$ rows. Every failing rank is strictly greater than $\sqrt{s/L_s}/64$ for $s\ge1$. |
| `MordellWaring.order_pythagoras_poly` | For any ring with involution finite free over ℤ of rank $e\ge1$, coefficient matrices on $d\ge1$ variables compress to at most $W(ed)$ rows preserving $A^*A$. Sums of ordinary squares compress to $W(e)$ terms. |

The two modes of the embedding theorems use the following parameters.

| Mode | $M$ | $T$ | $H$ |
| --- | --- | --- | --- |
| `Mode.small` | $4096dL_d$ | $M$ | $64dL_d$ |
| `Mode.linear t ht`, $t\ge1$ | $4096td$ | $M B_0^2$ | $5(t+2)d$ |

Here $B_0=\lceil(4Md)^{1/(2t)}\rceil$. In `linear_thresholds` the two thresholds $d^2T$ and $dT$ are bounded respectively by $C(t)d^{3+2/t}$ and $C(t)d^{2+2/t}$, with $C(t)=(16384t)(16384t)^{1/t}$.

`ShortDual G T` uses a unimodular primal basis change $U$ and an upper triangular real matrix $V$ with positive diagonal. Setting $D=U^T G U$ gives $VDV^T=I$, so $V^T V=D^{-1}$. The columns of $V$ are dual basis vectors in orthonormal coordinates. Removing the first $i$ coordinates projects off the preceding columns. The final quantified inequality in `ShortDual` compares the squared pivot $z_i=V_{ii}^2$ to every projected nonzero integral combination. The threshold is $Tz_i\le1$ at every index. `shortDual_iff_last_record` proves exact equivalence with $q_d\le 1/T$ for positive $T$. `dual_flag` proves existence of the reduced frame for every positive definite integral input. The minimum and scaling theorems discharge the size conditions internally.

## Additional exported consequences

All names below are in the `MordellWaring` namespace.

- `PrimitiveGram.torsion_free` proves injectivity and torsion-freeness of the quotient by the range. `unit_minor_splits` supplies a left inverse over ℤ. `scaling_primitive_image` proves that even for a singular input one can choose the scaled factor so its image is primitive.
- `gZ_bound`, `phi_lower_bound`, and `pythagoras_bound` state the numerical inequalities for the least uniform row bound, first failing rank, and Pythagoras number. The definitions take the value infinity if their defining sets are empty. `phi_lower_bound` retains the strict inequality. `failures_iff_posDef` proves that the same failing ranks arise with positive definite inputs of exactly that size. `compress_rank` charges the Waring bound to the actual real Gram rank. The Pythagoras theorem only needs a finite free underlying additive group.
- `order_free_pairings` preserves $\sum_i f_i(x)^* f_i(y)$ simultaneously for every pair $x,y$ on the free right module. `order_rational_pairings` treats a ℤ-torsion-free right module $X$ with an $R$-linear equivalence of $X\otimes_{\mathbb Z}\mathbb Q$ and $R^d\otimes_{\mathbb Z}\mathbb Q$. An equivalence over the rationalized order restricts to this hypothesis. `order_module_pairings` uses generators after clearing denominators. `order_generated_pairings` uses the actual additive rank of the subgroup generated by the input forms and keeps each output form in that subgroup. The generated-span witnesses obey the rational-rank bound since the span has rank at most $ed$. This last comparison and the identification of real Gram rank with real column rank are elementary steps in reading the exported results.
- `scalar_squares` works without an involution. For a totally real order of additive rank $e$, `pythagoras_bound` thus has the requested value $4096e^2L_e$. No separate arithmetic classification of orders enters these inequalities.

## Proof guide

1. **Integral pivots.** `RadixFourSquares.lean` divides $p-1$ by $b^2$ at each step. A place contributes one leading coordinate and four coordinates from `Nat.sum_four_squares`, allowing zero coordinates. `radix_four_squares` gives $x_0=1$, $x^Tx=p$ and at most $5(1+\lfloor\log_{b^2}p\rfloor)$ entries. `Chain.kernel_basis` gives short integral columns, squared norm at most $b^2+1$, with unique integral coordinates for every kernel element.
2. **Choosing rows.** `Quadratic.lean` and `BssBarrier.lean` prove the two-point bound, triangular rounding, the inverse-trace shift by a variational inequality, and the Sherman–Morrison update. `round_row` works with each fixed PSD test $P$ and obtains $w^TPw\le5\operatorname{tr}(P)/(4M)$.
3. **Elimination.** `Active.lean` tracks the normalized active Gram $C$, its diagonal bound, and the positive gap $C-(1/2-4k/M)I$ with inverse trace at most $2d$. `Coordinates.lean` and `Pivot.lean` implement an exact completion of squares for one appended coordinate $a$ at a time. The normalization has square $(p+a^2)/p$ for the previous squared norm $p$. This realizes the rank-one costs directly. The reduced dimension uses a Schur complement with the same trace upper bound.
4. **Flags and volume.** `Unimodular.lean`, `Tail.lean` and `DualFlag.lean` choose shortest covectors by minimizing an integral adjugate form and extending primitive directions by unimodular operations. `Projection.lean` gives the projected dual identity as equality of sets in orthonormal coordinates. `CubeBound.lean` applies Mathlib's geometry of numbers theorem to an open sup-norm cube. `Record.lean` groups consecutive equal running maxima $q_j$ to prove $\prod_j(q_j/z_j)\le d^d$.
5. **Row counts.** `DigitBudget.lean` and `Parameters.lean` use integer powers to bound the total digit count, including every prefix. `Assembly.lean` and `Embedding.lean` track the selected unitriangular minor through the induction and undo the unimodular basis change. `ParameterFormulas.lean` proves the stated real exponent estimates.
6. **Uniform conclusions.** `Singular.lean` removes null directions by integral coordinate maps. `Thresholds.lean` proves the minimum, scaling, and failed-rank estimates. `Eutaxy.lean` bounds the number of rows nonzero on a whole restricted lattice by its dimension divided by its squared dual minimum. `Peeling.lean` keeps those rows with all cross terms, reducing the dimension of the remaining problem by strong induction.
7. **Orders.** `Orders.lean` expands both factors in an integral basis and preserves every ordered additive pairing. `RationalModules.lean` clears denominators using localization and `OrderForms.lean` specializes to free modules and generated subgroups. `Consequences.lean` handles the integral splitting and least-value formulations.

## Reproduction and audit

Lean 4.34.1 (commit `5045d0056413266e57c625dcd7c365b10e377c52`), Lake `5.0.0-src+5045d00`, Mathlib `v4.34.1` at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The lockfile `lake-manifest.json` fixes all package revisions.

From the extracted project directory in Windows PowerShell run

```powershell
.\Build.ps1
```

The script uses `ELAN_HOME` or `$HOME/.elan`. Supply `-ElanHome` to select a different installation. It checks the digest, scans the project sources, gets the Mathlib cache before building, checks all dependency commits and tracked files, builds the dependency chains in sequence, then checks the default target and audits the results. Use an ASCII-only path. For the recorded run the local project's build output directory was absent at the start. The Mathlib package cache was retained.

The pinned Lake uses the Lean thread setting. Run only one build at a time.
The following commands give the main steps in an environment with Elan on
the search path. The script also prebuilds dependency chains to limit memory.

```powershell
$env:LEAN_NUM_THREADS = '4'
lake exe cache get
# Build.ps1 prebuilds individual chains here to limit memory usage.
lake build
lake env lean MordellWaring/CheckAxioms.lean
lake env leanchecker MordellWaring.Main
$env:LEAN_NUM_THREADS = '1'
lake env leanchecker -v --fresh MordellWaring.Main
```

| Recorded check | Result |
| --- | --- |
| Project sources | 29 Lean files, 3,190 lines. The initial and final digest checks matched `SPEC.lock`. No prohibited proof tokens were found. |
| Mathlib cache | `lake exe cache get` exited 0 with 8,908 files already decompressed. All nine dependency repositories matched the manifest with clean tracked files. |
| Local rebuild | The 27 modules in the import closure of `MordellWaring.Main` and the root import module rebuilt from source. The final default `lake build` exited 0 with 2,829 jobs. No build warnings or errors. |
| Locked types and selected declarations | `lake env lean MordellWaring/CheckAxioms.lean` exited 0. Four explicit type checks and 33 axiom reports passed. Every selected report listed exactly the three standard axioms. |
| Public theorem declarations | A second Lean file generated by `Build.ps1` printed dependencies for all 206 public theorem headers. The reports had 183 with all three axioms, 16 with `propext` and `Quot.sound`, 6 with `propext` alone, and 1 with `Quot.sound` alone. |
| Kernel replay | Both `lake env leanchecker MordellWaring.Main` and `lake env leanchecker -v --fresh MordellWaring.Main` exited 0. |

The script generates logs under `audit/`, including `axioms.log` and `public-axioms.log`. The distribution contains source files only. The recorded results above refer to the original build of these sources. The distributed script takes its default Elan location from the environment.

The four primary lines from `#print axioms` are reproduced verbatim.

```text
'MordellWaring.mordell_waring_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'MordellWaring.short_dual_primitive_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
'MordellWaring.large_minimum_and_scaling_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
'MordellWaring.order_pythagoras_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`leanchecker` is Lean's bundled kernel replay tool. The default command rechecks the target module against its imports. The fresh replay rechecks the transitive environment from an empty kernel environment. Both use Lean's own kernel. The script records exit codes in `audit/status.log`. A successful default replay emits no text.

## Boundary of the certificate

The Lean proofs are noncomputable. They give the existential inequalities
and algebraic identities above. The bit bound in Section 2.3, the limitations
in Section 4, the Hermitian existence theorem, the repeated targets and
the higher powers in Sections 6 through 8 lie outside the certificate.
