# The growth exponent of the quadratic Waring function and extremal Pythagoras numbers of totally real orders

[Shiwei Chen](https://orcid.org/0009-0001-2523-700X)<br>
Nanjing Tech University, Nanjing 211816, China<br>
[zabc@njtech.edu.cn](mailto:zabc@njtech.edu.cn)

Version 3.0.0 &middot; Manuscript dated December 20, 2026 &middot; [MIT license](LICENSE)

[Paper](main.pdf) &middot; [LaTeX source](main.tex) &middot; [Exact certificates](verify_certificates.py) &middot; [Ternary search](ternary_certificate.cpp) &middot; [Lean scope](lean/LEAN_SCOPE.md) &middot; [Citation](CITATION.cff)

[Zenodo concept DOI, 10.5281/zenodo.25392546](https://doi.org/10.5281/zenodo.25392546) &middot; [Zenodo v3, 10.5281/zenodo.25424249](https://doi.org/10.5281/zenodo.25424249) &middot; [Zenodo v2, 10.5281/zenodo.25395771](https://doi.org/10.5281/zenodo.25395771) &middot; [Zenodo v1, 10.5281/zenodo.25392547](https://doi.org/10.5281/zenodo.25392547) &middot; [Hexagon v1](https://hexagonmath.org/2612.03979v1)

## Main results

Version 3 preserves the numbering of Theorems 1 through 5 and the
independent proof in Appendix A. It answers the bilinear question
following Theorem 2 in version 2 and adds Theorems 6 and 7.
The Lean development is unchanged. Its scope is listed below.

### Integral bilinear length and extremal orders

**COMPLETE PROOF** in Theorem 2. Let $B(r,e)$ be the largest minimal
length among polynomials that are sums of squares of integral bilinear
forms in groups of $r$ and $e$ variables. For an order $R$ in a totally
real field of degree $e$, let $g_R(r)$ measure sums of squares of
linear forms in $r$ free variables. For all positive $r,e$, with the
maximum over totally real fields,

$$
g_R(r)\le\max_{[K:\mathbb Q]=e}g_{\mathcal O_K}(r)
=B(r,e)=g_{\mathbb Z}(re).
$$

A fixed Gram can lose length on restriction to products. For example,
the product of two binary sums of two squares has a four-row identity
Gram and a two-square decomposition. A block shear makes the restricted
integral positive semidefinite Gram unique. The inverse shear then
recovers every competing integral factor with its row count unchanged.

For $e\ge2$ one sequence of cyclic totally real fields with pairwise
coprime squarefree conductors attains the maximum eventually for each
fixed $r$, simultaneously for any fixed finite list of arities.
In any fixed totally real field the orders $\mathbb Z+m\mathcal O_K$
attain it for all sufficiently large $m$ at each fixed $r$.

In particular $P(R)=g_R(1)$, and the maximum of $P(\mathcal O_K)$ in
degree $e$ is $g_{\mathbb Z}(e)$, with growth exponent two. The maxima
in degrees five and six are 8 and 10. Individual fields may have
smaller values. The statement concerns free variables. Equality with
the general lattice invariant $G_R(r)$ and universal rank are separate
questions.

### Seven and eight variables

**COMPLETE PROOF** of the bounds in Theorem 6. The lower endpoints are
classical. The upper bounds improve [Kim and Oh (2002), Theorems 4.1
and 4.2](https://doi.org/10.4064/aa104-2-5).

| Variables | Kim and Oh | Theorem 6 | Proof of the new upper bound |
| --- | --- | --- | --- |
| 7 | $[11,24]$ | $[11,14]$ | Ten-square criterion, binary and ternary searches, lifting through all powers of three |
| 8 | $[13,37]$ | $[13,32]$ | Boolean degree and counting in every binary quotient by a line |

These intervals also apply to the degree maxima above when $re=7$
or $8$. The rank-eight proof is independent of the ternary search.

**OPEN**. The possible exact values left here are $11,12,13,14$ for
$g_{\mathbb Z}(7)$ and $13,\ldots,32$ for $g_{\mathbb Z}(8)$.
The fourteen-row residue example defeats one proposed shortening
test. It gives no lower bound of fourteen on integral length.

### The quadratic Waring function

For an integral matrix $A$ with $d$ columns and any number of rows, let
the length of $A^{\mathsf T}A$ be the least number of rows of an integral
matrix $B$ with $B^{\mathsf T}B=A^{\mathsf T}A$. Write $g_{\mathbb Z}(d)$
for the maximum length and $L_d=\lceil\log_2(2d)\rceil$.
Theorem 1 gives

$$
\frac{d^2}{12845056(\log_2 d)^2}<g_{\mathbb Z}(d)
\le 4096d^2 L_d,\qquad
\lim_{d\to\infty}\frac{\log g_{\mathbb Z}(d)}{\log d}=2.
$$

The upper bound holds for $d\ge1$ and can use the actual rank.
The displayed lower bound holds for $d\ge4^{1024}$. It rules out
the linear growth suggested in [MathOverflow 220770](https://mathoverflow.net/questions/220770).
Pair incidences distinguish the constructed Grams. The trace controls
the entrywise absolute sum of **every** signed integral factor, including
those with cancellations. The restriction to representable Grams matters.
The classical assertion for all positive definite integral forms already
fails for $E_6$.

**OPEN**. The bounds differ by a factor of order $(\log d)^3$.
Whether $g_{\mathbb Z}(d)=\Theta(d^2)$ remains open.

### Limits of the growth arguments

**COUNTEREXAMPLE** in Theorem 7. For unrestricted embedding, the
reciprocal threshold for squared projected dual pivots has order
$d\log d$ even with unlimited rows. A separate nonrepresentable
family has an entire dual basis with squared norms of order
$1/(d\log\log d)$. Neither family supplies long representable Grams.

**COMPLETE PROOF** in Theorem 7. Comparing the number of distinct
representable Grams of a given trace with the number of all competing
arrays at that trace can force at most order $d^2/\log^2 d$ rows.
This order is attained and persists after quotienting by row signs and
permutations. The proof counts disjoint pairs of short multisets with
the same Gram. The sparse sharing result in Section 12 treats a
relaxation with support slack and omits the mutual Gram equations.

Appendix A gives an independent lower bound by sublattice packing.
For all totally real orders of degree at most $E$, the bounds
$c_Ed^2/L_d^2\le g_R(d)\le4096(Ed)^2L_{Ed}$ hold uniformly.
The hard integral input may depend on $R$.

## Results carried forward from versions 1 and 2

Version 1 was *Quadratic Waring bounds, primitive lattice
embeddings, and higher even powers*. The table maps its four
main theorems to their locations in versions 2 and 3.

| Version 1 | Versions 2 and 3 | Scope |
| --- | --- | --- |
| Theorem 1 | Theorem 1 and Proposition 7.1 | Integer compression by rank and ordered Hermitian pairings in the additive span on rationally free modules. Theorem 1 adds the length lower bound and the exponent. |
| Order bound in Theorem 1 | Theorem 2 and Appendix A | Sharp degree maximum, cyclic realizations, specialization in fixed fields and uniform lower bounds. |
| Theorem 2 | Theorem 3 | Both original parameter choices and the strict Conway&ndash;Sloane bound remain. A shorter pivot improves the thresholds for a fixed row count. |
| Section 4 | Section 6 | The unimodular examples and kernel bound are retained. The new arguments distinguish a restriction on rounding from nonrepresentability. |
| Theorem 3 | Theorem 4 | Split Hermitian representations on projective modules and primitive embeddings into orthogonal copies of a fixed lattice, under the stated size and congruence hypotheses. |
| Theorem 4 | Theorem 5 | Unique binary decompositions from powers of $4+\sqrt{15}$. For fixed $d\ge2$ and even $m\ge4$ the largest length at height at most $H$ is $\Theta_{m,d}(\log(2H))$ for both height conventions. |

For a projected shortest basis of the dual, squared pivots at most
$1/T$ suffice for a primitive embedding in $\mathbb Z^H$.
Squared minimum at least $d^2T$ suffices. For an integral positive
semidefinite Gram $G$ of rank $d$, any integer $s\ge dT$ gives an
integral factor of $sG$ with primitive column image, even for singular $G$.

| Parameters | $M$ | $T$ | $H$ |
| --- | --- | --- | --- |
| Small threshold | $4096dL_d$ | $M$ | $64dL_d$ |
| Original linear dimension, $t\ge1$ | $4096td$ | $MB_0^2$ | $5(t+2)d$ |
| Shorter pivot, $t\ge2$ | $2^{20}(t+5)d$ | $MB_1^2$ | $(t+5)d$ |

Here $t$ is integral, $B_0=\lceil(4Md)^{1/(2t)}\rceil$ and
$B_1=\max(4,B_0)$ using the corresponding row's $M$.
The small threshold gives $\phi(s)>\sqrt{s/L_s}/64$.
At $20d$ rows the original choice $t=2$ gives quartic minimum
and cubic multiplier. The shorter pivot with $t=15$ gives sufficient
thresholds $Cd^{3+2/15}$ and $Cd^{2+2/15}$, respectively.

**COUNTEREXAMPLE** to unrestricted representation at small thresholds.
In arbitrarily large ranks there are integral lattices with squared
minimum $\gg d^2\log d$ admitting no integral square representation.
For a uniform sufficient minimum $Cd^{2+\alpha}$ in $\lfloor c_0d\rfloor$
rows with $c_0>1$, one needs $\alpha\ge1/(2(c_0-1))$. These examples
carry no prescribed common multiplier and give no upper bound on $\phi(s)$.

**NECESSARY SIEVE** for the particular rounding method. Proposition 6.3
assumes bounded accumulated cost and a shift budget based on the largest
available earlier pivot. Its restriction on the multiplier depends on
these hypotheses.

**CONDITIONAL COROLLARY** for bit complexity. Section 3.3 gives a
deterministic polynomial bound for the original parameter choices
given the projected basis and four-square witnesses, with $t$ fixed
in the linear case. Polynomial-time preprocessing remains open here.

## Exact certificates

Run from this directory with Python 3.10 or later and a C++17-capable
`g++` on the executable search path. The Python code uses only the
standard library. All inputs are embedded. The driver compiles
[ternary_certificate.cpp](ternary_certificate.cpp) in a temporary
directory, runs one process for each of eight binary classes, and
removes the executable on exit. No network access is needed.

~~~sh
python -B verify_certificates.py
~~~

All **84 groups** print only after every assertion has passed. This
includes the 59 groups from version 2. Arithmetic uses integers,
rationals, finite fields and cyclotomic rings. The rank-seven proof
uses exhaustive finite searches. For the unbounded lifting and
asymptotic arguments the checks are a **NECESSARY SIEVE**. The proofs
are in the manuscript. The published genus theorems are inputs.

| Paper | Selected checks |
| --- | --- |
| Section 2 | Truncated moments, 28,673 intersection sizes, 14,337 near copies, clique multiplicities and exhaustive signed factors on three trace spheres |
| Sections 3&ndash;4 | 4,635 original parameter cases, 4,000 rank comparisons, 7,210 shorter-pivot parameter cases, 54,081 parity trials, two complete rounding examples, singular pullbacks and rank descent |
| Section 5 | Unimodular block shears, the two-square identity, 2,226 skew matrices and 360 generator checks |
| Section 5 | Fixed-field examples and direct Gauss sums in degrees 3, 4 and 6. Independent Jacobi sums and period trace forms in degrees 4, 6, 8, 9 and 12 include 48 degree-nine valuations that distinguish an index from its inverse |
| Section 5 and Appendix A | 1,511 Fourier systems, the collapsed-phase obstruction, tensor minima, half-integral trace costs and visible bilinear coefficients |
| Section 6 | Kernel determinants, code incidences, 717 integral matrices in an operator ball, even diagonals and strict volume gaps |
| Sections 7&ndash;9 | Ordered quaternion products, a nonprincipal ideal, diagonal obstructions and two full lifts modulo six |
| Section 10 | Unit powers, quartic moment collisions, exhaustive decompositions for 127 quartic and 31 sextic subsets, integer support reduction |
| Section 11 | Lower witnesses, 135 singular classes, 377 binary records in 20 classes, two reductions to 11 then 8 classes |
| Section 11 | 121,530 ternary nodes and 38,438,090 dependent-row trials, all 80 perpendicular spans and 240 fifth-row choices, fourteen-row control |
| Section 11 | Small dependencies, codimensions, projected means and parity of fibers in rank eight |
| Section 12 | 1,024 signed unit tests, 4,095 cyclic groups, 2,401 Schur evaluations, dyadic charges and exact sampling variance |
| Section 12 | Trace allocations and spheres, 312 disjoint orbit collisions, sparse sharing and cancellation controls |

Each `TERNARY-` line gives the four fixed positions, support counts at
weights one through six, then the five traversal counts. These count
nodes, dependent-row trials, trials passing the support stage after
shortcuts, successful final-row shortcuts and leaves at nullity eight.
A mismatch or failed leaf stops the run.

The failure cases produce no case table.

| Command | Exit | Expected check |
| --- | --- | --- |
| `python -O verify_certificates.py` | 1 | Disabled assertions |
| `python -B verify_certificates.py --mutate` | 1 | Corrupted primitive pivot changes the Gram |
| `python -B verify_certificates.py --unknown-flag` | 2 | Unrecognized option |
| `python -B verify_certificates.py --mutate-gram` | 1 | Lost clique at fixed trace |
| `python -B verify_certificates.py --mutate-gauss` | 1 | Wrong conjugate exponent at conductor 65 |
| `python -B verify_certificates.py --mutate-inverse` | 1 | Degree-nine Jacobi valuation 5 versus a corrupted prediction of 2 |

## Lean formalization

[Scope and build instructions](lean/LEAN_SCOPE.md) &middot; [Specification](lean/MordellWaring/Spec.lean) &middot; [Main declarations](lean/MordellWaring/Main.lean) &middot; [Axiom checks](lean/MordellWaring/CheckAxioms.lean)

The 43 source files use Lean 4.34.1 and Mathlib `v4.34.1`. The original
[specification lock](lean/SPEC.lock) is unchanged. A separate
[lock](lean/EXPONENT_SPEC.lock) covers the version 2
[statements](lean/MordellWaring/ExponentSpec.lean). The certificate checks

- the signed integral count and pair-incidence recovery lemma in Section 2,
- both bounds in Theorem 1, the actual-rank upper bound, the positive
  definite examples with a binary factor containing an identity block,
  and the exact growth exponent $2$,
- the two original choices in Theorem 3, including $20d$ rows at
  quartic squared minimum and cubic multiplier,
- the strict lower bound $\phi(s)>\sqrt{s/L_s}/64$,
- the matrix, scalar and module compression results described in the Lean guide.

Theorems 2, 6 and 7 lie outside the Lean certificate, including the
bilinear equality, the degree and arity maxima, the small-rank bounds
and the method limits. This boundary also excludes the shorter pivots
and improved thresholds, Section 6, Appendix A, the bit bound,
Theorems 4 and 5, and the numerical examples.

The SHA-256 recorded in `lean/SPEC.lock` for `MordellWaring/Spec.lean` is

~~~text
037f4ca23b71d54d773c02d66b0fa5d8afb93a2e072d83bdf77b37d85ae9581f
~~~

The SHA-256 of the lock file itself is
`d6b36e143902477e0affad6e1e97a4ab63380a4c22863846074cbf44d2abe741`.

The original declarations are `mordell_waring_poly`,
`short_dual_primitive_embedding`, `large_minimum_and_scaling_embedding`
and `order_pythagoras_poly`. The six added in version 2 are `signed_count`,
`pair_recovery`, `power_obstruction`, `gram_lower_bound`,
`gZ_lower_bound` and `growth_exponent`. All ten checked types match
their locked statements. The 51 selected axiom reports list only
`propext`, `Classical.choice` and `Quot.sound`. Both kernel replays passed.

To reproduce the build on Windows, copy the Lean distribution
to an ASCII-only path with Git and Elan installed. In that copy run

~~~powershell
.\Build.ps1
~~~

The script obtains the Mathlib cache, builds the project, checks the
locked statements and axiom reports, and runs the ordinary and fresh
kernel replays. The [build guide](lean/LEAN_SCOPE.md) also gives the
separate digest check for `ExponentSpec.lean`.

## Paper and integrity

[SHA256SUMS.txt](SHA256SUMS.txt) covers every other tracked file,
including the Git attributes, ignore rules and all files in `lean/`.
Check the supplied bytes before rebuilding because PDF creation
metadata can change.

~~~sh
sha256sum -c SHA256SUMS.txt
~~~

The manuscript uses `amsart` and an inline bibliography. Rebuild it with

~~~sh
tectonic main.tex
~~~
