# Quadratic Waring bounds, primitive lattice embeddings, and higher even powers

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25392547.svg)](https://doi.org/10.5281/zenodo.25392547)

- **Archival Zenodo DOI:** [10.5281/zenodo.25392547](https://doi.org/10.5281/zenodo.25392547)

[Shiwei Chen](https://orcid.org/0009-0001-2523-700X)

Nanjing Tech University, Nanjing 211816, China

[zabc@njtech.edu.cn](mailto:zabc@njtech.edu.cn)

Preprint dated December 18, 2026

[Paper](main.pdf) | [LaTeX source](main.tex) | [Lean proofs](lean/LEAN_SCOPE.md) | [Exact certificates](verify_certificates.py)

For every integral matrix $A$ with $d\ge1$ columns there is an integral
matrix $B$ with the same Gram and at most $4096d^2 L_d$ rows, where
$L_d=\lceil\log_2(2d)\rceil$. Equivalently,

$$g_{\mathbb Z}(d)\le4096d^2 L_d.$$

This bound concerns quadratic forms that already have a representation
by integral linear squares. The classical assertion of $d+3$ squares
for all positive definite integral forms fails in rank six.

## Results

**COMPLETE PROOF** in the manuscript for Theorems 1 through 4.

- **Theorem 1** bounds the row count by the actual column rank.
  Let $R$ be a ring with involution whose additive group is free of
  rank $e$, and let $X$ be a finitely generated right $R$-module, torsion-free over the
  integers and rationally free of rank $d$. Any given sum
  $\sum_i f_i(x)^*f_i(y)$ of Hermitian squares of $R$-linear forms
  on $X$ can be rewritten with at most $4096(ed)^2 L_{ed}$ forms
  in their additive span, simultaneously for all $x,y$.
  For a totally real order the Pythagoras number is at most
  $4096e^2 L_e$.
- **Theorem 2** embeds a rank-$d$ integral lattice primitively into
  $\mathbb Z^H$ when the projected shortest dual basis has squared
  pivots at most $1/T$. Squared minimum at least $d^2T$ suffices.
  Every integral positive semidefinite matrix $G$ of rank $d$,
  including a singular matrix, has $sG=B^{\mathsf T}B$ with at most
  $H$ rows for integers $s\ge dT$. The first failing rank satisfies
  $\phi(s)>\sqrt{s/L_s}/64$.
- **Theorem 3** gives split Hermitian representations for projective
  modules over totally real, CM and totally definite quaternion orders.
  It requires integral pairings, positivity at each infinite place,
  a diagonal congruence and one of two size conditions. It also gives
  primitive embeddings into $10d+H$ orthogonal copies of a fixed
  scale-one integral lattice under an explicit minimum or scaling
  condition. An even target requires an even source.
- **Theorem 4** constructs unique binary decompositions using powers
  of $4+\sqrt{15}$. For every fixed $d\ge2$ and even $m\ge4$, the
  greatest minimum number of integral linear $m$-th powers at height
  at most $H$ has order $\log(2H)$. The estimate holds for both
  the pure coefficients and the full coefficient height.

The parameters for Theorem 2 and the underlying construction in
Theorem 3 are as follows.

| Choice | $M$ | $T$ | $H$ |
| --- | --- | --- | --- |
| Small threshold | $4096dL_d$ | $M$ | $64dL_d$ |
| Linear dimension, integer $t\ge1$ | $4096td$ | $M B_0^2$ | $5(t+2)d$ |

Here $B_0=\lceil(4Md)^{1/(2t)}\rceil$. For example, $t=2$ gives
$20d$ rows at a quartic squared-minimum threshold.

**CONDITIONAL COROLLARY** for the rounding algorithm. Section 2.3 gives a
deterministic polynomial bit bound with the projected basis and
four-square witnesses supplied, for the first choice or fixed $t$.

**COUNTEREXAMPLE** to bounded length in higher degree. Theorem 4
allows arbitrarily many summands even with just two variables.
Section 4 separately gives limitations on the dual estimate and
on pivots with bounded relation lengths.

**OPEN** here are $g_{\mathbb Z}(d)=O(d^2)$, a lower bound of order
$\sqrt{s}$ for $\phi(s)$, and polynomial-time preprocessing from a
general Gram matrix. The comparisons in the paper make no claim of
historical priority.

## Exact arithmetic

Use Python 3.10 or later. The program takes no input files and uses
only the standard library. Run from this directory.

~~~sh
python -B verify_certificates.py
~~~

All 29 groups finish before the program prints its case table.
The checks use integers, rational numbers, finite fields and quadratic
orders. They test finite instances of the proofs.

| Sections | Checks |
| --- | --- |
| 2 | 4,635 parameter cases, 4,000 rank comparisons, radix boundaries, wide pivots, and two implementations of the inverse-trace calculation |
| 2.3 | A three-dimensional input with 44 output rows, 41 error axes and one strictly non-nearest choice in 37 decisions |
| 3 | Singular pullbacks of ranks two and three, equality in the trace bound, and a descent through ranks 7, 3, 1, 0 |
| 4 | 508 kernel determinants, 624 nonzero residues and 120 incidences in a small self-dual code construction |
| 5 and 6 | Ordered quaternion products, four signed lifts, a nonprincipal ideal over $\mathbb Z[\sqrt{-5}]$, and diagonal obstructions |
| 7 | Congruences for an odd binary target and roots in $E_8$, then two full lifts modulo six with 40 output axes each |
| 8 | 20 families of powers, quartic moment collisions, exhaustive decompositions for 127 quartic and 31 sextic subsets, and integer support reductions |

The three failure checks produce no case table.

| Command | Exit | Reason |
| --- | --- | --- |
| `python -B -O verify_certificates.py` | 1 | The guard rejects disabled assertions |
| `python -B verify_certificates.py --mutate` | 1 | Changing the first pivot entry from 1 to 2 increases the first Gram diagonal by 3 |
| `python -B verify_certificates.py --unknown` | 2 | The command-line parser rejects the option |

## Lean formalization

[Scope and build instructions](lean/LEAN_SCOPE.md) |
[Specification](lean/MordellWaring/Spec.lean) |
[Main theorems](lean/MordellWaring/Main.lean) |
[Axiom checks](lean/MordellWaring/CheckAxioms.lean)

Lean 4.34.1 and Mathlib `v4.34.1` are pinned. The specification has SHA-256

~~~text
037f4ca23b71d54d773c02d66b0fa5d8afb93a2e072d83bdf77b37d85ae9581f
~~~

The four main declarations in `MordellWaring` are `mordell_waring_poly`,
`short_dual_primitive_embedding`, `large_minimum_and_scaling_embedding`
and `order_pythagoras_poly`. Additional declarations cover module
pairings, the image of a singular factor and the least-value bounds.
The Lean files contain no `sorry`. The four axiom reports list
`[propext, Classical.choice, Quot.sound]`. The certificate includes the
matrix and scalar bounds of Theorems 1 and 2 and the separate module
and rank statements described in the Lean scope. The proofs are
noncomputable. The algorithmic and bit-complexity claims in Section 2.3,
numerical examples and Sections 4, 6, 7 and 8 lie outside it.

On Windows use an ASCII-only project path with Git and Elan installed.
From the `lean` directory run the following command in PowerShell.

~~~powershell
.\Build.ps1
~~~

The script uses `ELAN_HOME` or `$HOME/.elan` by default and accepts
`-ElanHome` for other installations. It gets the Mathlib cache,
builds the project, checks the locked statements and axiom reports,
and runs both the ordinary and fresh kernel replays. Local build
outputs and logs are excluded from the distribution.

## Paper and integrity

The paper uses `amsart` and an inline bibliography. Rebuild with

~~~sh
tectonic main.tex
~~~

[SHA256SUMS.txt](SHA256SUMS.txt) covers every other top-level
distribution file, including the Git attributes and ignore rules, and all
files under `lean/`. The [specification lock](lean/SPEC.lock) also
pins the statement file separately. Verify the supplied bytes before
rebuilding, as PDF creation metadata can change.

~~~sh
sha256sum -c SHA256SUMS.txt
~~~

See [CITATION.cff](CITATION.cff) for citation metadata and
[LICENSE](LICENSE) for the MIT license.
