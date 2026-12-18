import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log

/-! Frozen statements. Theorems of these exact types are exported by MordellWaring.Main. -/
open Matrix
namespace MordellWaring
noncomputable section

def L (d : ℕ) := Nat.clog 2 (2 * d)
def bound (d : ℕ) := 4096 * d ^ 2 * L d

inductive Mode
  | small
  | linear (t : ℕ) (ht : 1 ≤ t)

def M (d : ℕ) : Mode → ℕ
  | .small => 4096 * d * L d
  | .linear t _ => 4096 * t * d

/-- The least integer at least the real (2t)-th root of 4md. -/
def B₀ (d m t : ℕ) := sInf {b : ℕ | 4 * m * d ≤ (b ^ 2) ^ t}

def T (d : ℕ) (a : Mode) : ℕ :=
  match a with
  | .small => M d .small
  | .linear t ht => M d (.linear t ht) * B₀ d (M d (.linear t ht)) t ^ 2

def H (d : ℕ) : Mode → ℕ
  | .small => 64 * d * L d
  | .linear t _ => 5 * (t + 2) * d

abbrev Mat (m n : ℕ) (R : Type*) := Matrix (Fin m) (Fin n) R
def realMat {m n : ℕ} (A : Mat m n ℤ) : Mat m n ℝ := A.map Int.cast

def PrimitiveGram {d : ℕ} (G : Mat d d ℤ) (h : ℕ) : Prop :=
  ∃ B : Mat h d ℤ, Bᵀ * B = G ∧ ∃ r : Fin d ↪ Fin h,
    (B.submatrix r id).det = 1 ∨ (B.submatrix r id).det = -1

/-- In a unimodular primal basis U, the dual basis has columns V in orthonormal
coordinates. Projecting away its first i columns deletes the first i coordinates.
The last inequality says the projected i-th column is shortest at every step. -/
def ShortDual {d : ℕ} (G : Mat d d ℤ) (threshold : ℕ) : Prop :=
  ∃ (U : Mat d d ℤ) (V : Mat d d ℝ), IsUnit U.det ∧
    V * realMat (Uᵀ * G * U) * Vᵀ = 1 ∧
    (∀ i j, j < i → V i j = 0) ∧
    (∀ i, 0 < V i i ∧ threshold * (V i i) ^ 2 ≤ (1 : ℝ)) ∧
    ∀ (i : Fin d) (x : Fin d → ℤ), (∃ j, i ≤ j ∧ x j ≠ 0) →
      (V i i) ^ 2 ≤ ∑ k ∈ Finset.Ici i, (V.mulVec (fun j => (x j : ℝ)) k) ^ 2

namespace Spec

def mordell_waring_poly : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (N : ℕ) (A : Mat N d ℤ),
    ∃ h ≤ bound d, ∃ B : Mat h d ℤ, Bᵀ * B = Aᵀ * A

def short_dual_primitive_embedding : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (a : Mode) (G : Mat d d ℤ),
    (realMat G).PosDef → ShortDual G (T d a) → PrimitiveGram G (H d a)

/-- The last clause bounds every failing rank, hence in particular the first, φ(s). -/
def large_minimum_and_scaling_embedding : Prop :=
  (∀ (d : ℕ), 1 ≤ d → ∀ (a : Mode) (G : Mat d d ℤ),
    (realMat G).PosDef →
    (∀ x : Fin d → ℤ, x ≠ 0 → (↑(d ^ 2 * T d a) : ℤ) ≤ x ⬝ᵥ G.mulVec x) →
    PrimitiveGram G (H d a)) ∧
  (∀ (d : ℕ), 1 ≤ d → ∀ (a : Mode) (n : ℕ) (G : Mat n n ℤ),
    (realMat G).PosSemidef → (realMat G).rank = d →
    ∀ s : ℤ, ↑(d * T d a) ≤ s →
      ∃ h ≤ H d a, ∃ B : Mat h n ℤ, Bᵀ * B = s • G) ∧
  (∀ (s : ℕ), 1 ≤ s → ∀ (n : ℕ) (G : Mat n n ℤ), (realMat G).PosSemidef →
    (¬ ∃ (h : ℕ) (B : Mat h n ℤ), Bᵀ * B = (s : ℤ) • G) →
    (1 / 64 : ℝ) * Real.sqrt ((s : ℝ) / L s) < ((realMat G).rank : ℝ))

/-- Equality of the coefficient matrices gives equality of the pairings on R^d.
The scalar conclusion uses ordinary squares, even for nontrivial involutions. -/
def order_pythagoras_poly : Prop :=
  ∀ (R : Type*) [Ring R] [StarRing R] [Module.Free ℤ R] [Module.Finite ℤ R]
    (e : ℕ), 1 ≤ e → Module.finrank ℤ R = e →
    (∀ (d : ℕ), 1 ≤ d → ∀ (N : ℕ) (A : Mat N d R),
      ∃ h ≤ bound (e * d), ∃ B : Mat h d R, Bᴴ * B = Aᴴ * A) ∧
    (∀ (N : ℕ) (x : Fin N → R), ∃ h ≤ bound e, ∃ y : Fin h → R,
      ∑ i, y i ^ 2 = ∑ i, x i ^ 2)

end Spec
end
end MordellWaring
