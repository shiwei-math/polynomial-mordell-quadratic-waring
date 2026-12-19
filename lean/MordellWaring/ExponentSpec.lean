import MordellWaring.Consequences
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Public statements for the signed count, pair recovery and Theorem 1. -/
open Matrix Filter
open scoped Classical Topology
namespace MordellWaring
noncomputable section

def shortGrams (d h l : ℕ) : Set (Mat d d ℤ) :=
  {G | G.trace = (l : ℤ) ∧ ∃ B : Mat h d ℤ, Bᵀ * B = G}

abbrev Block (d s : ℕ) := {S : Finset (Fin d) // S.card = s}
abbrev Draws (d s m : ℕ) := Fin m → Block d s

def Clique {d s m : ℕ} (X : Draws d s m) (S : Block d s) : Prop :=
  ∀ u ∈ S.val, ∀ v ∈ S.val, u ≠ v → ∃ i, u ∈ (X i).val ∧ v ∈ (X i).val

def Good {d s m : ℕ} (X : Draws d s m) : Prop :=
  Function.Injective X ∧ ∀ S, Clique X S → ∃ i, X i = S

def familySize (d s : ℕ) : ℕ := d ^ 2 / (128 * s ^ 2)

def binaryIdentity {d : ℕ} (G : Mat d d ℤ) : Prop :=
  ∃ (n : ℕ) (A : Mat n d ℤ), Aᵀ * A = G ∧
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧ ∃ e : Fin d ↪ Fin n, A.submatrix e id = 1

def lowerRate (d : ℕ) : ℝ := (d : ℝ) ^ 2 / (12845056 * (Real.logb 2 d) ^ 2)

def gZ_nat (d : ℕ) : ℕ := (gZ d).untopD 0

namespace ExponentSpec

def signed_count : Prop :=
  ∀ (d h l : ℕ), 1 ≤ d → 1 ≤ l →
    (shortGrams d h l).Finite ∧
    (shortGrams d h l).ncard ≤ 2 ^ l * Nat.choose (h*d + l) l ∧
    ((2 ^ l * Nat.choose (h*d + l) l : ℕ) : ℝ) ≤ (6 * (1 + (h:ℝ)*d/l)) ^ l

def pair_recovery : Prop :=
  ∀ (t : ℕ), 1024 ≤ t →
    let d := 4 ^ t
    let s := 7 * t
    let m := familySize d s
    Fintype.card (Draws d s m) < 2 * Fintype.card {X : Draws d s m // Good X}

def power_obstruction : Prop :=
  ∀ (t : ℕ), 1024 ≤ t →
    let d := 4 ^ t
    let s := 7 * t
    let m := familySize d s
    ∃ G : Mat d d ℤ, (realMat G).PosDef ∧ binaryIdentity G ∧
      G.trace = ((m*s + d : ℕ) : ℤ) ∧
      ∀ (h : ℕ) (B : Mat h d ℤ), Bᵀ * B = G → m / 256 < h

def gram_lower_bound : Prop :=
  ∀ (D : ℕ), 4 ^ 1024 ≤ D → ∃ G : Mat D D ℤ, (realMat G).PosDef ∧
    binaryIdentity G ∧ ∀ (h : ℕ) (B : Mat h D ℤ), Bᵀ * B = G → lowerRate D < (h : ℝ)

def gZ_lower_bound : Prop :=
  ∀ (D : ℕ), 4 ^ 1024 ≤ D →
    (↑(lowerRate D) : WithTop ℝ) < WithTop.map (fun n : ℕ => (n : ℝ)) (gZ D)

def growth_exponent : Prop :=
  Tendsto (fun d : ℕ => Real.log (gZ_nat d : ℝ) / Real.log (d : ℝ)) atTop (𝓝 2)

end ExponentSpec
end
end MordellWaring
