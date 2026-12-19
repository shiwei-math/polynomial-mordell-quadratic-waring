import MordellWaring.Projection
import MordellWaring.OrderForms
import MordellWaring.ParameterFormulas
import MordellWaring.GrowthExponent

/-! Headline results. Each declaration below also typechecks against its
corresponding independently frozen proposition in MordellWaring.Spec. -/
open Matrix
namespace MordellWaring

theorem mordell_waring_poly :
  ∀ (d : ℕ), 1 ≤ d → ∀ (N : ℕ) (A : Mat N d ℤ),
    ∃ h ≤ bound d, ∃ B : Mat h d ℤ, Bᵀ * B = Aᵀ * A :=
  waring_checked

theorem short_dual_primitive_embedding :
  ∀ (d : ℕ), 1 ≤ d → ∀ (a : Mode) (G : Mat d d ℤ),
    (realMat G).PosDef → ShortDual G (T d a) → PrimitiveGram G (H d a) :=
  short_dual_checked

theorem large_minimum_and_scaling_embedding :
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
    (1 / 64 : ℝ) * Real.sqrt ((s : ℝ) / L s) < ((realMat G).rank : ℝ)) :=
  large_and_scaling_checked

theorem order_pythagoras_poly :
  ∀ (R : Type*) [Ring R] [StarRing R] [Module.Free ℤ R] [Module.Finite ℤ R]
    (e : ℕ), 1 ≤ e → Module.finrank ℤ R = e →
    (∀ (d : ℕ), 1 ≤ d → ∀ (N : ℕ) (A : Mat N d R),
      ∃ h ≤ bound (e * d), ∃ B : Mat h d R, Bᴴ * B = Aᴴ * A) ∧
    (∀ (N : ℕ) (x : Fin N → R), ∃ h ≤ bound e, ∃ y : Fin h → R,
      ∑ i, y i ^ 2 = ∑ i, x i ^ 2) :=
  orders_checked

end MordellWaring
