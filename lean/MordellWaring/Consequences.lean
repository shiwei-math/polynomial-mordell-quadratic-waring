import MordellWaring.Orders
import MordellWaring.Thresholds

/-! A unit minor gives a split monomorphism. We also spell out the three
numerical invariants, using infinity when the defining set has no member. -/
open Matrix
open scoped Classical
namespace MordellWaring
noncomputable section
variable {d h : ℕ}

theorem unit_minor_splits (B : Mat h d ℤ) (r : Fin d ↪ Fin h)
    (hu : IsUnit (B.submatrix r id).det) :
    ∃ L : (Fin h → ℤ) →ₗ[ℤ] (Fin d → ℤ), ∀ x, L (B *ᵥ x) = x := by
  let P : (Fin h → ℤ) →ₗ[ℤ] (Fin d → ℤ) :=
    { toFun := fun x i => x (r i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨(B.submatrix r id)⁻¹.mulVecLin.comp P, ?_⟩
  intro x
  change (B.submatrix r id)⁻¹ *ᵥ (B.submatrix r id) *ᵥ x = x
  rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

theorem unit_minor_torsion_free (B : Mat h d ℤ) (r : Fin d ↪ Fin h)
    (hu : IsUnit (B.submatrix r id).det) :
    Function.Injective B.mulVecLin ∧
      Module.IsTorsionFree ℤ ((Fin h → ℤ) ⧸ LinearMap.range B.mulVecLin) := by
  obtain ⟨L,hL⟩ := unit_minor_splits B r hu
  have he (x : Fin d → ℤ) : L (B.mulVecLin x) = x := hL _
  refine ⟨Function.LeftInverse.injective (g := L) he, ?_⟩
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro a y
  refine Submodule.Quotient.induction_on _ y ?_
  intro v hv
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hv
  obtain ⟨x,hx⟩ := hv
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨L v,smul_right_injective (Fin h → ℤ) ha ?_⟩
  change a • B.mulVecLin (L v) = a • v
  rw [← B.mulVecLin.map_smul, ← L.map_smul, ← hx, he, hx]

theorem PrimitiveGram.torsion_free {G : Mat d d ℤ} (hp : PrimitiveGram G h) :
    ∃ B : Mat h d ℤ, Bᵀ * B = G ∧ Function.Injective B.mulVecLin ∧
      Module.IsTorsionFree ℤ ((Fin h → ℤ) ⧸ LinearMap.range B.mulVecLin) := by
  obtain ⟨B,hB,r,hr⟩ := hp
  exact ⟨B,hB,unit_minor_torsion_free B r (Int.isUnit_iff.mpr hr)⟩

def firstOrTop (S : Set ℕ) : WithTop ℕ := if S.Nonempty then ↑(sInf S) else ⊤

theorem firstOrTop_le {S : Set ℕ} {n : ℕ} (hn : n ∈ S) : firstOrTop S ≤ n := by
  rw [firstOrTop, ite_eq_left (Set.nonempty_of_mem hn)]
  exact WithTop.coe_le_coe.mpr (Nat.sInf_le hn)

/-- Least rank with an integral PSD example that fails at scale s. -/
def failures (s : ℕ) : Set ℕ :=
  {r | ∃ (n : ℕ) (G : Mat n n ℤ), (realMat G).PosSemidef ∧ (realMat G).rank = r ∧
    ¬ ∃ (h : ℕ) (B : Mat h n ℤ), Bᵀ * B = (s : ℤ) • G}

def phi (s : ℕ) : WithTop ℕ := firstOrTop (failures s)

theorem phi_lower_bound (s : ℕ) (hs : 1 ≤ s) :
    (↑((1/64:ℝ) * Real.sqrt ((s:ℝ)/L s)) : WithTop ℝ) <
      WithTop.map (fun n : ℕ => (n:ℝ)) (phi s) := by
  rw [phi,firstOrTop]
  split
  next h =>
    obtain ⟨n,G,hG,hr,hf⟩ := Nat.sInf_mem h
    rw [← hr]
    exact WithTop.coe_lt_coe.mpr (failing_rank hs G hG hf)
  next => rw [WithTop.map_top]; exact WithTop.coe_lt_top _

def gZ (d : ℕ) : WithTop ℕ :=
  firstOrTop {m | ∀ (N : ℕ) (A : Mat N d ℤ), HasGram (Aᵀ * A) m}

theorem gZ_bound (d : ℕ) : gZ d ≤ ↑(bound d) :=
  firstOrTop_le (fun _ A => compress A)

def pythagoras (R : Type*) [Ring R] : WithTop ℕ :=
  firstOrTop {m | ∀ (N : ℕ) (x : Fin N → R), ∃ h ≤ m, ∃ y : Fin h → R,
    ∑ i, y i^2 = ∑ i, x i^2}

theorem pythagoras_bound (R : Type*) [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R] :
    pythagoras R ≤ ↑(bound (Module.finrank ℤ R)) :=
  firstOrTop_le (fun _ x => scalar_squares x)

end
end MordellWaring
