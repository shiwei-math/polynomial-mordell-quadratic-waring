import MordellWaring.Peeling
import Mathlib.LinearAlgebra.FreeModule.PID

/-! Transfer the integer bound to orders. Only the scalar coefficients from
ℤ move through a product. The two factors may be arbitrary additive images. -/
open Matrix Finset Module
namespace MordellWaring
noncomputable section

variable {F R : Type*} [AddCommGroup F] [Ring R] {n N : ℕ}

private theorem pairing_expansion (b : Fin n → F) (p q : F →+ R) (A : Mat N n ℤ) :
    (∑ i, p (∑ j, A i j • b j) * q (∑ j, A i j • b j)) =
      ∑ j, ∑ k, (Aᵀ * A) j k • (p (b j) * q (b k)) := by
  simp only [map_sum, map_zsmul, sum_mul_sum, smul_mul_assoc, mul_smul_comm,
    ← mul_zsmul, Matrix.mul_apply,transpose_apply,sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp only [Int.mul_comm]

/-- Compress a family once, preserving all ordered additive pairings
simultaneously. In particular one may evaluate the two factors at different points. -/
theorem compress_pairings [Module.Free ℤ F] [Module.Finite ℤ F]
    (R : Type*) [Ring R] (f : Fin N → F) :
    ∃ h ≤ bound (finrank ℤ F), ∃ g : Fin h → F,
      ∀ p q : F →+ R, (∑ i, p (g i) * q (g i)) = ∑ i, p (f i) * q (f i) := by
  let b := finBasis ℤ F
  let A : Mat N (finrank ℤ F) ℤ := of fun i j => b.repr (f i) j
  obtain ⟨h,hh,B,hB⟩ := compress A
  refine ⟨h,hh,(fun i => ∑ j, B i j • b j),?_⟩
  intro p q
  rw [pairing_expansion b p q B,hB,← pairing_expansion]
  have he (i) : (∑ j, A i j • b j) = f i := b.sum_repr (f i)
  simp only [he]

theorem scalar_squares [Module.Free ℤ R] [Module.Finite ℤ R] (x : Fin N → R) :
    ∃ h ≤ bound (finrank ℤ R), ∃ y : Fin h → R, ∑ i, y i^2 = ∑ i, x i^2 := by
  obtain ⟨h,hh,y,he⟩ := compress_pairings R x
  exact ⟨h,hh,y,by simpa [sq] using he (AddMonoidHom.id R) (AddMonoidHom.id R)⟩

theorem rank_power [Module.Free ℤ R] [Module.Finite ℤ R] (d : ℕ) :
    finrank ℤ (Fin d → R) = finrank ℤ R * d := by
  rw [finrank_pi_fintype]
  simp [mul_comm]

theorem hermitian_rows [StarRing R] [Module.Free ℤ R] [Module.Finite ℤ R] (A : Mat N n R) :
    ∃ h ≤ bound (finrank ℤ R * n), ∃ B : Mat h n R, Bᴴ * B = Aᴴ * A := by
  obtain ⟨h,hh,g,he⟩ := compress_pairings R (fun i => A i)
  rw [rank_power] at hh
  refine ⟨h,hh,of g,?_⟩
  ext i j
  let ev (k : Fin n) : (Fin n → R) →+ R :=
    { toFun := fun x => x k, map_zero' := rfl, map_add' := by intros; rfl }
  exact he (starAddEquiv.toAddMonoidHom.comp (ev i)) (ev j)

theorem orders_checked : Spec.order_pythagoras_poly := by
  intro R _ _ _ _ e _ he
  subst e
  exact ⟨fun _ _ _ A => hermitian_rows A, fun _ x => scalar_squares x⟩

section RightModules
variable {X : Type*} [AddCommGroup X] [Module Rᵐᵒᵖ X]

/-- A spanning family after clearing denominators. This also covers modules
which do not have an integral basis over R. -/
def RationalSpan (R : Type*) [Ring R] {X : Type*} [AddCommGroup X] [Module Rᵐᵒᵖ X]
    {d : ℕ} (v : Fin d → X) : Prop :=
  ∀ x : X, ∃ c : ℤ, c ≠ 0 ∧ c • x ∈ Submodule.span Rᵐᵒᵖ (Set.range v)

/-- Version for an arbitrary right module with d rational generators.
The compressed forms are actual R-linear maps on the original module. -/
theorem order_module_pairings [StarRing R] [Module.Free ℤ R] [Module.Finite ℤ R]
    {d : ℕ} {v : Fin d → X} (hv : RationalSpan R v) (f : Fin N → X →ₗ[Rᵐᵒᵖ] R) :
    ∃ h ≤ bound (finrank ℤ R * d), ∃ g : Fin h → X →ₗ[Rᵐᵒᵖ] R,
      ∀ x y : X, (∑ i, star (g i x) * g i y) = ∑ i, star (f i x) * f i y := by
  let ev (x : X) : (X →ₗ[Rᵐᵒᵖ] R) →+ R :=
    { toFun := fun u => u x, map_zero' := rfl, map_add' := by intros; rfl }
  let evs : (X →ₗ[Rᵐᵒᵖ] R) →ₗ[ℤ] (Fin d → R) :=
    (show (X →ₗ[Rᵐᵒᵖ] R) →+ (Fin d → R) from
      { toFun := fun u i => u (v i), map_zero' := rfl, map_add' := by intros; rfl }).toIntLinearMap
  have hinj : Function.Injective evs := by
    intro u w huw
    have he : Set.EqOn u w (Set.range v) := by
      rintro _ ⟨i,rfl⟩
      exact congrFun huw i
    ext x
    obtain ⟨c,hc,hcx⟩ := hv x
    have h := LinearMap.eqOn_span he hcx
    rw [map_zsmul,map_zsmul] at h
    exact smul_right_injective R hc h
  have hfin : Module.Finite ℤ (X →ₗ[Rᵐᵒᵖ] R) := Module.Finite.of_injective evs hinj
  have hfree : Module.Free ℤ (X →ₗ[Rᵐᵒᵖ] R) :=
    Module.Free.of_equiv (LinearEquiv.ofInjective evs hinj).symm
  have hr := LinearMap.finrank_le_finrank_of_injective hinj
  rw [rank_power] at hr
  obtain ⟨h,hh,g,hg⟩ := compress_pairings R f
  exact ⟨h,hh.trans (bound_mono hr),g,fun x y =>
    hg ((starAddEquiv : R ≃+ R).toAddMonoidHom.comp (ev x)) (ev y)⟩

end RightModules
end
end MordellWaring
