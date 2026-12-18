import MordellWaring.Orders
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing

/-! Passage from a free rationalization to a family spanning after clearing
denominators. Tensor on the right so the right R-action is on the first factor. -/
open Matrix Module TensorProduct
open scoped nonZeroDivisors
namespace MordellWaring
noncomputable section
variable {R X : Type*} [Ring R] [AddCommGroup X] [Module Rᵐᵒᵖ X]

private theorem clear_tensor (w : X ⊗[ℤ] ℚ) :
    ∃ (a : ℤ) (x : X), a ≠ 0 ∧ a • w = x ⊗ₜ[ℤ] (1:ℚ) := by
  let e := TensorProduct.comm ℤ X ℚ
  obtain ⟨⟨x,c⟩,hc⟩ := IsLocalizedModule.surj ℤ⁰ (TensorProduct.mk ℤ ℚ X 1) (e w)
  refine ⟨c,x,nonZeroDivisors.ne_zero c.property,e.injective ?_⟩
  rw [map_smul]
  change _ = (1:ℚ) ⊗ₜ[ℤ] x
  exact hc

private def intoQ (R X : Type*) [Ring R] [AddCommGroup X] [Module Rᵐᵒᵖ X] :
    X →ₗ[Rᵐᵒᵖ] (X ⊗[ℤ] ℚ) where
  toFun x := x ⊗ₜ[ℤ] (1:ℚ)
  map_add' _ _ := add_tmul _ _ _
  map_smul' _ _ := (TensorProduct.smul_tmul' _ _ _).symm

private theorem intoQ_inj [Module.IsTorsionFree ℤ X] :
    Function.Injective (intoQ R X) := by
  intro x y he
  have he' : TensorProduct.mk ℤ ℚ X 1 x = TensorProduct.mk ℤ ℚ X 1 y := by
    have hh := congrArg (TensorProduct.comm ℤ X ℚ) he
    simpa [intoQ] using hh
  obtain ⟨c,hc⟩ := (IsLocalizedModule.eq_iff_exists ℤ⁰ (TensorProduct.mk ℤ ℚ X 1)).mp he'
  exact smul_right_injective X (nonZeroDivisors.ne_zero c.property) hc

/-- The right module becomes free of rank d over the rationalized order.
We use the R-linear equivalence after tensoring both modules with ℚ. -/
theorem rational_span_of_equiv [Module.IsTorsionFree ℤ X] {d : ℕ}
    (e : (X ⊗[ℤ] ℚ) ≃ₗ[Rᵐᵒᵖ] ((Fin d → R) ⊗[ℤ] ℚ)) :
    ∃ v : Fin d → X, RationalSpan R v := by
  let f := e.toLinearMap.comp (intoQ R X)
  let j := intoQ R (Fin d → R)
  let u (i : Fin d) : Fin d → R := Pi.single i 1
  have hl (i : Fin d) : ∃ (c : ℤ) (v : X), c ≠ 0 ∧ c • j (u i) = f v := by
    obtain ⟨c,v,hc,hv⟩ := clear_tensor (e.symm (j (u i)))
    refine ⟨c,v,hc,?_⟩
    have h := congrArg e hv
    rw [map_zsmul, e.apply_symm_apply] at h
    exact h
  choose c v hc hv using hl
  refine ⟨v,?_⟩
  intro x
  let S := Submodule.span Rᵐᵒᵖ (Set.range v)
  let W := S.map f
  let C := ∏ i, c i
  have hC : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hc i
  have hm (i : Fin d) : C • j (u i) ∈ W := by
    obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ i)
    rw [show C = _ from hb, mul_comm (c i), mul_smul, hv]
    exact W.smul_of_tower_mem b (Submodule.mem_map.mpr
      ⟨v i,Submodule.subset_span (Set.mem_range_self _),rfl⟩)
  obtain ⟨a,y,ha,hy⟩ := clear_tensor (f x)
  change a • f x = j y at hy
  have hre : y = ∑ i, MulOpposite.op (y i) • u i := by
    funext k
    simp [u,Finset.sum_apply,Pi.single_apply,MulOpposite.smul_eq_mul_unop]
  have hw : f ((C*a) • x) ∈ W := by
    rw [map_zsmul,mul_smul,hy,hre,map_sum,Finset.smul_sum]
    refine W.sum_mem (fun i _ => ?_)
    rw [map_smul,smul_comm]
    exact W.smul_mem _ (hm i)
  obtain ⟨z,hz,hze⟩ := Submodule.mem_map.mp hw
  have hfi : Function.Injective f := e.injective.comp intoQ_inj
  exact ⟨C*a,mul_ne_zero hC ha,hfi hze ▸ hz⟩

theorem order_rational_pairings [StarRing R] [Module.Free ℤ R] [Module.Finite ℤ R]
    [Module.IsTorsionFree ℤ X] {d N : ℕ}
    (e : (X ⊗[ℤ] ℚ) ≃ₗ[Rᵐᵒᵖ] ((Fin d → R) ⊗[ℤ] ℚ))
    (f : Fin N → X →ₗ[Rᵐᵒᵖ] R) :
    ∃ h ≤ bound (finrank ℤ R * d), ∃ g : Fin h → X →ₗ[Rᵐᵒᵖ] R,
      ∀ x y : X, (∑ i, star (g i x) * g i y) = ∑ i, star (f i x) * f i y := by
  obtain ⟨_,hv⟩ := rational_span_of_equiv e
  exact order_module_pairings hv f

end
end MordellWaring
