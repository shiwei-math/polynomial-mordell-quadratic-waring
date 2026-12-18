import MordellWaring.Embedding
import Mathlib.LinearAlgebra.Matrix.Swap

/-! Integral elimination and the shortest dual vector of an integral Gram.
Integer adjugate values give a discrete minimization problem. -/
open Matrix
namespace MordellWaring
noncomputable section
variable {n : ℕ}

def e₀ (n : ℕ) : Fin (n+1) → ℤ := Pi.single 0 1

@[simp] theorem rv_e₀ (n : ℕ) : rv (e₀ n) = axis 0 := by
  funext i; simp [e₀,Pi.single_apply]

theorem e₀_ne (n : ℕ) : e₀ n ≠ 0 := by
  intro h; have := congrFun h 0; simp [e₀] at this

theorem unit_product {A B : Mat n n ℤ} (ha : IsUnit A.det) (hb : IsUnit B.det) :
    IsUnit (A * B).det := by rw [det_mul]; exact ha.mul hb

/-- A simultaneous integral shear eliminating all Euclidean quotients. -/
private theorem shear (y : Fin (n+1) → ℤ) :
    ∃ Q : Mat (n+1) (n+1) ℤ, IsUnit Q.det ∧
      (Q *ᵥ y) 0 = y 0 ∧ ∀ i ≠ 0, (Q *ᵥ y) i = y i % y 0 := by
  let v : Fin (n+1) → ℤ := fun i => if i = 0 then 0 else y i / y 0
  let N := vecMulVec v (e₀ n)
  have hd (x : Fin (n+1) → ℤ) : e₀ n ⬝ᵥ x = x 0 := by simp [e₀]
  have hn : N * N = 0 := by
    rw [show N = _ from (rfl : N = vecMulVec v (e₀ n)), vecMulVec_mul_vecMulVec, hd]
    ext; simp [v]
  have hi : (1 - N) * (1 + N) = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hn,add_zero,
      add_sub_cancel_right]
  refine ⟨1-N, isUnit_det_of_right_inverse hi, ?_, ?_⟩
  · rw [sub_mulVec, one_mulVec, show N = vecMulVec v (e₀ n) from rfl, vecMulVec_mulVec, hd]
    change y 0 - v 0 * y 0 = _
    simp [v]
  · intro i h
    rw [sub_mulVec, one_mulVec, show N = vecMulVec v (e₀ n) from rfl, vecMulVec_mulVec, hd]
    change y i - v i * y 0 = _
    simp [v,h,Int.emod_def,mul_comm]

/-- Every nonzero integral vector can be transformed to an integer multiple of e₀.
Choosing the least absolute nonzero coordinate in its orbit makes one shear exact. -/
theorem vector_reduction (x : Fin (n+1) → ℤ) (hx : x ≠ 0) :
    ∃ (P : Mat (n+1) (n+1) ℤ) (c : ℤ), IsUnit P.det ∧ c ≠ 0 ∧ P *ᵥ x = c • e₀ n := by
  let S (z : ℤ) := ∃ U : Mat (n+1) (n+1) ℤ, IsUnit U.det ∧
    (U *ᵥ x) 0 ≠ 0 ∧ |(U *ᵥ x) 0| = z
  have hswap (i : Fin (n+1)) : IsUnit (Matrix.swap ℤ 0 i).det :=
    isUnit_det_of_right_inverse (swap_mul_self _ _)
  have hs : ∃ z, S z := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact ⟨_, Matrix.swap ℤ 0 i, hswap i, by simpa using hi, rfl⟩
  obtain ⟨z,⟨U,hU,hu,hz⟩,hmin⟩ := Int.exists_least_of_bdd (P := S)
    ⟨0,by rintro _ ⟨_,_,_,rfl⟩; exact abs_nonneg _⟩ hs
  let y := U *ᵥ x
  obtain ⟨Q,hQ,hq,hr⟩ := shear y
  refine ⟨Q * U, y 0, unit_product hQ hU, hu, ?_⟩
  rw [← mulVec_mulVec]
  change Q *ᵥ y = _
  funext i
  by_cases hi : i = 0
  · subst i; simp [e₀,hq]
  · have hh : (Q *ᵥ y) i = 0 := by
      by_contra hb
      have hm := hmin _ ⟨Matrix.swap ℤ 0 i * (Q * U),unit_product (hswap i) (unit_product hQ hU),
        by rw [← mulVec_mulVec, swap_mulVec_apply, ← mulVec_mulVec]; exact hb,rfl⟩
      rw [← mulVec_mulVec, swap_mulVec_apply, ← mulVec_mulVec, ← hz] at hm
      change |y 0| ≤ |(Q *ᵥ y) i| at hm
      rw [hr i hi, abs_of_nonneg (Int.emod_nonneg _ hu)] at hm
      exact (Int.emod_lt_abs _ hu).not_ge hm
    simp [hh,e₀,hi]

def DualMin (G : Mat n n ℤ) (x : Fin n → ℤ) :=
  ∀ y : Fin n → ℤ, y ≠ 0 → qf (realMat G)⁻¹ (rv x) ≤ qf (realMat G)⁻¹ (rv y)

theorem dual_min_exists {G : Mat (n+1) (n+1) ℤ} (hG : (realMat G).PosDef) :
    ∃ x, x ≠ 0 ∧ DualMin G x := by
  let f (x : Fin (n+1) → ℤ) := x ⬝ᵥ G.adjugate *ᵥ x
  have he (x : Fin (n+1) → ℤ) :
      qf (realMat G)⁻¹ (rv x) = (realMat G).det⁻¹ * (f x : ℝ) := by
    have ha : (realMat G).adjugate = realMat G.adjugate :=
      ((Int.castRingHom ℝ).map_adjugate G).symm
    rw [Matrix.inv_def, Ring.inverse_eq_inv, qf_smul, ha, rv_qf]
  have hd : 0 < (realMat G).det⁻¹ := inv_pos.mpr hG.det_pos
  let S (z : ℤ) := ∃ x, x ≠ 0 ∧ f x = z
  have hb : ∃ b, ∀ z, S z → b ≤ z := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,_,rfl⟩
    have hp := qf_nn hG.inv.posSemidef (rv x)
    rw [he] at hp
    exact_mod_cast nonneg_of_mul_nonneg_right hp hd
  obtain ⟨_,⟨x,hx,rfl⟩,hm⟩ := Int.exists_least_of_bdd hb ⟨_,e₀ n,e₀_ne n,rfl⟩
  refine ⟨x,hx,?_⟩
  intro y hy
  rw [he,he]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm _ ⟨y,hy,rfl⟩) hd.le

theorem pd_change {G U : Mat n n ℤ} (hG : (realMat G).PosDef) (hu : IsUnit U.det) :
    (realMat (Uᵀ * G * U)).PosDef := by
  rw [realMat_mul, realMat_mul, realMat_transpose, ← conjTranspose_eq_transpose_of_trivial]
  exact hG.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (realMat_unit hu))

theorem transform_dual {G U : Mat n n ℤ} (hu : IsUnit U.det) (x : Fin n → ℤ) :
    qf (realMat (Uᵀ * G * U))⁻¹ (rv (Uᵀ *ᵥ x)) = qf (realMat G)⁻¹ (rv x) := by
  have hr : IsUnit (realMat U).det := (isUnit_iff_isUnit_det _).mp (realMat_unit hu)
  rw [rv_mulVec, realMat_mul, realMat_mul, realMat_transpose, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    ← Matrix.mul_assoc, ← transpose_nonsing_inv]
  conv_lhs => lhs; lhs; lhs; rw [← transpose_transpose (realMat U)⁻¹]
  rw [qf_congr, mulVec_mulVec, ← transpose_mul, mul_nonsing_inv _ hr, transpose_one, one_mulVec]

theorem DualMin.change {G U : Mat n n ℤ} {x : Fin n → ℤ} (h : DualMin G x)
    (hu : IsUnit U.det) : DualMin (Uᵀ * G * U) (Uᵀ *ᵥ x) := by
  intro y hy
  have htu : IsUnit Uᵀ := by rw [isUnit_iff_isUnit_det, det_transpose]; exact hu
  obtain ⟨w,rfl⟩ := mulVec_surjective_iff_isUnit.mpr htu y
  rw [transform_dual hu,transform_dual hu]
  exact h w (by intro hw; subst w; exact hy (mulVec_zero _))

theorem dual_first {G : Mat (n+1) (n+1) ℤ} (hG : (realMat G).PosDef) :
    ∃ U : Mat (n+1) (n+1) ℤ, IsUnit U.det ∧ DualMin (Uᵀ * G * U) (e₀ n) := by
  obtain ⟨x,hx,h⟩ := dual_min_exists hG
  obtain ⟨P,c,hP,hc,hx'⟩ := vector_reduction x hx
  have hu : IsUnit Pᵀ.det := by rwa [det_transpose]
  have hm := h.change hu
  rw [transpose_transpose, hx'] at hm
  refine ⟨Pᵀ,hu,?_⟩
  rw [transpose_transpose]
  intro y hy
  refine le_trans ?_ (hm y hy)
  have hd := pd_change hG hu
  rw [transpose_transpose] at hd
  have hn := qf_nn hd.inv.posSemidef (rv (e₀ n))
  have hle : (1:ℝ) ≤ (c:ℝ)^2 := by
    have h1 : (1:ℝ) ≤ |(c:ℝ)| := by exact_mod_cast Int.one_le_abs hc
    nlinarith [sq_abs (c:ℝ)]
  have hv : rv (c • e₀ n) = (c:ℝ) • rv (e₀ n) := by funext; simp only [rv_apply,Pi.smul_apply,smul_eq_mul,Int.cast_mul]
  apply le_trans (le_mul_of_one_le_left hn hle)
  rw [hv, qf, qf, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact le_of_eq (by ring)

end
end MordellWaring
