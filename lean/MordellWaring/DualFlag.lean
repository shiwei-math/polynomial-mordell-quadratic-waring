import MordellWaring.Tail

/-! Construct the projected-shortest dual flag recursively. At each step
the standard first covector is shortest, then the primal restriction is integral. -/
open Matrix Finset
namespace MordellWaring
noncomputable section
variable {n : ℕ}

private theorem complete_tail {D : Mat (n+1) (n+1) ℝ} {W : Mat n n ℝ}
    (hd : D.PosDef) (he : normal W (tailM D) = 1)
    (hu : ∀ i j, j < i → W i j = 0) :
    ∃ V : Mat (n+1) (n+1) ℝ, normal V D = 1 ∧ tailM V = W ∧
      (∀ i j, j < i → V i j = 0) ∧ 0 < V 0 0 := by
  let y := D⁻¹ *ᵥ axis 0
  have hy : y 0 = D⁻¹ 0 0 := by simp [y,axis]
  let a := Real.sqrt (y 0)
  have h0 : 0 < y 0 := hy.symm ▸ hd.inv.diag_pos
  have ha : 0 < a := Real.sqrt_pos.mpr h0
  have ha2 : a^2 = y 0 := Real.sq_sqrt h0.le
  let V : Mat (n+1) (n+1) ℝ := of (lead (a⁻¹ • y) (fun i => lead 0 (W i)))
  have hV : V 0 = a⁻¹ • y := rfl
  have hVz (i : Fin n) : V i.succ 0 = 0 := by simp [V]
  have hT : tailM V = W := by ext; simp [V]
  have hU : ∀ i j, j < i → V i j = 0 := by
    intro i j h
    cases i using Fin.cases with
    | zero => exact False.elim (not_lt_of_ge (Fin.zero_le _) h)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact hVz _
      | succ j => simpa only [← tailM_apply V,hT] using hu i j (Fin.succ_lt_succ_iff.mp h)
  refine ⟨V,?_,hT,hU,?_⟩
  · have hsol : D *ᵥ V 0 = a⁻¹ • axis 0 := by
      rw [hV,mulVec_smul]; exact congrArg _ (solve_inv hd _)
    have hE : tailM (normal V D) = 1 := by rw [tail_normal hU, hT, he]
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · rw [normal_entry,hsol,hV,smul_dotProduct,dotProduct_smul,dot_axis,smul_eq_mul,
        smul_eq_mul, Matrix.one_apply_eq, ← ha2]
      field_simp
    · rename_i j
      rw [normal_entry, ← symm_dot hd.isHermitian.isSymm, hsol,smul_dotProduct,axis_dot,hVz]
      simp [(Fin.succ_ne_zero j).symm]
    · rename_i i
      rw [normal_entry, hsol,dotProduct_smul,dot_axis,hVz]
      simp
    · rename_i i j
      rw [← tailM_apply (normal V D), hE]
      simp [Matrix.one_apply]
  · rw [hV,Pi.smul_apply,smul_eq_mul]
    exact mul_pos (inv_pos.mpr ha) h0

private theorem prepend_flag {D : Mat (n+1) (n+1) ℤ} {W : Mat n n ℝ}
    (hd : (realMat D).PosDef) (he : normal W (realMat (tailM D)) = 1)
    (h : Reduced W) (hm : DualMin D (e₀ n)) :
    ∃ V : Mat (n+1) (n+1) ℝ, normal V (realMat D) = 1 ∧ Reduced V := by
  obtain ⟨V,hV,hT,hu,h0⟩ := complete_tail hd he h.upper
  refine ⟨V,hV,hu,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact h0
    | succ i => rw [← tailM_apply V,hT]; exact h.pos _
  · intro i x hx
    cases i using Fin.cases with
    | zero =>
      obtain ⟨j,_,hj⟩ := hx
      have hv := hm x (by intro he'; subst x; exact hj rfl)
      rw [rv_e₀, first_axis_norm hV hu, norm_dual hV] at hv
      simpa using hv
    | succ i =>
      rw [← tailM_apply V, hT, Fin.sum_Ici_succ]
      simp only [tail_mul hu, hT]
      apply h.shortest
      obtain ⟨j,hj,hx⟩ := hx
      cases j using Fin.cases with
      | zero => exact False.elim (not_lt_of_ge hj (Fin.succ_pos i))
      | succ j => exact ⟨j, Fin.succ_le_succ_iff.mp hj,hx⟩

theorem combine_change {m l : ℕ} (G : Mat n n ℤ) (U : Mat n m ℤ) (P : Mat m l ℤ) :
    (U * P)ᵀ * G * (U * P) = Pᵀ * (Uᵀ * G * U) * P := by
  simp only [transpose_mul,Matrix.mul_assoc]

/-- The triangular form needed for the small-dual criterion exists in every rank. -/
theorem dual_flag {G : Mat n n ℤ} (hG : (realMat G).PosDef) :
    ∃ (U : Mat n n ℤ) (V : Mat n n ℝ),
      IsUnit U.det ∧ normal V (realMat (Uᵀ * G * U)) = 1 ∧ Reduced V := by
  induction n with
  | zero =>
    exact ⟨1,1,by simp,Subsingleton.elim _ _,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨U,hU,hm⟩ := dual_first hG
    have hD := pd_change hG hU
    have htail : (realMat (tailM (Uᵀ * G * U))).PosDef :=
      hD.submatrix (Fin.succ_injective _)
    obtain ⟨P,W,hP,he,hW⟩ := ih htail
    have hp := augment_unit hP
    have hm' := hm.change hp
    rw [augment_e₀] at hm'
    rw [← tail_change] at he
    obtain ⟨V,hV,hr⟩ := prepend_flag (pd_change hD hp) he hW hm'
    exact ⟨U * augment P,V,unit_product hU hp,by rw [combine_change]; exact hV,hr⟩

end
end MordellWaring
