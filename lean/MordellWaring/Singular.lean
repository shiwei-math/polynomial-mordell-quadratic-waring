import MordellWaring.DualFlag

/-! An integral model on as many independent columns as the real rank.
The forward and backward matrices retain an existing representation. -/
open Matrix
namespace MordellWaring
noncomputable section
variable {n m l : ℕ}

theorem pd_of_det {G : Mat n n ℤ} (hg : (realMat G).PosSemidef) (h : G.det ≠ 0) :
    (realMat G).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hg.isHermitian ?_
  intro x hx
  refine lt_of_le_of_ne (hg.dotProduct_mulVec_nonneg x) ?_
  intro hz
  have ht : (realMat G).det ≠ 0 := by simpa
  exact hx (eq_zero_of_mulVec_eq_zero ht (hg.dotProduct_mulVec_zero_iff.mp hz.symm))

theorem psd_change {G : Mat n n ℤ} (hg : (realMat G).PosSemidef) (U : Mat n m ℤ) :
    (realMat (Uᵀ * G * U)).PosSemidef := by
  rw [realMat_mul,realMat_mul,realMat_transpose,← conjTranspose_eq_transpose_of_trivial]
  exact hg.conjTranspose_mul_mul_same _

theorem psd_gram (X : Mat m n ℤ) : (realMat (Xᵀ * X)).PosSemidef := by
  rw [realMat_mul,realMat_transpose,← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self _

theorem pull_gram (A : Mat m n ℤ) (U : Mat n l ℤ) :
    (A * U)ᵀ * (A * U) = Uᵀ * (Aᵀ * A) * U := by
  rw [transpose_mul]; simp only [Matrix.mul_assoc]

theorem rank_change_le (G : Mat n n ℤ) (U : Mat n m ℤ) :
    (realMat (Uᵀ * G * U)).rank ≤ (realMat G).rank := by
  rw [realMat_mul,realMat_mul]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

def project (n : ℕ) : Mat n (n+1) ℤ :=
  of fun i j => if j = i.succ then 1 else 0

theorem project_restore (A : Mat m (n+1) ℤ) (ha : A *ᵥ e₀ n = 0) :
    A * (project n)ᵀ * project n = A := by
  rw [e₀,mulVec_single_one] at ha
  have he (i : Fin m) : A i 0 = 0 := congrFun ha i
  have hh (i : Fin m) (j : Fin n) : (A * (project n)ᵀ) i j = A i j.succ := by
    simp [Matrix.mul_apply, project]
  ext i j
  rw [Matrix.mul_apply]
  cases j using Fin.cases with
  | zero => simp [project,he,fun j : Fin n => (Fin.succ_ne_zero j).symm]
  | succ j =>
    simp only [hh]
    simp [project]

/-- Remove one integral null direction and keep both change-of-coordinate maps. -/
theorem singular_step {G : Mat (n+1) (n+1) ℤ} (hg : (realMat G).PosSemidef)
    (h : ¬ (realMat G).PosDef) :
    ∃ (F : Mat (n+1) n ℤ) (P : Mat n (n+1) ℤ), Pᵀ * (Fᵀ * G * F) * P = G := by
  have hz : G.det = 0 := by_contra fun hn => h (pd_of_det hg hn)
  obtain ⟨x,hx,hk⟩ := exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨U,c,hU,hc,he⟩ := vector_reduction _ hx
  have hu : (G * U⁻¹) *ᵥ e₀ n = 0 := by
    have hh : c • ((G * U⁻¹) *ᵥ e₀ n) = 0 := by
      rw [← mulVec_smul, ← he, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ hU, hk]
    funext i
    exact (mul_eq_zero.mp (show c * _ = 0 from congrFun hh i)).resolve_left hc
  let F := U⁻¹ * (project n)ᵀ
  let P := project n * U
  have hf : G * (F * P) = G := by
    unfold F P
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, project_restore _ hu,
      nonsing_inv_mul_cancel_right _ _ hU]
  have hs := int_symm hg.isHermitian.isSymm
  have hf' := congrArg Matrix.transpose hf
  rw [transpose_mul,hs.eq] at hf'
  refine ⟨F,P,?_⟩
  rw [← combine_change, hf', hf]

/-- The source can be singular and can have any number of redundant columns. -/
theorem rank_model {G : Mat n n ℤ} (hg : (realMat G).PosSemidef) :
    ∃ (r : ℕ) (U : Mat n r ℤ) (P : Mat r n ℤ), r = (realMat G).rank ∧
      (realMat (Uᵀ * G * U)).PosDef ∧ Pᵀ * (Uᵀ * G * U) * P = G := by
  induction n with
  | zero =>
    refine ⟨0,1,1,?_,?_,Subsingleton.elim _ _⟩
    · exact Nat.eq_zero_of_le_zero (realMat G).rank_le_width |>.symm
    · rw [show realMat ((1 : Mat 0 0 ℤ)ᵀ * G * 1) = 1 from Subsingleton.elim _ _]
      exact PosDef.one
  | succ n ih =>
    by_cases hp : (realMat G).PosDef
    · have hr := rank_of_isUnit _ hp.isUnit
      refine ⟨n+1,1,1,by simpa using hr.symm, by simpa, by simp⟩
    obtain ⟨F,P,hFP⟩ := singular_step hg hp
    obtain ⟨r,U,Q,hr,hD,he⟩ := ih (psd_change hg F)
    refine ⟨r,F * U,Q * P,?_,by rw [combine_change]; exact hD,?_⟩
    · rw [hr]
      apply le_antisymm (rank_change_le _ _)
      have ht := rank_change_le (Fᵀ * G * F) P
      rwa [hFP] at ht
    · rw [combine_change G F U, combine_change _ Q P, he, hFP]

end
end MordellWaring
