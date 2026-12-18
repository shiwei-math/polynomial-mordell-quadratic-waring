import MordellWaring.Unimodular

/-! Restricting the primal basis to the kernel of the first covector corresponds
to orthogonal projection in the dual. The matrices in this file keep both
operations in the same coordinates. -/
open Matrix Finset
namespace MordellWaring
noncomputable section
variable {m n l : ℕ} {R : Type*}

def lead (r : R) (x : Fin n → R) : Fin (n+1) → R :=
  Fin.cons (α := fun _ => R) r x

@[simp] theorem lead_zero (r : R) (x : Fin n → R) : lead r x 0 = r := rfl
@[simp] theorem lead_succ (r : R) (x : Fin n → R) (i : Fin n) :
    lead r x i.succ = x i := by simp [lead]

def tailM (X : Mat (m+1) (n+1) R) : Mat m n R := X.submatrix Fin.succ Fin.succ

@[simp] theorem tailM_apply (X : Mat (m+1) (n+1) R) (i : Fin m) (j : Fin n) :
    tailM X i j = X i.succ j.succ := rfl

def augment (X : Mat m n ℤ) : Mat (m+1) (n+1) ℤ :=
  of (lead (e₀ n) (fun i => lead 0 (X i)))

@[simp] theorem augment_zero (X : Mat m n ℤ) (j : Fin (n+1)) :
    augment X 0 j = if j = 0 then 1 else 0 := by simp [augment, e₀, Pi.single_apply]

@[simp] theorem augment_succ_zero (X : Mat m n ℤ) (i : Fin m) :
    augment X i.succ 0 = 0 := by simp [augment]

@[simp] theorem augment_succ (X : Mat m n ℤ) (i : Fin m) (j : Fin n) :
    augment X i.succ j.succ = X i j := by simp [augment]

theorem augment_mul (A : Mat m n ℤ) (B : Mat n l ℤ) :
    augment A * augment B = augment (A * B) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem augment_one : augment (1 : Mat n n ℤ) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.one_apply]
  exact (Fin.succ_ne_zero _).symm

theorem augment_unit {A : Mat n n ℤ} (ha : IsUnit A.det) : IsUnit (augment A).det := by
  apply isUnit_det_of_right_inverse (B := augment A⁻¹)
  rw [augment_mul, mul_nonsing_inv _ ha, augment_one]

theorem augment_e₀ (A : Mat n n ℤ) : (augment A)ᵀ *ᵥ e₀ n = e₀ n := by
  rw [e₀, mulVec_single_one]
  funext i; simp [Pi.single_apply]

theorem tail_change (G : Mat (n+1) (n+1) ℤ) (U : Mat n n ℤ) :
    tailM ((augment U)ᵀ * G * augment U) = Uᵀ * tailM G * U := by
  ext i j; simp [Matrix.mul_apply,Fin.sum_univ_succ]

theorem tail_normal {V D : Mat (n+1) (n+1) ℝ} (hu : ∀ i j, j < i → V i j = 0) :
    tailM (normal V D) = normal (tailM V) (tailM D) := by
  have h (i : Fin n) : V i.succ 0 = 0 := hu _ _ (Fin.succ_pos i)
  ext i j; simp [normal,Matrix.mul_apply,Fin.sum_univ_succ,h]

theorem tail_one [Zero R] [One R] : tailM (1 : Mat (n+1) (n+1) R) = 1 := by
  ext i j; simp [Matrix.one_apply]

theorem tail_normal_one {V D : Mat (n+1) (n+1) ℝ} (hu : ∀ i j, j < i → V i j = 0)
    (he : normal V D = 1) : normal (tailM V) (tailM D) = 1 := by
  rw [← tail_normal hu, he, tail_one]

theorem tail_mul {V : Mat (n+1) (n+1) ℝ} (hu : ∀ i j, j < i → V i j = 0)
    (x : Fin (n+1) → ℤ) (i : Fin n) :
    (V *ᵥ rv x) i.succ = (tailM V *ᵥ rv (fun j => x j.succ)) i := by
  simp [mulVec,dotProduct,Fin.sum_univ_succ,hu _ _ (Fin.succ_pos i)]

theorem Reduced.tail {V : Mat (n+1) (n+1) ℝ} (h : Reduced V) : Reduced (tailM V) := by
  refine ⟨fun i j hji => h.upper _ _ (Fin.succ_lt_succ_iff.mpr hji),fun _ => h.pos _,?_⟩
  intro i x hx
  obtain ⟨j,hj,hx⟩ := hx
  have hm := h.shortest i.succ (lead 0 x)
    ⟨j.succ, Fin.succ_le_succ_iff.mpr hj, by simpa⟩
  rw [Fin.sum_Ici_succ] at hm
  simp only [tail_mul h.upper,lead_succ] at hm
  exact hm

theorem dual_gram {V D : Mat n n ℝ} (he : normal V D = 1) : D⁻¹ = Vᵀ * V := by
  unfold normal at he
  apply inv_eq_right_inv
  rw [← Matrix.mul_assoc, ← mul_eq_one_comm, ← Matrix.mul_assoc]
  exact he

theorem norm_dual {V D : Mat n n ℝ} (he : normal V D = 1) (x : Vec n) :
    qf D⁻¹ x = ∑ k, ((V *ᵥ x) k)^2 := by
  rw [dual_gram he, qf, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct,sq]

theorem first_axis_norm {V D : Mat (n+1) (n+1) ℝ} (he : normal V D = 1)
    (hu : ∀ i j, j < i → V i j = 0) : qf D⁻¹ (axis 0) = (V 0 0)^2 := by
  have hz (i : Fin n) : V i.succ 0 = 0 := hu _ _ (Fin.succ_pos i)
  rw [norm_dual he, axis, mulVec_single_one]
  simp [Fin.sum_univ_succ, hz]

theorem Reduced.first_min {V D : Mat (n+1) (n+1) ℝ} (h : Reduced V)
    (he : normal V D = 1) (x : Fin (n+1) → ℤ) (hx : x ≠ 0) :
    (V 0 0)^2 ≤ qf D⁻¹ (rv x) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have hm := h.shortest 0 x ⟨j,Fin.zero_le j,hj⟩
  rw [norm_dual he]
  simpa using hm

end
end MordellWaring
