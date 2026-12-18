import MordellWaring.Active
import Mathlib.LinearAlgebra.Matrix.Integer

/-! Integer change of coordinates and compatibility of Schur elimination with an
upper triangular dual basis. -/
open Matrix
namespace MordellWaring
noncomputable section

variable {l m n : ℕ}

@[simp] theorem realMat_apply (A : Mat m n ℤ) (i : Fin m) (j : Fin n) :
    realMat A i j = A i j := rfl

@[simp] theorem realMat_mul (A : Mat m n ℤ) (B : Mat n l ℤ) :
    realMat (A * B) = realMat A * realMat B := by
  ext; simp [Matrix.mul_apply]

@[simp] theorem realMat_transpose (A : Mat m n ℤ) :
    realMat Aᵀ = (realMat A)ᵀ := rfl

@[simp] theorem realMat_one : realMat (1 : Mat n n ℤ) = 1 := by
  ext; simp [Matrix.one_apply]

@[simp] theorem realMat_sub (A B : Mat m n ℤ) :
    realMat (A - B) = realMat A - realMat B := by
  ext; simp

@[simp] theorem realMat_det (A : Mat n n ℤ) : (realMat A).det = (A.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det A).symm

theorem realMat_inj : Function.Injective (realMat (m := m) (n := n)) := by
  intro A B h
  ext i j
  exact Int.cast_injective (α := ℝ) (congrArg (fun M => M i j) h)

@[simp] theorem rv_mulVec (A : Mat m n ℤ) (x : Fin n → ℤ) :
    rv (A *ᵥ x) = realMat A *ᵥ rv x := by
  funext; simp [mulVec,dotProduct]

theorem rv_inj : Function.Injective (rv (n := n)) := by
  intro x y h; funext i
  exact Int.cast_injective (α := ℝ) (congrFun h i)

@[simp] theorem rv_zero : rv (0 : Fin n → ℤ) = 0 := by funext; simp

theorem rv_qf (G : Mat n n ℤ) (x : Fin n → ℤ) :
    qf (realMat G) (rv x) = (↑(x ⬝ᵥ G *ᵥ x) : ℝ) := by
  rw [qf, ← rv_mulVec]
  simp [dotProduct]

@[simp] theorem rv_sub (x y : Fin n → ℤ) : rv (x - y) = rv x - rv y := by
  funext; simp

theorem realMat_unit {U : Mat n n ℤ} (hu : IsUnit U.det) : IsUnit (realMat U) := by
  rw [isUnit_iff_isUnit_det, realMat_det]
  exact hu.map (Int.castRingHom ℝ)

def normal (V D : Mat n n ℝ) := V * D * Vᵀ

theorem normal_entry (V D : Mat n n ℝ) (i j : Fin n) :
    normal V D i j = V i ⬝ᵥ D *ᵥ V j := by
  rw [dotProduct_mulVec]
  rfl

theorem normal_sub (V C D : Mat n n ℝ) :
    normal V (C - D) = normal V C - normal V D := by
  rw [normal, Matrix.mul_sub, Matrix.sub_mul]; rfl

theorem normal_out (V : Mat n n ℝ) (x : Vec n) :
    normal V (out x) = out (V *ᵥ x) := out_transform V x

theorem normal_smul (V D : Mat n n ℝ) (s : ℝ) :
    normal V (s • D) = s • normal V D := by
  rw [normal, Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem front_row (V : Mat (n+1) (n+1) ℝ) (i : Fin n) :
    V i.castSucc = push (front V i) (rim V i) := by
  funext j
  cases j using Fin.lastCases with
  | cast j => rw [push_cast]; rfl
  | last => rw [push_last]; rfl

variable {V D : Mat (n+1) (n+1) ℝ}

theorem last_row (hu : ∀ i j, j < i → V i j = 0) :
    V (Fin.last n) = push 0 (corner V) := by
  funext j
  cases j using Fin.lastCases with
  | cast j => rw [push_cast]; exact hu _ _ (Fin.castSucc_lt_last j)
  | last => rw [push_last]; rfl

theorem normal_corner (hu : ∀ i j, j < i → V i j = 0) (hs : D.IsSymm) :
    corner (normal V D) = (corner V)^2 * corner D := by
  unfold corner
  rw [normal_entry,last_row hu, bil_push D hs]
  simp [corner]
  ring

theorem normal_rim (hu : ∀ i j, j < i → V i j = 0) (hs : D.IsSymm) (i : Fin n) :
    rim (normal V D) i =
      (front V *ᵥ rim D) i * corner V + rim V i * corner D * corner V := by
  change normal V D i.castSucc _ = _
  rw [normal_entry,front_row V i, last_row hu, bil_push D hs]
  simp [mulVec]

theorem cut_normal (hu : ∀ i j, j < i → V i j = 0) (hs : D.IsSymm)
    (hv : 0 < corner V) (hd : 0 < corner D) :
    cut (normal V D) = normal (front V) (cut D) := by
  rw [cut, cut, normal_sub, normal_smul, normal_out, normal_corner hu hs]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, out_apply, smul_eq_mul, normal_rim hu hs]
  change normal V D i.castSucc j.castSucc - _ = _ - _
  rw [normal_entry, front_row V i, front_row V j, bil_push D hs, normal_entry,
    dotProduct_comm (rim D)]
  change _ + (front V *ᵥ rim D) i * _ + _ * (front V *ᵥ rim D) j + _ - _ = _ - _
  field_simp
  ring

end
end MordellWaring
