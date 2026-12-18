import MordellWaring.Spec
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Real quadratic forms in column coordinates. -/
open Matrix
namespace MordellWaring
noncomputable section
variable {m n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ

def qf (A : Mat n n ℝ) (x : Vec n) : ℝ := x ⬝ᵥ A *ᵥ x

def out (x : Vec n) : Mat n n ℝ := vecMulVec x x

def axis (i : Fin n) : Vec n := Pi.single i 1

@[simp] theorem axis_apply (i j : Fin n) : axis i j = if j = i then 1 else 0 :=
  Pi.single_apply _ _ _

@[simp] theorem axis_dot (i : Fin n) (x : Vec n) : axis i ⬝ᵥ x = x i := by
  rw [axis, single_dotProduct, one_mul]

@[simp] theorem dot_axis (x : Vec n) (i : Fin n) : x ⬝ᵥ axis i = x i := by
  rw [dotProduct_comm, axis_dot]

@[simp] theorem qf_axis (A : Mat n n ℝ) (i : Fin n) : qf A (axis i) = A i i := by
  rw [qf, axis_dot, axis, mulVec_single_one]; rfl

theorem qf_pos {A : Mat n n ℝ} (h : A.PosDef) {x : Vec n} (hx : x ≠ 0) :
    0 < qf A x := by simpa only [star_trivial, qf] using h.dotProduct_mulVec_pos hx

theorem qf_nn {A : Mat n n ℝ} (h : A.PosSemidef) (x : Vec n) :
    0 ≤ qf A x := by simpa only [star_trivial, qf] using h.dotProduct_mulVec_nonneg x

theorem qf_add (A B : Mat n n ℝ) (x : Vec n) :
    qf (A + B) x = qf A x + qf B x := by rw [qf, add_mulVec, dotProduct_add]; rfl

theorem qf_sub (A B : Mat n n ℝ) (x : Vec n) :
    qf (A - B) x = qf A x - qf B x := by rw [qf, sub_mulVec, dotProduct_sub]; rfl

theorem qf_smul (t : ℝ) (A : Mat n n ℝ) (x : Vec n) :
    qf (t • A) x = t * qf A x := by rw [qf, smul_mulVec, dotProduct_smul]; rfl

@[simp] theorem qf_one (x : Vec n) : qf 1 x = x ⬝ᵥ x := by rw [qf, one_mulVec]

theorem qf_congr (A : Mat n n ℝ) (B : Mat n m ℝ) (x : Vec m) :
    qf (Bᵀ * A * B) x = qf A (B *ᵥ x) := by
  rw [qf, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl

theorem symm_dot {A : Mat n n ℝ} (h : A.IsSymm) (x y : Vec n) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ A *ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq]

theorem qf_shift {A : Mat n n ℝ} (h : A.IsSymm) (v u : Vec n) (t : ℝ) :
    qf A (v + t • u) = qf A v + 2 * t * (v ⬝ᵥ A *ᵥ u) + t ^ 2 * qf A u := by
  have he : u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by rw [dotProduct_comm, symm_dot h]
  simp only [qf, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, he]
  ring

@[simp] theorem out_apply (x : Vec n) (i j : Fin n) : out x i j = x i * x j := rfl

theorem out_mulVec (x y : Vec n) : out x *ᵥ y = (x ⬝ᵥ y) • x := by
  rw [out, vecMulVec_mulVec]
  funext i
  change x i * (x ⬝ᵥ y) = (x ⬝ᵥ y) * x i
  exact mul_comm _ _

theorem qf_out (v x : Vec n) : qf (out v) x = (v ⬝ᵥ x)^2 := by
  rw [qf, out_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm x, sq]

theorem out_psd (x : Vec n) : (out x).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_iff_isSymm.mpr ?_, ?_⟩
  · exact transpose_vecMulVec x x
  · intro y
    rw [star_trivial, ← qf, qf_out]
    exact sq_nonneg _

theorem out_transform (A : Mat n m ℝ) (x : Vec m) :
    A * out x * Aᵀ = out (A *ᵥ x) := by
  rw [out, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]; rfl

theorem pd_sq {A : Mat n n ℝ} (h : A.PosDef) : (A * A).PosDef := by
  have hp := (PosDef.one (n := Fin n) (R := ℝ)).conjTranspose_mul_mul_same
    (mulVec_injective_of_isUnit h.isUnit)
  rwa [h.isHermitian.eq, Matrix.mul_one] at hp

theorem pd_inverse {A : Mat n n ℝ} (h : A.PosDef) : A * A⁻¹ = 1 :=
  mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp h.isUnit)

theorem solve_inv {A : Mat n n ℝ} (h : A.PosDef) (x : Vec n) :
    A *ᵥ A⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, pd_inverse h, one_mulVec]

theorem inv_variational {A : Mat n n ℝ} (h : A.PosDef) (x y : Vec n) :
    2 * (x ⬝ᵥ y) - qf A y ≤ qf A⁻¹ x := by
  have hs := h.isHermitian.isSymm
  have hn := qf_nn h.posSemidef (y + (-1 : ℝ) • (A⁻¹ *ᵥ x))
  rw [qf_shift hs, solve_inv h] at hn
  unfold qf at *
  rw [solve_inv h,
    dotProduct_comm y x, dotProduct_comm (A⁻¹ *ᵥ x)] at hn
  linarith

end
end MordellWaring
