import MordellWaring.BssBarrier
import MordellWaring.RadixFourSquares

/-! The Schur complement can be taken directly in active orthonormal coordinates.
A variational estimate controls its potential without extending a partial inverse. -/
open Matrix
namespace MordellWaring
noncomputable section

variable {m n : ℕ} {R : Type*}

def front (D : Mat (n+1) (n+1) R) : Mat n n R := D.submatrix Fin.castSucc Fin.castSucc
def rim (D : Mat (n+1) (n+1) R) : Fin n → R := fun i => D i.castSucc (Fin.last n)
def corner (D : Mat (n+1) (n+1) R) : R := D (Fin.last n) (Fin.last n)

def cut (D : Mat (n+1) (n+1) ℝ) : Mat n n ℝ :=
  front D - (corner D)⁻¹ • out (rim D)

theorem bil_push (D : Mat (n+1) (n+1) ℝ) (hs : D.IsSymm) (x y : Vec n) (r s : ℝ) :
    push x r ⬝ᵥ D *ᵥ push y s =
    x ⬝ᵥ front D *ᵥ y + (x ⬝ᵥ rim D) * s + r * (rim D ⬝ᵥ y) + r * corner D * s := by
  have he (i : Fin n) : (D *ᵥ push y s) i.castSucc = (front D *ᵥ y) i + rim D i * s := by
    simp [mulVec, dotProduct, Fin.sum_univ_castSucc, front, rim]
  have hl : (D *ᵥ push y s) (Fin.last n) = rim D ⬝ᵥ y + corner D * s := by
    simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, push_cast, push_last, rim, corner]
    simp_rw [hs.apply _ (Fin.last n)]
  change (∑ i : Fin (n+1), push x r i * (D *ᵥ push y s) i) = _
  rw [Fin.sum_univ_castSucc]
  simp only [he, hl, push_cast, push_last, mul_add, Finset.sum_add_distrib, dotProduct,
    Finset.sum_mul, mul_assoc]
  ring

theorem cut_min {D : Mat (n+1) (n+1) ℝ} (hs : D.IsSymm) (hp : 0 < corner D) (x : Vec n) :
    ∃ r : ℝ, qf D (push x r) = qf (cut D) x := by
  refine ⟨-(rim D ⬝ᵥ x) / corner D, ?_⟩
  rw [qf, bil_push D hs, dotProduct_comm x (rim D), cut, qf_sub, qf_smul, qf_out, qf]
  field_simp
  ring

theorem cut_diag_le {D : Mat (n+1) (n+1) ℝ} (hp : 0 < corner D) (i : Fin n) :
    cut D i i ≤ D i.castSucc i.castSucc := by
  simp only [cut, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, out_apply]
  exact sub_le_self _ (mul_nonneg (inv_pos.mpr hp).le (mul_self_nonneg _))

def reserve (m : ℝ) (k : ℕ) := 1/2 - (k : ℝ) * (4/m)

def gap (m : ℝ) (k : ℕ) (C : Mat n n ℝ) := C - reserve m k • (1 : Mat n n ℝ)

/-- The three conditions on the current normalized Gram matrix. -/
structure Active (d m : ℝ) (k : ℕ) (C : Mat n n ℝ) : Prop where
  pos : (gap m k C).PosDef
  tr : (gap m k C)⁻¹.trace ≤ 2*d
  diag : ∀ i, C i i ≤ 1

theorem active_start (n : ℕ) (m : ℝ) : Active n m 0 (1 : Mat n n ℝ) := by
  have he : gap m 0 (1 : Mat n n ℝ) = (1/2 : ℝ) • (1 : Mat n n ℝ) := by
    unfold gap reserve
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_zero]
    ring
  have hi : (gap m 0 (1 : Mat n n ℝ))⁻¹ = (2 : ℝ) • (1 : Mat n n ℝ) := by
    rw [he]
    apply inv_eq_right_inv
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    norm_num
  refine ⟨by rw [he]; exact PosDef.one.smul (by norm_num : (0:ℝ) < 1/2), ?_, by simp⟩
  rw [hi, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]

variable {d M₁ : ℝ} {k : ℕ}

theorem Active.positive {C : Mat n n ℝ} (h : Active d M₁ k C)
    (ht : 0 ≤ reserve M₁ k) : C.PosDef := by
  have hp := h.pos.add_posSemidef ((PosSemidef.one (n := Fin n) (R := ℝ)).smul ht)
  rwa [gap, sub_add_cancel] at hp

theorem Active.advance {C : Mat n n ℝ} (h : Active d M₁ k C)
    (hm : 0 < M₁) (hmd : 4096*d ≤ M₁) (S : Vec n → Prop)
    (pick : ∀ P : Mat n n ℝ, P.PosSemidef →
      ∃ w, S w ∧ qf P w ≤ 5 / (4*M₁) * P.trace) :
    ∃ w, S w ∧ Active d M₁ (k+1) (C - out w) := by
  obtain ⟨w,hw,hpos,htr⟩ := barrier_step hm hmd h.pos h.tr S pick
  have hg : gap M₁ (k+1) (C - out w) =
      gap M₁ k C + (4/M₁) • (1 : Mat n n ℝ) - out w := by
    ext i j
    simp only [gap, reserve, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨w,hw,by rw [hg]; exact hpos,by rw [hg]; exact htr,?_⟩
  intro i
  rw [Matrix.sub_apply, out_apply]
  exact (sub_le_self _ (mul_self_nonneg _)).trans (h.diag i)

theorem Active.schur {C : Mat (n+1) (n+1) ℝ} (h : Active d M₁ k C)
    (ht : 0 ≤ reserve M₁ k) : Active d M₁ k (cut C) := by
  have hc := h.positive ht
  have hp : 0 < corner C := hc.diag_pos
  let A := gap M₁ k C
  let B := gap M₁ k (cut C)
  have ha : A.PosDef := h.pos
  have lift (x : Vec n) : ∃ r, qf A (push x r) ≤ qf B x := by
    obtain ⟨r,hr⟩ := cut_min hc.isHermitian.isSymm hp x
    refine ⟨r,?_⟩
    simp only [A, B, gap, qf_sub, qf_smul, qf_one, push_dot, hr]
    nlinarith [mul_nonneg ht (mul_self_nonneg r)]
  have hb : B.PosDef := by
    apply PosDef.of_dotProduct_mulVec_pos
    · exact ((hc.isHermitian.submatrix Fin.castSucc).sub
        ((out_psd (rim C)).isHermitian.smul (star_trivial _))).sub
        (isHermitian_one.smul (star_trivial _))
    · intro x hx
      obtain ⟨r,hr⟩ := lift x
      have hz : push x r ≠ 0 := by
        intro hh
        exact hx (funext fun i => by simpa using congrFun hh i.castSucc)
      rw [star_trivial]
      exact (qf_pos ha hz).trans_le hr
  have hv (x : Vec n) : qf B⁻¹ x ≤ qf A⁻¹ (push x 0) := by
    obtain ⟨r,hr⟩ := lift (B⁻¹ *ᵥ x)
    have hu := inv_variational ha (push x 0) (push (B⁻¹ *ᵥ x) r)
    rw [push_dot, zero_mul, add_zero] at hu
    have he : qf B (B⁻¹ *ᵥ x) = qf B⁻¹ x := by
      rw [qf, solve_inv hb, dotProduct_comm]; rfl
    rw [he] at hr
    change 2 * qf B⁻¹ x - _ ≤ _ at hu
    linarith
  have he (i : Fin n) : push (axis i) 0 = axis i.castSucc := by
    funext j
    cases j using Fin.lastCases with
    | cast j => simp
    | last => simp [(Fin.castSucc_lt_last i).ne']
  refine ⟨hb, ?_, fun i => (cut_diag_le hp i).trans (h.diag _)⟩
  change B⁻¹.trace ≤ 2*d
  refine le_trans ?_ h.tr
  change B⁻¹.trace ≤ A⁻¹.trace
  simp only [trace,diag_apply]
  rw [Fin.sum_univ_castSucc]
  apply le_add_of_le_of_nonneg _ ha.inv.diag_pos.le
  apply Finset.sum_le_sum
  intro i _
  simpa only [he, qf_axis] using hv (axis i)

end
end MordellWaring
