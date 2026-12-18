import MordellWaring.Quadratic
import Mathlib.Tactic.LinearCombination

/-! The upper barrier in active, orthonormal coordinates.
The variable A below is the positive gap between barrier and accumulated cost. -/
open Matrix
namespace MordellWaring
noncomputable section

variable {n : ℕ} {A : Mat n n ℝ}

theorem sherman_morrison (hA : A.PosDef) (w : Vec n) (hw : qf A⁻¹ w < 1) :
    (A - out w).PosDef ∧
    (A - out w)⁻¹.trace = A⁻¹.trace + qf (A⁻¹ * A⁻¹) w / (1 - qf A⁻¹ w) := by
  let y := A⁻¹ *ᵥ w
  let t := (1 - qf A⁻¹ w)⁻¹
  have ht : 0 < t := inv_pos.mpr (sub_pos.mpr hw)
  have hs : w ᵥ* A⁻¹ = y := by rw [← mulVec_transpose, hA.inv.isHermitian.isSymm.eq]
  have hu : A *ᵥ y = w := solve_inv hA w
  have hx : (A - out w) * (A⁻¹ + t • out y) = 1 := by
    unfold out
    rw [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_smul, Matrix.sub_mul, pd_inverse hA,
      vecMulVec_mul, hs, mul_vecMulVec, hu, vecMulVec_mul_vecMulVec, vecMulVec_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hc : t * (1 - w ⬝ᵥ y) = 1 := inv_mul_cancel₀ (sub_pos.mpr hw).ne'
    linear_combination vecMulVec w y i j * hc
  constructor
  · rw [← inv_eq_left_inv hx]
    exact (hA.inv.add_posSemidef ((out_psd y).smul ht.le)).inv
  · have hy : qf (A⁻¹ * A⁻¹) w = y ⬝ᵥ y := by
      rw [qf, ← mulVec_mulVec, ← symm_dot hA.inv.isHermitian.isSymm]
    rw [inv_eq_right_inv hx, trace_add, trace_smul, out, trace_vecMulVec, hy,
      smul_eq_mul, div_eq_inv_mul]

/-- Per-axis variational bound for the drop of the inverse-trace potential. -/
theorem shift_estimate {B : Mat n n ℝ} {δ : ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (h : B = A + δ • (1 : Mat n n ℝ)) :
    δ * (B⁻¹ * B⁻¹).trace ≤ A⁻¹.trace - B⁻¹.trace := by
  have hx (x : Vec n) : δ * qf (B⁻¹ * B⁻¹) x ≤ qf A⁻¹ x - qf B⁻¹ x := by
    let y := B⁻¹ *ᵥ x
    have he : qf B y = qf B⁻¹ x := by
      change qf B (B⁻¹ *ᵥ x) = _
      rw [qf, solve_inv hB, dotProduct_comm]; rfl
    have hf : qf (B⁻¹ * B⁻¹) x = y ⬝ᵥ y := by
      rw [qf, ← mulVec_mulVec, ← symm_dot hB.inv.isHermitian.isSymm]
    have hv : 2 * qf B⁻¹ x - qf A y ≤ qf A⁻¹ x := inv_variational hA x y
    have ht : qf B y = qf A y + δ * (y ⬝ᵥ y) := by
      rw [h, qf_add, qf_smul, qf_one]
    rw [hf]
    linarith
  simp only [trace, diag_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  simpa only [qf_axis] using hx (axis i)

/-- One deterministic BSS step, for an arbitrary set of allowed rows.
Only the one-row test is assumed. The row cannot subsequently be rescaled. -/
theorem barrier_step {d m : ℝ} (hm : 0 < m) (hmd : 4096 * d ≤ m)
    (hA : A.PosDef) (htr : A⁻¹.trace ≤ 2*d)
    (S : Vec n → Prop)
    (pick : ∀ P : Mat n n ℝ, P.PosSemidef →
      ∃ w, S w ∧ qf P w ≤ 5 / (4*m) * P.trace) :
    ∃ w, S w ∧ (A + (4/m) • (1 : Mat n n ℝ) - out w).PosDef ∧
      (A + (4/m) • (1 : Mat n n ℝ) - out w)⁻¹.trace ≤ 2*d := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl he =>
    obtain ⟨w,hw,_⟩ := pick 1 PosSemidef.one
    have he' : A + (4/m) • (1 : Mat n n ℝ) - out w = A := Subsingleton.elim _ _
    exact ⟨w,hw,he'.symm ▸ hA,by rw [he']; exact htr⟩
  | inr hn =>
    let B := A + (4/m) • (1 : Mat n n ℝ)
    have hB : B.PosDef := hA.add (PosDef.one.smul (by positivity : 0 < (4:ℝ)/m))
    let Δ := A⁻¹.trace - B⁻¹.trace
    let C := B⁻¹ * B⁻¹
    have hC : C.PosDef := pd_sq hB.inv
    have hd : 4/m * C.trace ≤ Δ := shift_estimate hA hB rfl
    have hΔ : 0 < Δ := lt_of_lt_of_le (mul_pos (by positivity) hC.trace_pos) hd
    have htrace : (B⁻¹ + Δ⁻¹ • C).trace ≤ 2*d + m/4 := by
      rw [trace_add, trace_smul, smul_eq_mul, ← div_eq_inv_mul]
      refine add_le_add (by unfold Δ at hΔ; linarith) ?_
      rw [div_le_iff₀ hΔ]
      have hh := (div_mul_eq_mul_div 4 m C.trace).symm.le.trans hd
      rw [div_le_iff₀ hm] at hh
      linarith
    obtain ⟨w,hw,hw'⟩ := pick _ (hB.inv.posSemidef.add (hC.posSemidef.smul (inv_pos.mpr hΔ).le))
    have ht : qf (B⁻¹ + Δ⁻¹ • C) w < 1 := by
      refine lt_of_le_of_lt hw' ((mul_le_mul_of_nonneg_left htrace (by positivity : 0 ≤ 5/(4*m))).trans_lt ?_)
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 4*m)]
      linarith
    rw [qf_add, qf_smul, ← div_eq_inv_mul] at ht
    have hw1 : qf B⁻¹ w < 1 := by
      linarith [div_nonneg (qf_nn hC.posSemidef w) hΔ.le]
    obtain ⟨hpos,he⟩ := sherman_morrison hB w hw1
    refine ⟨w,hw,hpos,?_⟩
    change (B - out w)⁻¹.trace ≤ 2*d
    rw [he]
    have hfinal : qf C w / (1 - qf B⁻¹ w) ≤ Δ := by
      rw [div_le_iff₀ (sub_pos.mpr hw1)]
      have hh := (div_lt_iff₀ hΔ).mp (lt_sub_iff_add_lt'.mpr ht)
      linarith
    exact (add_le_add_right hfinal _).trans (by unfold Δ; linarith)

/-- One coefficient. The two neighboring choices have a weighted mean
with vanishing mixed term, regardless of the partial vector v. -/
theorem two_point {P : Mat n n ℝ} (hP : P.PosSemidef) (v : Vec n) (i : Fin n)
    (r a : ℝ) (ha : 0 < a) :
    ∃ j : ℤ, qf P (v + (r + j*a) • axis i) ≤ qf P v + a^2 / 4 * P i i := by
  let θ := Int.fract (r/a)
  let j := -⌊r/a⌋
  have ht : 0 ≤ θ := Int.fract_nonneg _
  have hu : 0 < 1 - θ := sub_pos.mpr (Int.fract_lt_one _)
  have hj : r + j*a = θ*a := by
    unfold j θ
    rw [Int.cast_neg, ← Int.self_sub_fract]
    field_simp
    ring
  have hj' : r + ((j-1 : ℤ) : ℝ)*a = (θ-1)*a := by
    push_cast
    linarith
  let f (s : ℝ) := qf P (v + s • axis i)
  have he : (1-θ)*f (θ*a) + θ*f ((θ-1)*a) =
      qf P v + θ*(1-θ)*a^2 * P i i := by
    simp only [f, qf_shift hP.isHermitian.isSymm, qf_axis]
    ring
  have hd : 0 ≤ P i i := hP.diag_nonneg
  have hl : θ*(1-θ)*a^2 * P i i ≤ a^2 / 4 * P i i := by
    apply mul_le_mul_of_nonneg_right _ hd
    nlinarith [mul_nonneg (sq_nonneg (θ - 1/2)) (sq_nonneg a)]
  by_cases h : f (θ*a) ≤ qf P v + a^2/4 * P i i
  · exact ⟨j,by rw [hj]; exact h⟩
  · refine ⟨j-1,?_⟩
    rw [hj']
    change f _ ≤ _
    by_contra! h'
    have hs := mul_lt_mul_of_pos_left (lt_of_not_ge h) hu
    have hs' := mul_le_mul_of_nonneg_left h'.le ht
    linarith

def rv (v : Fin n → ℤ) : Vec n := fun i => (v i : ℝ)

@[simp] theorem rv_apply (v : Fin n → ℤ) (i : Fin n) : rv v i = v i := rfl

private theorem rv_adjust (c : Fin n → ℤ) (i : Fin n) (j : ℤ) :
    rv (c + Pi.single i j) = rv c + (j : ℝ) • axis i := by
  funext l
  by_cases h : l = i <;> simp [h]

private def partTrace (P : Mat n n ℝ) (k : ℕ) :=
  ∑ i : Fin n, if i.val < k then P i i else 0

private theorem partTrace_add (P : Mat n n ℝ) {k : ℕ} (hk : k < n) :
    partTrace P (k+1) = partTrace P k + P ⟨k,hk⟩ ⟨k,hk⟩ := by
  let i : Fin n := ⟨k,hk⟩
  have he : (∑ j : Fin n, if j = i then P j j else 0) = P i i := by simp
  unfold partTrace
  rw [← show (∑ j : Fin n, if j = i then P j j else 0) = P ⟨k,hk⟩ ⟨k,hk⟩ from he,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j; simp [i]
  · have hne : j.val ≠ k := fun h' => h (Fin.ext h')
    simp [h, show j.val < k+1 ↔ j.val < k by omega]

/-- Reverse substitution in a triangular dual basis. Each step fixes exactly
one further component, without making assumptions on the earlier components. -/
theorem round_row {P V : Mat n n ℝ} (hP : P.PosSemidef)
    (hu : ∀ i j, j < i → V i j = 0) (hv : ∀ i, 0 < V i i)
    {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    (hb : ∀ i, m * (t * V i i)^2 ≤ 5) (y : Vec n) :
    ∃ c : Fin n → ℤ, qf P (t • (V *ᵥ (rv c - y))) ≤ 5/(4*m) * P.trace := by
  let u (c : Fin n → ℤ) := t • (V *ᵥ (rv c - y))
  have aux (k : ℕ) (hk : k ≤ n) (c : Fin n → ℤ) (v : Vec n)
      (he : ∀ i : Fin n, k ≤ i.val → v i = u c i) :
      ∃ z : Fin n → ℤ, qf P (u z) ≤ qf P v + 5/(4*m) * partTrace P k := by
    induction k generalizing c v with
    | zero =>
      have hh : v = u c := funext fun i => he i (Nat.zero_le _)
      exact ⟨c,by simp [partTrace, hh]⟩
    | succ k ih =>
      let i : Fin n := ⟨k,hk⟩
      let r := u c i - v i
      let a := t * V i i
      obtain ⟨j,hj⟩ := two_point hP v i r a (mul_pos ht (hv i))
      let c' : Fin n → ℤ := c + Pi.single i j
      let v' := v + (r + (j : ℝ) * a) • axis i
      have hadd (l : Fin n) : u c' l = u c l + (j : ℝ) * (t * V l i) := by
        unfold u c'
        rw [rv_adjust, add_sub_right_comm, mulVec_add, mulVec_smul, axis, mulVec_single_one]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, col_apply]
        ring
      have he' (l : Fin n) (hl : k ≤ l.val) : v' l = u c' l := by
        rw [hadd]
        by_cases h : l = i
        · subst l
          simp [v',r,a]
          ring
        · have hlt : i < l := lt_of_le_of_ne (show i ≤ l from hl) (Ne.symm h)
          simp [v',h, hu _ _ hlt, he l (show k+1 ≤ l.val from hlt)]
      obtain ⟨z,hz⟩ := ih (by omega) c' v' he'
      refine ⟨z,hz.trans ?_⟩
      have hsize : a^2/4 ≤ 5/(4*m) := by
        rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 4) (by positivity)]
        unfold a
        linarith [hb i]
      have hj' : qf P v' ≤ qf P v + 5/(4*m) * P i i :=
        hj.trans (add_le_add_right (mul_le_mul_of_nonneg_right hsize hP.diag_nonneg) _)
      rw [partTrace_add P (show k < n from hk)]
      change _ ≤ _ + _ * (_ + P i i)
      linarith
  obtain ⟨z,hz⟩ := aux n le_rfl 0 0 (fun i h => False.elim (not_lt_of_ge h i.isLt))
  have hh : partTrace P n = P.trace := by simp [partTrace, trace]
  refine ⟨z,?_⟩
  rw [hh] at hz
  simpa only [qf, zero_dotProduct, zero_add] using hz

end
end MordellWaring
