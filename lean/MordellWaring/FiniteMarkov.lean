import MordellWaring.TruncatedMoment

/-! Finite Markov inequalities. In the second test the label i alone is fixed. -/
open Finset
open scoped Classical
namespace MordellWaring
open Incidence
noncomputable section

variable {t d s m : ℕ} {S : Block d s}
section
open Incidence.Test
variable (T : Test S)

def Incidence.Test.pass (J : Finset (Fin m)) (X : Draws d s m) : Prop :=
  T.F.card ≤ ∑ j ∈ J, T.Z (X j)

theorem Incidence.Test.markov (J : Finset (Fin m)) (X : Draws d s m) :
    (2:ℝ)^T.F.card * I (T.pass J X) ≤ ∏ j ∈ J, T.w (X j) := by
  simp only [w, prod_pow_eq_pow_sum]
  by_cases h : T.pass J X
  · rw [it h, mul_one]
    exact pow_le_pow_right₀ (by norm_num) h
  · rw [iff0 h, mul_zero]
    positivity

theorem Incidence.Test.all_draws (a : Sizes t d s m) :
    avg (fun X : Draws d s m => I (T.pass univ X)) ≤ errorRate T.F.card := by
  refine le_trans ?_ (T.moment a m le_rfl)
  rw [le_div_iff₀' (by positivity), ← avg_mul, ← avg_indep]
  exact mono (T.markov univ)

theorem Incidence.Test.fixed_draw (a : Sizes t d s m) (i : Fin m) (x : Block d s) :
    avg (fun X : Draws d s m => I (X i = x ∧ T.pass (univ.erase i) X)) ≤
      (1 / Fintype.card (Block d s)) * errorRate T.F.card := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (T.moment a (m-1) (by omega)) (by positivity))
  rw [← mul_div_assoc, le_div_iff₀' (by positivity), ← avg_mul]
  have e := avg_fixed i x (fun _ => T.w)
  rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at e
  rw [← e]
  apply mono
  intro X
  by_cases h : X i = x
  · rw [it h, one_mul, and_iff_right h]
    exact T.markov _ _
  · simp [h, I]
end

theorem Incidence.repeated_pair (a : Sizes t d s m) (i j : Fin m) :
    avg (fun X : Draws d s m => I (i ≠ j ∧ X i = X j)) ≤ 1 / Fintype.card (Block d s) := by
  let _ := inhabited a.sub
  by_cases h : i = j
  · simp only [h, ne_eq, not_true_eq_false, false_and, iff0 (not_false), avg_const]
    positivity
  have hp : 0 < Fintype.card (Block d s) := Fintype.card_pos
  apply le_trans (union_bound univ
    (fun (x : Block d s) (X : Draws d s m) => X i = x ∧ X j = x)
    _ (fun X e => ⟨X j, mem_univ _, e.2, rfl⟩))
  have e (x : Block d s) :
      avg (fun X : Draws d s m => I (X i = x ∧ X j = x)) =
        (1 / Fintype.card (Block d s)) * (1 / Fintype.card (Block d s)) := by
    let f (k : Fin m) (y : Block d s) := if j = k then I (y = x) else 1
    have he := avg_fixed i x f
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩
    have hf (k : Fin m) : avg (f k) =
        if j = k then (1:ℝ) / Fintype.card (Block d s) else 1 := by
      by_cases hk : j = k <;> simp [f,hk,avg_point,avg_const]
    simp_rw [hf] at he
    rw [prod_ite_eq _ _ (fun _ => (1:ℝ) / Fintype.card (Block d s)), ite_eq_left hj] at he
    rw [← he]
    congr 1
    funext X
    unfold f
    rw [prod_ite_eq, ite_eq_left hj]
    by_cases hi : X i = x <;> simp [I,hi]
  simp_rw [e]
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (by field_simp)

end
end MordellWaring
