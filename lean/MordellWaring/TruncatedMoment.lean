import MordellWaring.PairTests
import MordellWaring.IncidenceBounds

/-! Exponential moments on finite products and the truncated pair test. -/
open Finset
open scoped Classical
namespace MordellWaring
open Incidence
noncomputable section

variable {t d s m : ℕ} {S : Block d s}
section
open Incidence.Test
variable (T : Test S)

def Incidence.Test.w (X : Block d s) : ℝ := 2 ^ T.Z X

def Incidence.Test.count (F : Finset (V d)) (X : Block d s) := ∑ R ∈ F, I (R ⊆ X.val)

theorem Incidence.Test.count_eq (F : Finset (V d)) (X : Block d s) :
    count F X = ((hit F X.val).card : ℝ) := iSum _ _

theorem Incidence.Test.count_avg (a : Sizes t d s m) (F : Finset (V d)) (r : ℕ) (hr : r ≤ s)
    (hF : ∀ R ∈ F, R.card = r) :
    avg (count (s := s) F) ≤ F.card * ((s:ℝ)/d)^r := by
  unfold count
  rw [avg_sum F (fun R (X : Block d s) => I (R ⊆ X.val))]
  apply le_trans (b := ∑ _R ∈ F, ((s:ℝ)/d)^r)
  · apply sum_le_sum
    intro R hR
    simpa [hF R hR] using contain a.sub a.dp R ((hF R hR).trans_le hr)
  · simp

theorem Incidence.Test.pointwise (X : Block d s) :
    T.w X - 1 ≤ count T.F X +
      ∑ r ∈ Icc 3 s, tail s r * count (S.val.powersetCard r) X := by
  have hn (r : ℕ) : 0 ≤ tail s r * count (S.val.powersetCard r) X := by
    rw [count_eq]; exact mul_nonneg (epos _).le (by positivity)
  rw [count_eq, w]
  by_cases h : overlap S X ≤ T.c
  · rw [Z, ite_eq_left h]
    by_cases h₃ : 3 ≤ overlap S X
    · have hr : overlap S X ∈ Icc 3 s := mem_Icc.mpr
        ⟨h₃,(card_le_card inter_subset_left).trans_eq S.property⟩
      refine le_trans ?_ (le_add_of_nonneg_of_le (by positivity)
        (single_le_sum (f := fun r => tail s r * count (S.val.powersetCard r) X)
          (fun r _ => hn r) hr))
      have hu : 1 ≤ count (S.val.powersetCard (overlap S X)) X := by
        rw [count_eq]
        exact_mod_cast (show 1 ≤ (hit (S.val.powersetCard (overlap S X)) X.val).card from
          card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,rfl⟩,
            inter_subset_right⟩⟩)
      refine le_trans (sub_le_self _ zero_le_one) (le_trans ?_
        (le_mul_of_one_le_right (show 0 ≤ tail s (overlap S X) from (epos _).le) hu))
      rw [← enat, hits_eq T]
      exact emono (T.growth _ inter_subset_left h₃ h)
    · have hl : (hit T.F X.val).card ≤ 1 := by
        apply (hits_le T X).trans
        have hh : overlap S X ≤ 2 := by omega
        exact (Nat.choose_le_choose 2 hh).trans (by decide)
      apply le_add_of_le_of_nonneg _ (sum_nonneg fun r _ => hn r)
      interval_cases (hit T.F X.val).card <;> norm_num
  · rw [Z, ite_eq_right h, pow_zero, sub_self]
    exact add_nonneg (by positivity) (sum_nonneg fun r _ => hn r)

theorem Incidence.Test.increment (a : Sizes t d s m) :
    (m:ℝ) * (avg T.w - 1) ≤ T.F.card/128 + 1 := by
  let _ := inhabited a.sub
  have h := mono T.pointwise
  have e : avg (fun x => T.w x - 1) = avg T.w - 1 := by
    unfold avg
    rw [sum_sub_distrib, sub_div]
    exact congrArg (avg T.w - ·) (avg_const (α := Block d s) 1)
  rw [e, avg_add, avg_sum (Icc 3 s)
    (fun r (X : Block d s) => tail s r * count (S.val.powersetCard r) X)] at h
  apply le_trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  rw [mul_add, mul_sum]
  apply add_le_add
  · have hF := count_avg a T.F 2 (by have := a.sp; omega)
      (fun R hR => (mem_powersetCard.mp (T.pairs hR)).2)
    apply le_trans (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _))
    nlinarith only [mul_le_mul_of_nonneg_left a.mu' (Nat.cast_nonneg (α := ℝ) T.F.card)]
  · refine le_trans (b := ∑ _r ∈ Icc 3 s, E (-(t:ℝ)/8)) (sum_le_sum ?_) ?_
    · intro r hr
      obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hr
      rw [avg_mul]
      have hR := count_avg a (S.val.powersetCard r) r hr₂
        (fun R hR => (mem_powersetCard.mp hR).2)
      rw [card_powersetCard, S.property] at hR
      apply le_trans _ (a.tailTerm r hr₁)
      rw [mul_left_comm (s.choose r:ℝ)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hR (epos _).le) (Nat.cast_nonneg _)
    · rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
      apply le_trans _ a.tails
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (epos _).le

theorem Incidence.Test.moment (a : Sizes t d s m) (M : ℕ) (hM : M ≤ m) :
    avg T.w ^ M / (2:ℝ)^T.F.card ≤ errorRate T.F.card := by
  let _ := inhabited a.sub
  have h1 : 1 ≤ avg T.w := by
    rw [← avg_const (α := Block d s) 1]
    exact mono fun x => one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have h2 : avg T.w ≤ E (2*(avg T.w-1)) := by
    rw [E, Real.rpow_def_of_pos (by norm_num)]
    apply le_trans _ (Real.exp_le_exp.mpr (show avg T.w-1 ≤ Real.log 2 * (2*(avg T.w-1)) by
      nlinarith [Real.log_two_gt_d9]))
    simpa using Real.add_one_le_exp (avg T.w-1)
  apply le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) h2 M)
    (by positivity))
  rw [epow, ← enat, ediv]
  apply emono
  nlinarith only [T.increment a, mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hM : (M:ℝ) ≤ m) (sub_nonneg.mpr h1)]
end

end
end MordellWaring
