import MordellWaring.IncidenceGram
import MordellWaring.SignedCount

/-! Comparison at powers of four. The signed count includes all row orderings. -/
open Matrix
open Finset
open scoped Classical
namespace MordellWaring
open Incidence
noncomputable section

variable {t d s m : ℕ}
section
open Incidence.Sizes
variable (a : Sizes t d s m)
include a

theorem Incidence.Sizes.rows_cost :
    6 * (1 + ((m/256:ℕ):ℝ)*d/((m*s+d:ℕ):ℝ)) ≤ (d:ℝ)/(16*s) := by
  have hd := a.dp
  have hs := a.sp
  have hm := a.mp
  have hu : 256*(s:ℝ) ≤ d := by exact_mod_cast a.large
  have h : ((m/256:ℕ):ℝ) * 256 ≤ m := by exact_mod_cast Nat.div_mul_le_self m 256
  have he : ((m/256:ℕ):ℝ)*d/((m*s+d:ℕ):ℝ) ≤ (d:ℝ)/(256*s) := by
    push_cast
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) s),
      (Nat.cast_nonneg (α := ℝ) d)]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right he 1) (by norm_num : (0:ℝ) ≤ 6))
  field_simp
  linarith

theorem Incidence.Sizes.power_cost : (d:ℝ)^d ≤ 2^(m*s) := by
  rw [a.de, epow, ← enat]
  apply emono
  exact_mod_cast a.ms

theorem Incidence.Sizes.order_cost : (m.factorial:ℝ) ≤ 2^(m*s) := by
  have h : (m:ℝ) ≤ 2^s := by
    rw [← enat]
    exact a.me.trans (emono (by rw [a.hs]; linarith [a.ht]))
  rw [mul_comm m s, pow_mul]
  exact le_trans (by exact_mod_cast Nat.factorial_le_pow m)
    (pow_le_pow_left₀ (Nat.cast_nonneg m) h m)

theorem Incidence.Sizes.separation :
    2 * ((shortGrams d (m/256) (m*s+d)).ncard * m.factorial) < d.choose s ^ m := by
  have hd := a.dp
  have hs := a.sp
  have hm := a.mp
  have hp : 0 < m*s := by positivity
  let c := (d:ℝ)/(16*s)
  have hc : 0 < c := by unfold c; positivity
  have hd' : c ≤ d := div_le_self (by positivity) (by
    have h : (3:ℝ) ≤ s := by exact_mod_cast hs
    linarith)
  have hu : ((shortGrams d (m/256) (m*s+d)).ncard:ℝ) ≤ c^(m*s) * 2^(m*s) := by
    obtain ⟨_,h,h'⟩ := signed_count d (m/256) (m*s+d) hd (by omega)
    apply le_trans ((Nat.cast_le.mpr h).trans h')
    apply le_trans (pow_le_pow_left₀ (by positivity) a.rows_cost _)
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hc.le hd' _).trans a.power_cost)
      (by positivity)
  have h₂ : (2:ℝ) ≤ 2^(m*s) := le_self_pow₀ (by norm_num) (by omega)
  have hi : 2 * (c * 2 * 2) < (d:ℝ)/s := by
    unfold c
    field_simp
    linarith
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  calc
    _ ≤ (2:ℝ)^(m*s) * (c^(m*s) * 2^(m*s) * 2^(m*s)) := by
      have := a.order_cost
      gcongr
    _ = (2 * (c * 2 * 2))^(m*s) := by simp only [mul_pow]
    _ < ((d:ℝ)/s)^(m*s) := pow_lt_pow_left₀ hi (by positivity) hp.ne'
    _ ≤ _ := by
      rw [mul_comm m s,pow_mul]
      exact pow_le_pow_left₀ (by positivity) (choose_lower a.sub (by omega)) _
end

theorem Incidence.hard_list (a : Sizes t d s m) :
    ∃ X : Draws d s m, Good X ∧
      ∀ (h : ℕ) (B : Mat h d ℤ), Bᵀ * B = G X → m / 256 < h := by
  by_contra! he
  have hf := (Signed.count d (m/256) (m*s+d)).1
  have hc : (grams d s m).card ≤ (shortGrams d (m/256) (m*s+d)).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hf]
    apply card_le_card
    intro g hg
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hg
    obtain ⟨h,B,hB,hh⟩ := he X (mem_filter.mp hX).2
    rw [Set.Finite.mem_toFinset]
    refine ⟨total X, ?_⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hh
    rw [hk]
    exact ⟨stack B (0 : Mat k d ℤ), by simp [stack_gram,hB]⟩
  exact a.separation.not_ge ((many a).le.trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)))

end
end MordellWaring

namespace MordellWaring
open Incidence
theorem power_obstruction :
  ∀ (t : ℕ), 1024 ≤ t →
    let d := 4 ^ t
    let s := 7 * t
    let m := familySize d s
    ∃ G : Mat d d ℤ, (realMat G).PosDef ∧ binaryIdentity G ∧
      G.trace = ((m*s + d : ℕ) : ℤ) ∧
      ∀ (h : ℕ) (B : Mat h d ℤ), Bᵀ * B = G → m / 256 < h := by
  intro t ht
  obtain ⟨X,_,hX⟩ := hard_list
    (show Sizes t (4^t) (7*t) (familySize (4^t) (7*t)) from ⟨ht,rfl,rfl,rfl⟩)
  exact ⟨G X, positive _, binary _ (entries X), total X, hX⟩
end MordellWaring
