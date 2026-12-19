import MordellWaring.FiniteDraws

/-! Numerical costs of the truncated moment and the three union bounds. -/
open Finset
open scoped Classical
namespace MordellWaring
open Incidence
noncomputable section

variable {t d s m : ℕ}
def Incidence.errorRate (f : ℕ) := E (2 - 63*(f:ℝ)/64)
def Incidence.tail (s r : ℕ) := E (((s:ℝ)/4+2)*(r-2:ℝ))

section
open Incidence.Sizes
variable (a : Sizes t d s m)
include a

theorem Incidence.Sizes.tailTerm (r : ℕ) (hr : 3 ≤ r) :
    (m:ℝ) * (((s.choose r : ℕ) : ℝ) * (tail s r * ((s:ℝ)/d)^r)) ≤ E (-(t:ℝ)/8) := by
  have h : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hm := a.me
  have hc : (s.choose r : ℝ) ≤ E (t/64)^r := by
    apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg _) a.se r)
    exact_mod_cast Nat.choose_le_pow s r
  have hq : (s:ℝ)/d ≤ E (t/64)/E (2*t) := by
    rw [← a.de]; exact div_le_div_of_nonneg_right a.se (by positivity)
  have hz : 0 ≤ tail s r := (epos _).le
  calc
    _ ≤ E (4*t) * (E (t/64)^r * (tail s r * (E (t/64) / E (2*t))^r)) := by
      have := epos (4*t)
      have := epos (t/64)
      gcongr
    _ ≤ _ := by
      rw [tail, ediv, epow, epow, eadd, eadd, eadd, a.hs]
      apply emono
      nlinarith only [a.ht, mul_nonneg (show (0:ℝ) ≤ t-1024 by linarith [a.ht])
        (sub_nonneg.mpr h), h]

theorem Incidence.Sizes.tails : (s:ℝ)*E (-(t:ℝ)/8) ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_right a.se (epos _).le) ?_
  rw [eadd]
  exact (small (by linarith [a.ht])).trans (by norm_num)

theorem Incidence.Sizes.repeat_cost : (m:ℝ)^2 / (d.choose s : ℝ) ≤ 1/8 := by
  have hp := a.sp
  have hd := a.dp
  have hc := choose_lower a.sub (show 0 < s by omega)
  have hd' : E (2*t) / E (t/64) ≤ (d:ℝ)/s := by
    rw [← a.de]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) a.se
  have hp' : 0 < E (2*t) / E (t/64) := div_pos (epos _) (epos _)
  refine le_trans (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) a.me 2)
    (pow_pos hp' _) ((pow_le_pow_left₀ hp'.le hd' s).trans hc)) ?_
  rw [ediv, epow, epow, ediv, a.hs]
  push_cast
  apply small
  nlinarith [a.ht]

theorem Incidence.Sizes.all_cost :
    (d.choose s:ℝ) * errorRate (s.choose 2) ≤ 1/8 := by
  have h : (s.choose 2:ℝ) * 2 = (s:ℝ)*(s-1:ℝ) := by
    have h₁ := a.sp
    have e : (s:ℝ)-1 = ((s-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega)]; simp
    rw [e]
    exact_mod_cast (show s.choose 2 * 2 = s*(s-1) by
      simpa [Nat.sub_add_cancel (show 1 ≤ s by omega)] using
        (Nat.add_one_mul_choose_eq (s-1) 1).symm)
  have hc : (d.choose s:ℝ) ≤ (d:ℝ)^s := by exact_mod_cast Nat.choose_le_pow d s
  refine le_trans (mul_le_mul_of_nonneg_right hc (show 0 ≤ errorRate (s.choose 2) from (epos _).le)) ?_
  rw [a.de, errorRate, epow, eadd]
  apply small
  rw [a.hs] at h ⊢
  nlinarith only [h, a.ht, sq_nonneg ((t:ℝ)-1024)]

theorem Incidence.Sizes.cross_cost {b : ℕ} (hb : 1 ≤ b) (hb' : 2*b < s) :
    (m:ℝ) * (((s:ℝ)*d)^b * errorRate ((s-b)*b)) ≤ E (-(t:ℝ)/2) := by
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hb₂ : 2*(b:ℝ) < 7*t := a.hs ▸ (by exact_mod_cast hb' : 2*(b:ℝ) < s)
  have he : 0 ≤ errorRate ((s-b)*b) := (epos _).le
  calc
    _ ≤ E (4*t) * ((E (t/64)*d)^b * errorRate ((s-b)*b)) := by
      have h := a.me
      have h' := a.se
      have := epos (4*t)
      have := epos (t/64)
      gcongr
    _ ≤ _ := by
      rw [a.de, errorRate, eadd, epow, eadd, eadd, Nat.cast_mul,
        Nat.cast_sub (by omega : b ≤ s), a.hs]
      apply emono
      have hu : (0:ℝ) ≤ ((b:ℝ)-1)*(4*t-b) :=
        mul_nonneg (by linarith) (by linarith)
      have hv : (0:ℝ) ≤ ((b:ℝ)-1)*(t-1024) :=
        mul_nonneg (by linarith) (by linarith [a.ht])
      nlinarith only [hu, hv, hb₁, a.ht]

theorem Incidence.Sizes.crosses : (s:ℝ)*E (-(t:ℝ)/2) ≤ 1/8 := by
  refine le_trans (mul_le_mul_of_nonneg_right a.se (epos _).le) ?_
  rw [eadd]
  exact small (by linarith [a.ht])
end

end
end MordellWaring
