import MordellWaring.Parameters
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Translate the exact integer-power definitions to ceiling and real-power
formulas. In linear dimension the last inequality gives explicit constants
for the two upper estimates in terms of d. -/
namespace MordellWaring
noncomputable section

theorem L_ceiling (d : ℕ) : L d = ⌈Real.logb 2 (2 * (d:ℝ))⌉₊ := by
  simpa [L] using (Real.natCeil_logb_natCast 2 (2*d)).symm

theorem radix_ceiling (d m t : ℕ) (ht : 1 ≤ t) :
    B₀ d m t = ⌈((4:ℝ)*m*d) ^ (1 / (2*(t:ℝ)))⌉₊ := by
  let u := ((4:ℝ)*m*d) ^ (1 / (2*(t:ℝ)))
  have he (b : ℕ) : ⌈u⌉₊ ≤ b ↔ 4*m*d ≤ (b^2)^t := by
    have hp : 0 < 2*(t:ℝ) := by positivity
    rw [Nat.ceil_le]
    unfold u
    rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) hp,
      ← Nat.cast_ofNat (n := 2) (R := ℝ), Real.rpow_natCast_mul (by positivity),
      Real.rpow_natCast]
    norm_cast
  have hm : ⌈u⌉₊ ∈ {b : ℕ | 4*m*d ≤ (b^2)^t} := (he _).mp le_rfl
  exact le_antisymm (Nat.sInf_le hm) ((he _).mpr (Nat.sInf_mem (Set.nonempty_of_mem hm)))

private theorem radix_square_upper {d m t : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (ht : 1 ≤ t) :
    (B₀ d m t : ℝ)^2 ≤ 4 * ((4:ℝ)*m*d) ^ (1/(t:ℝ)) := by
  let z := (4:ℝ)*m*d
  let r := z ^ (1/(2*(t:ℝ)))
  have hz : 1 ≤ z := by
    have h1 : 1 ≤ 4*m*d :=
      (by decide : 1 ≤ 4).trans ((Nat.le_mul_of_pos_right _ hm).trans (Nat.le_mul_of_pos_right _ hd))
    unfold z; exact_mod_cast h1
  have hr : 1 ≤ r := Real.one_le_rpow hz (by positivity)
  have hc : (B₀ d m t : ℝ) ≤ 2*r := by
    rw [radix_ceiling _ _ _ ht]
    exact (Nat.ceil_lt_add_one (show 0 ≤ r by linarith)).le.trans (by linarith)
  have hx : r^2 = z ^ (1/(t:ℝ)) := by
    unfold r
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ z)]
    congr 1
    push_cast
    ring
  have ha := (sq_le_sq₀ (by positivity) (by linarith)).mpr hc
  rw [mul_pow,hx] at ha
  norm_num at ha
  simpa only [one_div] using ha

def linearConstant (t : ℕ) : ℝ := (16384*t : ℝ) * (16384*t : ℝ) ^ (1/(t:ℝ))

theorem linear_threshold_upper {d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) :
    (T d (.linear t ht) : ℝ) ≤ linearConstant t * (d:ℝ) ^ (1 + 2/(t:ℝ)) := by
  have hmd := M_pos hd (.linear t ht)
  rw [T,Nat.cast_mul,Nat.cast_pow]
  apply le_trans (mul_le_mul_of_nonneg_left (radix_square_upper hd hmd ht) (Nat.cast_nonneg _))
  rw [M, linearConstant]
  push_cast
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [show 4 * (4096 * (t:ℝ) * d) * d = 16384 * t * (d:ℝ)^2 by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hd'.le,
    Real.rpow_add hd', Real.rpow_one]
  push_cast
  rw [← mul_div_assoc, mul_one]
  exact le_of_eq (by ring)

theorem linear_thresholds {d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) :
    (d:ℝ)^2 * T d (.linear t ht) ≤ linearConstant t * (d:ℝ) ^ (3 + 2/(t:ℝ)) ∧
    (d:ℝ) * T d (.linear t ht) ≤ linearConstant t * (d:ℝ) ^ (2 + 2/(t:ℝ)) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hh := linear_threshold_upper hd ht
  have h₁ := mul_le_mul_of_nonneg_left hh (sq_nonneg (d:ℝ))
  have h₂ := mul_le_mul_of_nonneg_left hh hd'.le
  constructor
  · rw [show (3:ℝ) + 2/t = 2 + (1 + 2/t) by ring, Real.rpow_add hd',Real.rpow_two]
    exact h₁.trans_eq (by ring)
  · rw [show (2:ℝ) + 2/t = 1 + (1 + 2/t) by ring, Real.rpow_add hd',Real.rpow_one]
    exact h₂.trans_eq (by ring)

end
end MordellWaring
