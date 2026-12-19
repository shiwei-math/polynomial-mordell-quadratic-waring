import MordellWaring.ExponentSpec
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-! Size estimates. All exponential comparisons below have real exponents. -/
open Finset
open scoped Classical
namespace MordellWaring
noncomputable section

def Incidence.E (x : ℝ) : ℝ := (2 : ℝ) ^ x
open Incidence
theorem Incidence.epos (x : ℝ) : 0 < E x := by unfold E; positivity
theorem Incidence.emono : Monotone E := fun _ _ h => Real.rpow_le_rpow_of_exponent_le (by norm_num) h
theorem Incidence.eadd (x y : ℝ) : E x * E y = E (x+y) :=
  (Real.rpow_add (by norm_num : (0:ℝ) < 2) _ _).symm
theorem Incidence.ediv (x y : ℝ) : E x / E y = E (x-y) :=
  (Real.rpow_sub (by norm_num : (0:ℝ) < 2) _ _).symm
theorem Incidence.epow (x : ℝ) (n : ℕ) : E x ^ n = E (x*n) :=
  (Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) _ _).symm
theorem Incidence.enat (n : ℕ) : E n = 2 ^ n := Real.rpow_natCast _ _
theorem Incidence.small {x : ℝ} (h : x ≤ -3) : E x ≤ 1/8 := by
  apply (emono h).trans
  norm_num [E, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast_mul]

structure Incidence.Sizes (t d s m : ℕ) : Prop where
  big : 1024 ≤ t
  dim : d = 4 ^ t
  len : s = 7 * t
  num : m = familySize d s

variable {t d s m : ℕ}

set_option exponentiation.threshold 1024 in
private theorem Incidence.start_size (ht : 1024 ≤ t) : (7*t)^64 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    apply Nat.le_of_mul_le_mul_left _ (by norm_num : 0 < 1024^64)
    calc
      _ = (1024 * (7 * (t+1)))^64 := (mul_pow _ _ _).symm
      _ ≤ (1025 * (7*t))^64 := Nat.pow_le_pow_left (by omega) _
      _ = 1025^64 * (7*t)^64 := mul_pow _ _ _
      _ ≤ (1024^64 * 2) * 2^t := Nat.mul_le_mul (by norm_num) ih
      _ = _ := by rw [pow_succ' 2 t, mul_assoc]

section
open Incidence.Sizes
variable (a : Sizes t d s m)
include a
theorem Incidence.Sizes.ht : 1024 ≤ (t:ℝ) := by exact_mod_cast a.big
theorem Incidence.Sizes.hs : (s:ℝ) = 7*t := by exact_mod_cast a.len
theorem Incidence.Sizes.sp : 3 ≤ s := by rw [a.len]; have := a.big; omega
theorem Incidence.Sizes.dp : 0 < d := by rw [a.dim]; positivity
theorem Incidence.Sizes.sd : 512*t*s ≤ d := by
  have h := start_size a.big
  rw [← a.len] at h
  have h₁ : s ≤ 2^t := le_trans (Nat.le_self_pow (by decide : 64 ≠ 0) _) h
  have h₂ : 512*t ≤ 2^t := by
    have hh := a.big
    have hts := a.len
    calc
      _ ≤ 512*s := Nat.mul_le_mul_left _ (by omega)
      _ ≤ s^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ s^64 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := h
  rw [a.dim, show 4 = 2*2 by rfl, mul_pow]
  exact Nat.mul_le_mul h₂ h₁

theorem Incidence.Sizes.large : 256*s ≤ d :=
  le_trans (Nat.mul_le_mul_right s (show 256 ≤ 512*t by have := a.big; omega)) a.sd
theorem Incidence.Sizes.sub : s ≤ d := by have := a.large; omega
theorem Incidence.Sizes.de : (d:ℝ) = E (2*t) := by
  rw [a.dim, Nat.cast_pow, E, Real.rpow_mul_natCast (by norm_num)]
  norm_num
theorem Incidence.Sizes.se : (s:ℝ) ≤ E (t/64) := by
  apply le_of_pow_le_pow_left₀ (n := 64) (by decide) (epos _).le
  rw [epow, show (t:ℝ)/64 * (↑(64:ℕ):ℝ) = t by push_cast; ring, enat]
  rw [a.len]
  exact_mod_cast start_size a.big

theorem Incidence.Sizes.mu : m * (128 * s^2) ≤ d^2 := by
  rw [a.num, familySize]
  exact Nat.div_mul_le_self _ _
theorem Incidence.Sizes.md : m ≤ d^2 := by
  have := a.sp
  exact (Nat.le_mul_of_pos_right m (by positivity)).trans a.mu
theorem Incidence.Sizes.ml : d^2 ≤ m * (256 * s^2) := by
  have h := a.sp
  have k := a.large
  have h₁ : 128 * s^2 ≤ d^2 := by
    nlinarith [Nat.pow_le_pow_left k 2]
  have hm : 1 ≤ m := by
    rw [a.num, familySize, Nat.le_div_iff_mul_le (by positivity), one_mul]
    exact h₁
  have h₂ : d^2 < (m+1) * (128 * s^2) := by
    rw [a.num, familySize]
    have hmod := Nat.mod_lt (d^2) (show 0 < 128*s^2 by positivity)
    nlinarith [Nat.mod_add_div (d^2) (128*s^2)]
  nlinarith [Nat.mul_le_mul_right (128*s^2) (show m+1 ≤ 2*m by omega)]
theorem Incidence.Sizes.ms : 2*t*d ≤ m*s := by
  have := a.sp
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 256*s)
  calc
    _ = (512*t*s) * d := by ring
    _ ≤ d^2 := by rw [sq]; exact Nat.mul_le_mul_right _ a.sd
    _ ≤ _ := by convert a.ml using 1; ring
theorem Incidence.Sizes.mp : 0 < m := by
  have h := a.ms
  have := a.big
  have := a.dp
  by_contra! hm
  rw [show m = 0 by omega, zero_mul] at h
  exact (not_lt_of_ge h) (by positivity)
theorem Incidence.Sizes.me : (m:ℝ) ≤ E (4*t) := by
  calc
    _ ≤ (d:ℝ)^2 := by exact_mod_cast a.md
    _ = _ := by rw [a.de, epow]; push_cast; ring_nf
theorem Incidence.Sizes.mu' : (m:ℝ)*((s:ℝ)/d)^2 ≤ 1/128 := by
  have := a.dp
  have h : (m:ℝ) * (128 * (s:ℝ)^2) ≤ (d:ℝ)^2 := by exact_mod_cast a.mu
  field_simp
  linarith
end

end
end MordellWaring
