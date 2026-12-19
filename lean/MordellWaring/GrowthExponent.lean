import MordellWaring.LowerBound
import MordellWaring.ParameterFormulas

/-! Squeeze the logarithmic quotient. The correction terms vanish by log x = o(x). -/
open Filter Real
open scoped Topology
namespace MordellWaring
noncomputable section

theorem gZ_nat_upper_bound (d : ℕ) : gZ_nat d ≤ bound d := by
  have h := gZ_bound d
  rw [gZ_coe] at h
  exact WithTop.coe_le_coe.mp h

private theorem upper_real (d : ℕ) (hd : 2 ≤ d) :
    (gZ_nat d:ℝ) ≤ 12288 * (d:ℝ)^2 * logb 2 d := by
  have hx : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hy : (1:ℝ) ≤ logb 2 d := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
    exact hx
  have he : logb 2 (2*(d:ℝ)) = 1 + logb 2 d := by
    rw [Real.logb_mul (by norm_num) (by linarith)]
    have hp : 0 < log 2 := Real.log_pos (by norm_num)
    simp [Real.logb, hp.ne']
  have hL : (L d:ℝ) ≤ 3*logb 2 d := by
    rw [L_ceiling]
    apply le_trans (Nat.ceil_lt_add_one (by rw [he]; linarith)).le
    linarith
  apply (Nat.cast_le.mpr (gZ_nat_upper_bound d)).trans
  unfold bound
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_left hL (by positivity))
  exact le_of_eq (by ring)

private theorem little_log :
    Tendsto (fun d : ℕ => log (logb 2 d) / log d) atTop (𝓝 0) := by
  have ht : Tendsto (fun d : ℕ => log d) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).sub
    (ht.const_div_atTop (log (log 2)))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with d hd
  change log (log d) / log d - log (log 2) / log d = _
  rw [Real.logb, Real.log_div hd.ne' (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne', sub_div]

theorem growth_exponent :
  Tendsto (fun d : ℕ => Real.log (gZ_nat d : ℝ) / Real.log (d : ℝ)) atTop (𝓝 2) := by
  have ht : Tendsto (fun d : ℕ => log d) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := (2:ℝ))).sub
    ((ht.const_div_atTop (log 12845056)).add (little_log.const_mul 2))
  have hu := ((ht.const_div_atTop (log 12288)).add
    (tendsto_const_nhds (x := (2:ℝ)))).add little_log
  norm_num only [mul_zero, add_zero, sub_zero, zero_add] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop (4^1024:ℕ), eventually_ge_atTop (2:ℕ)] with d hd h₂
    have hx : (1:ℝ) < d := by exact_mod_cast (show 1 < d from h₂)
    have hp := Real.log_pos hx
    have hb := Real.logb_pos (by norm_num : (1:ℝ) < 2) hx
    have h := Real.log_le_log (by unfold lowerRate; positivity) (gZ_nat_lower_bound d hd).le
    apply le_trans _ (div_le_div_of_nonneg_right h hp.le)
    rw [lowerRate, log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    exact le_of_eq (by field_simp)
  · filter_upwards [eventually_ge_atTop (4^1024:ℕ), eventually_ge_atTop (2:ℕ)] with d hd h₂
    have hx : (1:ℝ) < d := by exact_mod_cast (show 1 < d from h₂)
    have hp := Real.log_pos hx
    have hb := Real.logb_pos (by norm_num : (1:ℝ) < 2) hx
    have hg : 0 < (gZ_nat d:ℝ) :=
      lt_trans (by unfold lowerRate; positivity) (gZ_nat_lower_bound d hd)
    apply le_trans (div_le_div_of_nonneg_right (Real.log_le_log hg (upper_real d h₂)) hp.le)
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow]
    push_cast
    exact le_of_eq (by field_simp)

end
end MordellWaring
