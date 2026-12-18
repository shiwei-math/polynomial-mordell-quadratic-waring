import MordellWaring.Quadratic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-! A sup-norm cube has the exact required volume. We use the open cube
at radius √(μ/n) and argue by contradiction, so no limiting step is needed. -/
open Matrix MeasureTheory
namespace MordellWaring
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem basis_columns {V : Matrix ι ι ℝ} (hV : IsUnit V) :
    ∃ b : Module.Basis ι ℝ (ι → ℝ), ∀ i, b i = V.col i := by
  let e := V.toLinearEquiv' hV.invertible
  refine ⟨(Pi.basisFun ℝ ι).map e,fun i => ?_⟩
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  exact mulVec_single_one V i

theorem cube_point {V : Matrix ι ι ℝ} (hV : IsUnit V) {r : ℝ}
    (hr : 0 < r) (hd : |V.det| < r ^ Fintype.card ι) :
    ∃ x : ι → ℤ, x ≠ 0 ∧ ∀ i, |(V *ᵥ (fun j => (x j : ℝ))) i| < r := by
  obtain ⟨b,hb⟩ := basis_columns hV
  have ht : Matrix.of (fun i => b i) = Vᵀ := by ext; simp [hb]
  have hf := ZSpan.isAddFundamentalDomain' b volume
  have hm : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (ι → ℝ) <
      volume (Metric.ball (0 : ι → ℝ) r) := by
    rw [ZSpan.volume_fundamentalDomain, ht, det_transpose, Module.finrank_pi,
      Real.volume_pi_ball _ hr, mul_pow, mul_comm (_ ^ _) (r ^ _),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
    have hx := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hd
    norm_num
    exact (ENNReal.mul_lt_mul_iff_left (by positivity) (by finiteness)).mpr hx
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    apply Set.Countable.to_subtype
    refine (Set.countable_range (fun c : ι → ℤ => ∑ i, c i • b i)).mono ?_
    intro y hy
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
  obtain ⟨w, hw, hw'⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hf
    (s := Metric.ball (0 : ι → ℝ) r) (by simp) (convex_ball _ _) hm
  have hh : (w : ι → ℝ) ∈ Submodule.span ℤ (Set.range b) := w.property
  obtain ⟨x,hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hh
  have hx' : V *ᵥ (fun j => (x j : ℝ)) = (w : ι → ℝ) := by
    rw [← hx]
    funext i
    simp [mulVec,dotProduct,Finset.sum_apply,hb,mul_comm]
  refine ⟨x,?_,fun i => ?_⟩
  · intro h
    subst x
    apply hw
    apply Subtype.ext
    simpa using hx.symm
  · rw [hx', ← Real.norm_eq_abs]
    rw [Metric.mem_ball, dist_zero_right] at hw'
    exact (norm_le_pi_norm _ _).trans_lt hw'

/-- Cube bound with the Gram determinant, all powers integral. -/
theorem cube_bound [Nonempty ι] {V : Matrix ι ι ℝ} (hV : IsUnit V)
    {μ : ℝ} (hμ : 0 < μ)
    (hmin : ∀ x : ι → ℤ, x ≠ 0 → μ ≤ ∑ i, (V.mulVec (fun j => (x j : ℝ)) i)^2) :
    μ ^ Fintype.card ι ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι * V.det ^ 2 := by
  let n := Fintype.card ι
  have hn : 0 < (n : ℝ) := by exact_mod_cast Fintype.card_pos
  let r := Real.sqrt (μ/n)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hμ hn)
  have hs : r^2 = μ/n := Real.sq_sqrt (div_pos hμ hn).le
  by_contra! hb
  have hd : |V.det| < r^n := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (pow_nonneg hr.le n), sq_abs, ← pow_mul, mul_comm n,
      pow_mul, hs, div_pow, lt_div_iff₀ (pow_pos hn n), mul_comm]
    exact hb
  obtain ⟨x,hx,ht⟩ := cube_point hV hr hd
  have he := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
    (f := fun i => (V.mulVec (fun j => (x j : ℝ)) i)^2) (g := fun _ => r^2)
    Finset.univ_nonempty (fun i _ => by
      simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg _) hr.le).mpr (ht i))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hs] at he
  change _ < (n : ℝ) * (μ/n) at he
  rw [mul_div_cancel₀ _ hn.ne'] at he
  exact (not_lt_of_ge (hmin x hx)) he

end
end MordellWaring
