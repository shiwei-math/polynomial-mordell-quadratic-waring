import MordellWaring.Record
import MordellWaring.Parameters

/-! A budget for every attempted prefix. We compare integer powers instead
of summing real logarithms, using the full product of the record losses. -/
open Matrix Finset
namespace MordellWaring
noncomputable section

private theorem choose_radix {B : ℕ} {m q : ℝ} (hm : 0 < m) (hq : 0 < q)
    (h1 : m*q ≤ 1) (h2 : B = 2 ∨ m * (B:ℝ)^2 * q ≤ 1) :
    ∃ b : ℕ, B ≤ b ∧ m * ((b:ℝ)^2 + 1) * q ≤ 5 ∧ 1 ≤ 4*m*q*(b:ℝ)^2 := by
  let R := 1 / (m*q)
  let u := Real.sqrt R
  let b := max 2 ⌊u⌋₊
  have hp : 0 < m*q := mul_pos hm hq
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have he : u^2 = R := Real.sq_sqrt (by unfold R; positivity)
  have hb : 2 ≤ b := le_max_left _ _
  have hf : ⌊u⌋₊ ≤ b := le_max_right _ _
  refine ⟨b,?_,?_,?_⟩
  · rcases h2 with h|h
    · exact h ▸ hb
    · refine le_trans (Nat.le_floor (Real.le_sqrt_of_sq_le ?_)) hf
      unfold R
      rw [le_div_iff₀ hp]
      linarith
  · have hl : (b:ℝ)^2 * (m*q) ≤ 4 := by
      rcases le_total ⌊u⌋₊ 2 with h|h
      · simp only [b,max_eq_left h,Nat.cast_ofNat]; linarith
      · have hs : (b:ℝ)^2 ≤ R := by
          rw [← he, sq_le_sq₀ (by positivity) hu]
          simpa only [b,max_eq_right h] using Nat.floor_le hu
        have hx := (le_div_iff₀ hp).mp hs
        linarith
    linarith
  · have hl : R ≤ (2*b)^2 := by
      rw [← he, sq_le_sq₀ hu (by positivity)]
      have hfb : (⌊u⌋₊:ℝ) ≤ b := by exact_mod_cast hf
      have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
      linarith [Nat.lt_floor_add_one u]
    have hr := (div_le_iff₀ hp).mp hl
    linarith

def places (b : ℕ) (z : ℝ) := 1 + Nat.log (b^2) ⌊1/z⌋₊

theorem places_le {p b : ℕ} {x : ℝ} (hx : 0 < x) (hp : x * p ≤ 1) :
    1 + Nat.log (b^2) p ≤ places b x := by
  have h : p ≤ ⌊1/x⌋₊ := Nat.le_floor ((le_div_iff₀ hx).mpr (by rwa [mul_comm]))
  exact Nat.add_le_add_left (Nat.log_mono_right h) 1

private theorem places_pow {B b : ℕ} {m x q : ℝ} (hB : 2 ≤ B) (hBb : B ≤ b)
    (hm : 1 ≤ m) (hx : 0 < x) (hxq : x ≤ q) (hR : 1 ≤ 4*m*q*(b:ℝ)^2) :
    ((B:ℝ)^2)^(places b x) ≤ (((B:ℝ)^2)^2 * (4*m)) * (q/x) := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hb' : (B : ℝ) ≤ b := by exact_mod_cast hBb
  have hb : 0 < (b:ℝ) := by linarith
  have hq := lt_of_lt_of_le hx hxq
  rw [← mul_div_assoc, le_div_iff₀ hx, places]
  cases hl : Nat.log (b^2) ⌊1/x⌋₊ with
  | zero =>
    have hle : 1 ≤ (B:ℝ)^2 * (4*m) := one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
    have hw := mul_le_mul_of_nonneg_left (hxq.trans (le_mul_of_one_le_left hq.le hle))
      (sq_nonneg (B:ℝ))
    simp only [add_zero,pow_one]
    linarith
  | succ k =>
    have hne : ⌊1/x⌋₊ ≠ 0 := by intro h; rw [h] at hl; simp at hl
    have hp : ((b:ℝ)^2)^(k+1) ≤ 1/x := by
      have hh := Nat.pow_log_le_self (b^2) hne
      rw [hl] at hh
      exact le_trans (by exact_mod_cast hh : ((b:ℝ)^2)^(k+1) ≤ ↑⌊1/x⌋₊)
        (Nat.floor_le (by positivity))
    rw [pow_succ, le_div_iff₀ hx] at hp
    have hk : ((B:ℝ)^2)^k * x ≤ 4*m*q := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hb)
      have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _)
        ((sq_le_sq₀ (by positivity) hb.le).mpr hb') k) (mul_nonneg (sq_nonneg (b:ℝ)) hx.le)
      linarith
    rw [show 1 + k.succ = 2+k by omega, pow_add]
    linarith [mul_le_mul_of_nonneg_left hk (sq_nonneg ((B:ℝ)^2))]

variable {d : ℕ} {V : Mat d d ℝ}

private theorem total_places {m B t : ℕ} (hm : 1 ≤ m) (hB : 2 ≤ B)
    (ht : 4*m*d ≤ (B^2)^t) (h : Reduced V) (b : Fin d → ℕ)
    (hb : ∀ i, B ≤ b i)
    (hR : ∀ i, 1 ≤ 4 * (m:ℝ) * record V i * (b i:ℝ)^2) :
    (∑ i, places (b i) (z V i)) ≤ (2+t)*d := by
  let u : ℝ := (B:ℝ)^2
  let c := u^2 * (4*(m:ℝ))
  have hu : 1 < u := by
    have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
    unfold u; nlinarith
  have hc : 0 ≤ c := by unfold c; positivity
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ht' : 4 * (m:ℝ) * d ≤ u^t := by unfold u; exact_mod_cast ht
  apply (pow_le_pow_iff_right₀ hu).mp
  rw [← prod_pow_eq_pow_sum, pow_mul]
  calc
    _ ≤ ∏ i, c * (record V i / z V i) := by
      apply prod_le_prod₀ (fun _ _ => pow_nonneg (zero_lt_one.trans hu).le _)
      exact fun i _ => places_pow hB (hb i) hm' (h.z_pos i) (z_le_record V le_rfl) (hR i)
    _ = c^d * ∏ i, record V i / z V i := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ ≤ c^d * (d:ℝ)^d := mul_le_mul_of_nonneg_left h.record_bound (pow_nonneg hc _)
    _ ≤ _ := by
      rw [← mul_pow, pow_add]
      apply pow_le_pow_left₀ (by positivity)
      unfold c
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ht' (sq_nonneg _)

/-- Each pivot receives a radix in advance. Its charge is an upper bound for
every admissible pivot value, independent of the preceding rounding decisions. -/
theorem radix_budget (hd : 1 ≤ d) (a : Mode) (h : Reduced V)
    (hT : ∀ i, (T d a : ℝ) * z V i ≤ 1) :
    ∃ b : Fin d → ℕ, (∀ i, 2 ≤ b i) ∧
      (∀ i j, j ≤ i → (M d a : ℝ) * ((b i:ℝ)^2 + 1) * z V j ≤ 5) ∧
      (∑ i, 5 * places (b i) (z V i)) ≤ H d a := by
  obtain ⟨B,t,hB,ht,hH,hM,hbase⟩ := mode_parameters hd a
  have hm : 0 < (M d a : ℝ) := by exact_mod_cast M_pos hd a
  have hq (i : Fin d) : (T d a : ℝ) * record V i ≤ 1 := by
    obtain ⟨j,_,hj⟩ := record_eq V i
    rw [hj]; exact hT j
  have hb (i : Fin d) : ∃ b : ℕ, B ≤ b ∧
      (M d a : ℝ) * ((b:ℝ)^2 + 1) * record V i ≤ 5 ∧
      1 ≤ 4*(M d a : ℝ)*record V i*(b:ℝ)^2 := by
    refine choose_radix hm (h.rec_pos i) (le_trans ?_ (hq i)) ?_
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (h.rec_pos i).le
    · rcases hbase with hb'|hb'
      · exact Or.inl hb'
      · exact Or.inr (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb')
          (h.rec_pos i).le) (hq i))
  choose b hb' hh hr using hb
  refine ⟨b,fun i => hB.trans (hb' i),?_,?_⟩
  · intro i j hj
    exact le_trans (mul_le_mul_of_nonneg_left (z_le_record V hj) (by positivity)) (hh i)
  · rw [← Finset.mul_sum]
    have hp := total_places (M_pos hd a) hB ht h b hb' hr
    exact (Nat.mul_le_mul_left 5 hp).trans (by rwa [← mul_assoc])

end
end MordellWaring
