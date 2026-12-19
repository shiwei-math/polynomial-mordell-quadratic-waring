import MordellWaring.IncidenceSizes

/-! Uniform finite averages, including the product with one fixed coordinate. -/
open Finset
open scoped Classical
namespace MordellWaring
open Incidence
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]

def Incidence.I (P : Prop) : ℝ := if P then 1 else 0
theorem Incidence.ipos (P : Prop) : 0 ≤ I P := by unfold I; split <;> norm_num
theorem Incidence.it {P : Prop} (h : P) : I P = 1 := ite_eq_left h
theorem Incidence.iff0 {P : Prop} (h : ¬ P) : I P = 0 := ite_eq_right h
theorem Incidence.iSum {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (∑ x ∈ s, I (p x)) = ((s.filter p).card : ℝ) := by
  rw [← sum_boole]
  apply sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [I,h]

def Incidence.avg (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α
theorem Incidence.mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)
theorem Incidence.avg_sum {ι : Type} (s : Finset ι) (f : ι → α → ℝ) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  unfold avg; rw [sum_comm, sum_div]
theorem Incidence.avg_add (f g : α → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by unfold avg; rw [sum_add_distrib, add_div]
theorem Incidence.avg_const [Nonempty α] (b : ℝ) : avg (fun _ : α => b) = b := by
  have : 0 < Fintype.card α := Fintype.card_pos
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  field_simp
theorem Incidence.avg_mul (b : ℝ) (f : α → ℝ) :
    avg (fun x => b * f x) = b * avg f := by unfold avg; rw [← mul_sum, mul_div_assoc]
theorem Incidence.avg_eq (p : α → Prop) :
    avg (fun x => I (p x)) = (Fintype.card {x // p x} : ℝ) / Fintype.card α := by
  rw [avg, iSum, Fintype.card_subtype]
theorem Incidence.avg_point (a : α) : avg (fun x => I (x = a)) = 1 / Fintype.card α := by
  simp [avg, I]
theorem Incidence.avg_prod [DecidableEq β] (f : β → α → ℝ) :
    avg (fun X : β → α => ∏ i, f i (X i)) = ∏ i, avg (f i) := by
  rw [avg, ← Fintype.prod_sum, Fintype.card_fun, Nat.cast_pow]
  simp only [avg, prod_div_distrib, prod_const, card_univ]

variable {m : ℕ}
theorem Incidence.avg_indep (w : α → ℝ) :
    avg (fun X : Fin m → α => ∏ j, w (X j)) = avg w ^ m := by
  rw [avg_prod (fun _ => w), prod_const, card_univ, Fintype.card_fin]

/-- No restriction on the other coordinates is imposed by this identity. -/
theorem Incidence.avg_fixed (i : Fin m) (x : α) (w : Fin m → α → ℝ) :
    avg (fun X : Fin m → α => I (X i = x) * ∏ j ∈ univ.erase i, w j (X j)) =
      (1 / Fintype.card α) * ∏ j ∈ univ.erase i, avg (w j) := by
  let f (j : Fin m) (y : α) := if j = i then I (y = x) else w j y
  have e (X : Fin m → α) : I (X i = x) * ∏ j ∈ univ.erase i, w j (X j) =
      ∏ j, f j (X j) := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp [f]
    · exact prod_congr rfl fun j hj => by simp [f, (mem_erase.mp hj).1]
  simp_rw [e]
  rw [avg_prod, ← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [f, avg_point]
  · exact prod_congr rfl fun j hj => by simp [f, (mem_erase.mp hj).1]

theorem Incidence.union_bound {ι : Type} (s : Finset ι) (p : ι → α → Prop)
    (q : α → Prop) (h : ∀ x, q x → ∃ i ∈ s, p i x) :
    avg (fun x => I (q x)) ≤ ∑ i ∈ s, avg (fun x => I (p i x)) := by
  rw [← avg_sum s (fun i x => I (p i x))]
  apply mono
  intro x
  by_cases hx : q x
  · obtain ⟨i,hi,he⟩ := h x hx
    rw [it hx, ← it he]
    exact single_le_sum (f := fun i => I (p i x)) (fun _ _ => ipos _) hi
  · rw [iff0 hx]
    exact sum_nonneg fun _ _ => ipos _

variable {d s r : ℕ}
theorem Incidence.block_card (d s : ℕ) : Fintype.card (Block d s) = d.choose s := by
  simp [Block, Fintype.card_finset_len]

theorem Incidence.inhabited (hs : s ≤ d) : Nonempty (Block d s) :=
  Fintype.card_pos_iff.mp (by rw [block_card]; exact Nat.choose_pos hs)

private theorem Incidence.ratio_step (d s : ℕ) (hd : 0 < d) (hs : 0 < s) :
    d * (d-1).choose (s-1) = d.choose s * s := by
  simpa [Nat.sub_add_cancel hd, Nat.sub_add_cancel hs] using
    Nat.add_one_mul_choose_eq (d-1) (s-1)

theorem Incidence.ratio (hs : s ≤ d) (hr : r ≤ s) :
    (d-r).choose (s-r) * d^r ≤ d.choose s * s^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := ih (by omega)
    have hv := ratio_step (d-r) (s-r) (by omega) (by omega)
    have hu : (s-r)*d ≤ (d-r)*s := by
      rw [Nat.sub_mul, Nat.sub_mul, mul_comm s]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left r hs) _
    apply Nat.le_of_mul_le_mul_left _ (show 0 < d-r by omega)
    rw [← Nat.sub_sub, ← Nat.sub_sub]
    calc
      _ = ((d-r) * (d-r-1).choose (s-r-1)) * d^r * d := by ring
      _ = ((d-r).choose (s-r) * d^r) * ((s-r)*d) := by rw [hv]; ring
      _ ≤ (d.choose s * s^r) * ((d-r)*s) := Nat.mul_le_mul h hu
      _ = _ := by ring

theorem Incidence.choose_lower (hs : s ≤ d) (hp : 0 < s) :
    ((d:ℝ)/s)^s ≤ d.choose s := by
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast (show d^s ≤ d.choose s * s^s by simpa using ratio hs (le_refl s))

theorem Incidence.contain (hs : s ≤ d) (hd : 0 < d) (R : Finset (Fin d)) (hr : R.card ≤ s) :
    avg (fun X : Block d s => I (R ⊆ X.val)) ≤ ((s:ℝ)/d)^R.card := by
  have hc : 0 < d.choose s := Nat.choose_pos hs
  have ha : (∑ X : Block d s, I (R ⊆ X.val)) =
      (((d-R.card).choose (s-R.card) : ℕ) : ℝ) := by
    rw [← sum_subtype (univ.powersetCard s) (p := fun X : Finset (Fin d) => X.card = s)
      (by simp) (fun X => I (R ⊆ X)), iSum,
      card_filter_powersetCard_subset R univ s (subset_univ _) hr, card_univ, Fintype.card_fin]
  rw [avg, ha, block_card, div_pow, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (↑(d.choose s):ℝ)]
  exact_mod_cast ratio hs hr

end
end MordellWaring
