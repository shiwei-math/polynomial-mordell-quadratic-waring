import MordellWaring.CubeBound
import MordellWaring.Coordinates

/-! Partition the diagonal into the fibers of its running maximum.
On each such interval a projected shortest vector gives the cube estimate. -/
open Matrix Finset
namespace MordellWaring
noncomputable section

variable {n : ℕ} {V : Mat n n ℝ}

/-- Shortest choices after projecting away the earlier columns. -/
structure Reduced (V : Mat n n ℝ) : Prop where
  upper : ∀ i j, j < i → V i j = 0
  pos : ∀ i, 0 < V i i
  shortest : ∀ (i : Fin n) (x : Fin n → ℤ), (∃ j, i ≤ j ∧ x j ≠ 0) →
    (V i i)^2 ≤ ∑ k ∈ Ici i, ((V *ᵥ rv x) k)^2

def z (V : Mat n n ℝ) (i : Fin n) := (V i i)^2

def record (V : Mat n n ℝ) (i : Fin n) :=
  (Iic i).sup' ⟨i,mem_Iic.mpr le_rfl⟩ (z V)

theorem z_le_record (V : Mat n n ℝ) {i j : Fin n} (h : i ≤ j) :
    z V i ≤ record V j := le_sup' (z V) (mem_Iic.mpr h)

theorem record_mono (V : Mat n n ℝ) : Monotone (record V) :=
  fun _ _ h => sup'_mono _ (Iic_subset_Iic.mpr h) _

theorem record_eq (V : Mat n n ℝ) (i : Fin n) :
    ∃ j ≤ i, record V i = z V j := by
  obtain ⟨j,hj,he⟩ := exists_mem_eq_sup' (show (Iic i).Nonempty from ⟨i,mem_Iic.mpr le_rfl⟩) (z V)
  exact ⟨j, mem_Iic.mp hj, he⟩

theorem Reduced.z_pos (h : Reduced V) (i : Fin n) : 0 < z V i := pow_pos (h.pos i) _

theorem Reduced.rec_pos (h : Reduced V) (i : Fin n) : 0 < record V i :=
  lt_of_lt_of_le (h.z_pos i) (z_le_record V le_rfl)

/-- A consecutive set on which the running maximum is constant. -/
private def fiber (V : Mat n n ℝ) (a : ℝ) : Finset (Fin n) :=
  univ.filter fun i => record V i = a

private theorem mem_fiber {a : ℝ} {i : Fin n} : i ∈ fiber V a ↔ record V i = a := by
  simp [fiber]

private theorem first_fiber {a : ℝ} (hs : (fiber V a).Nonempty) :
    ∃ i, z V i = a ∧ record V i = a ∧ ∀ j ∈ fiber V a, i ≤ j := by
  let i := (fiber V a).min' hs
  have hi : record V i = a := mem_fiber.mp (min'_mem _ hs)
  obtain ⟨j,hj,hz⟩ := record_eq V i
  have he : record V j = a :=
    le_antisymm ((record_mono V hj).trans_eq hi) (hi.symm.trans hz ▸ z_le_record V le_rfl)
  have hji : i ≤ j := min'_le _ _ (mem_fiber.mpr he)
  exact ⟨i, by rw [le_antisymm hji hj, ← hz, hi], hi, fun _ h => min'_le _ _ h⟩

private theorem fiber_min (h : Reduced V) {a : ℝ} (hs : (fiber V a).Nonempty)
    (x : ↥(fiber V a) → ℤ) (hx : x ≠ 0) :
    a ≤ ∑ i, ((V.submatrix (fun u : ↥(fiber V a) => u.val)
      (fun u : ↥(fiber V a) => u.val) *ᵥ (fun j => (x j : ℝ))) i)^2 := by
  let S := fiber V a
  obtain ⟨i,hzi,hi,hfirst⟩ := first_fiber hs
  let y : Fin n → ℤ := fun j => if hj : j ∈ S then x ⟨j,hj⟩ else 0
  have hy : ∃ j, i ≤ j ∧ y j ≠ 0 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
    exact ⟨j,hfirst _ j.property,by simpa [y,S,j.property] using hj⟩
  have hm : a ≤ ∑ k ∈ Ici i, ((V *ᵥ rv y) k)^2 := hzi ▸ h.shortest i y hy
  have hsum : (∑ k ∈ S, ((V *ᵥ rv y) k)^2) = ∑ k ∈ Ici i, ((V *ᵥ rv y) k)^2 := by
    refine sum_subset (fun j hj => mem_Ici.mpr (hfirst _ hj)) ?_
    intro k hk hk'
    have hra : a < record V k := lt_of_le_of_ne
      (hi.symm.trans_le (record_mono V (mem_Ici.mp hk))) (Ne.symm (mt mem_fiber.mpr hk'))
    have hz' : (V *ᵥ rv y) k = 0 := by
      change (∑ j, V k j * rv y j) = 0
      apply sum_eq_zero
      intro j _
      by_cases hj : j ∈ S
      · have hl : j < k := lt_of_not_ge fun hh =>
          (not_lt_of_ge ((record_mono V hh).trans_eq (mem_fiber.mp hj))) hra
        rw [h.upper _ _ hl, zero_mul]
      · simp [y,hj]
    rw [hz',zero_pow (by decide : 2 ≠ 0)]
  rw [← hsum, ← sum_coe_sort] at hm
  refine hm.trans_eq ?_
  apply sum_congr rfl
  intro k _
  congr 1
  change (∑ j, V k.val j * rv y j) = ∑ j : ↥S, V k.val j.val * (x j : ℝ)
  rw [← sum_subset (s₁ := S) (subset_univ _) (by intro j _ hj; simp [y,hj]), ← sum_coe_sort]
  apply sum_congr rfl
  intro j _
  simp [y, j.property]

private theorem fiber_bound (h : Reduced V) {a : ℝ} (hs : (fiber V a).Nonempty) :
    (∏ i ∈ fiber V a, record V i / z V i) ≤ ∏ _ ∈ fiber V a, (n : ℝ) := by
  let S := fiber V a
  let W : Matrix (↥S) (↥S) ℝ := V.submatrix Subtype.val Subtype.val
  have hu : W.IsUpperTriangular := fun i j hji => h.upper i.val j.val hji
  have hp : IsUnit W := by
    rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular hu, isUnit_iff_ne_zero]
    exact (prod_pos fun i _ => h.pos i.val).ne'
  have hn : Nonempty (↥S) := nonempty_coe_sort.mpr hs
  obtain ⟨i,hi,_⟩ := first_fiber hs
  have ha : 0 < a := hi ▸ h.z_pos i
  have hh := cube_bound hp ha (fiber_min h hs)
  have hd : W.det ^ 2 = ∏ j ∈ S, z V j := by
    rw [det_of_isUpperTriangular hu, ← Finset.prod_pow, ← prod_coe_sort S (z V)]; rfl
  rw [hd, Fintype.card_coe] at hh
  have he : (∏ i ∈ fiber V a, record V i) = a ^ S.card :=
    (prod_congr rfl fun _ hi => mem_fiber.mp hi).trans (prod_const a)
  rw [prod_div_distrib, he, prod_const, div_le_iff₀ (prod_pos fun j _ => h.z_pos j)]
  refine hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _)
    (prod_nonneg fun j _ => (h.z_pos j).le))
  exact_mod_cast show S.card ≤ n by simpa using S.card_le_univ

/-- The product of the losses from replacing each z by the running maximum. -/
theorem Reduced.record_bound (h : Reduced V) :
    (∏ i, record V i / z V i) ≤ (n : ℝ)^n := by
  have hmap : ∀ i ∈ (univ : Finset (Fin n)), record V i ∈ univ.image (record V) :=
    fun _ hi => mem_image_of_mem _ hi
  have he : (∏ _ : Fin n, (n : ℝ)) = (n : ℝ)^n := by simp
  rw [← he, ← prod_fiberwise_of_maps_to hmap, ← prod_fiberwise_of_maps_to hmap (fun _ => (n : ℝ))]
  refine prod_le_prod₀ ?_ ?_
  · exact fun a _ => prod_nonneg fun i _ => div_nonneg (h.rec_pos i).le (h.z_pos i).le
  · intro a ha
    obtain ⟨i,_,hi⟩ := mem_image.mp ha
    exact fiber_bound h (a := a) ⟨i,mem_fiber.mpr hi⟩

end
end MordellWaring
