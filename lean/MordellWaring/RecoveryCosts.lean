import MordellWaring.FiniteMarkov

/-! Count the candidates near one draw by deletions and insertions. -/
open Finset
open scoped Classical
namespace MordellWaring
open Incidence
noncomputable section

variable {t d s m : ℕ}

def Incidence.near (x : Block d s) (b : ℕ) :=
  univ.filter (fun S : Block d s => s - overlap S x = b)

theorem Incidence.near_card (x : Block d s) (b : ℕ) : (near x b).card ≤ (s*d)^b := by
  let C := (x.val.powersetCard b) ×ˢ ((univ : V d).powersetCard b)
  have h : (near x b).image Subtype.val ⊆ C.image (fun p => (x.val \ p.1) ∪ p.2) := by
    intro S hS
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hS
    have hy := (mem_filter.mp hY).2
    refine mem_image.mpr ⟨(x.val \ Y.val, Y.val \ x.val), mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨sdiff_subset,?_⟩, mem_powersetCard.mpr ⟨subset_univ _,?_⟩⟩,?_⟩
    · rw [card_sdiff, x.property]; exact hy
    · rw [card_sdiff, Y.property, inter_comm]; exact hy
    · ext u
      simp only [mem_union, mem_sdiff]
      tauto
  rw [← card_image_of_injective (near x b) Subtype.val_injective]
  apply ((card_le_card h).trans card_image_le).trans
  unfold C
  rw [card_product, card_powersetCard, card_powersetCard, x.property,
    card_univ, Fintype.card_fin, mul_pow]
  exact Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)

def Incidence.widths (s : ℕ) := (Icc 1 s).filter (fun b => 2*b < s)
def Incidence.flagged (b : ℕ) (i : Fin m) (X : Draws d s m) : Prop :=
  ∃ S ∈ near (X i) b, (cross S (X i)).pass (univ.erase i) X
def Incidence.largeEvent (X : Draws d s m) := ∃ b ∈ widths s, ∃ i, flagged b i X
def Incidence.smallEvent (X : Draws d s m) := ∃ S : Block d s, (full S).pass univ X

theorem Incidence.cross_card {x S : Block d s} {b : ℕ} (h : S ∈ near x b) :
    (cross S x).F.card = (s-b)*b := by
  have e := (mem_filter.mp h).2
  change s - (S.val ∩ x.val).card = b at e
  have hv : (S.val ∩ x.val).card ≤ s := (card_le_card inter_subset_left).trans_eq S.property
  change (edges _ _).card = _
  rw [edges_card (disjoint_sdiff_self_right.mono_left inter_subset_right), card_sdiff,
    S.property, inter_comm x.val, e, show s-b = (S.val ∩ x.val).card by omega]

theorem Incidence.boxes {ι α : Type} [Fintype α] {p : ι → α → Prop} {s : Finset ι}
    {q : α → Prop} (h : ∀ x, q x → ∃ i ∈ s, p i x)
    (c : ℝ) (hc : ∀ i ∈ s, avg (fun x => I (p i x)) ≤ c) :
    avg (fun x => I (q x)) ≤ s.card * c := by
  apply (union_bound s p q h).trans
  simpa using (sum_le_sum hc)

theorem Incidence.flag_bound (a : Sizes t d s m) (b : ℕ) (i : Fin m) :
    avg (fun X : Draws d s m => I (flagged b i X)) ≤
      ((s:ℝ)*d)^b * errorRate ((s-b)*b) := by
  let _ := inhabited a.sub
  have hp : 0 < Fintype.card (Block d s) := Fintype.card_pos
  let q (x : Block d s) (X : Draws d s m) :=
    ∃ S ∈ near x b, X i = x ∧ (cross S x).pass (univ.erase i) X
  have h (X : Draws d s m) (hX : flagged b i X) : ∃ x ∈ univ, q x X := by
    obtain ⟨S,hS,he⟩ := hX
    exact ⟨_,mem_univ _, S,hS,rfl,he⟩
  let N := Fintype.card (Block d s)
  let c := (1:ℝ)/N * errorRate ((s-b)*b)
  have hc : 0 ≤ c := mul_nonneg (by positivity) (epos _).le
  refine le_trans (boxes (p := q) h (((s:ℝ)*d)^b * c) ?_) ?_
  · intro x _
    refine le_trans (boxes (s := near x b)
      (p := fun S X => X i = x ∧ (cross S x).pass (univ.erase i) X)
      (fun _ hx => hx) c ?_) ?_
    · intro S hS
      simpa only [cross_card hS] using (cross S x).fixed_draw a i x
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast near_card x b) hc
  · rw [card_univ]
    unfold c N
    exact le_of_eq (by field_simp)

theorem Incidence.large_bound (a : Sizes t d s m) :
    avg (fun X : Draws d s m => I (largeEvent X)) ≤ 1/8 := by
  refine le_trans (boxes (s := widths s) (p := fun b X => ∃ i, flagged b i X)
    (fun _ hx => hx) (E (-(t:ℝ)/2)) ?_) ?_
  · intro b hb
    obtain ⟨h,h'⟩ := mem_filter.mp hb
    refine le_trans (boxes (s := univ) (p := flagged b)
      (fun X hx => by obtain ⟨i,hi⟩ := hx; exact ⟨i,mem_univ _,hi⟩)
      _ (fun i _ => flag_bound a b i)) ?_
    rw [card_univ, Fintype.card_fin]
    exact a.cross_cost (mem_Icc.mp h).1 h'
  · apply le_trans _ a.crosses
    apply mul_le_mul_of_nonneg_right _ (epos _).le
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans (by simp))

theorem Incidence.small_bound (a : Sizes t d s m) :
    avg (fun X : Draws d s m => I (smallEvent X)) ≤ 1/8 := by
  refine le_trans (boxes (s := univ) (p := fun S X => (full S).pass univ X)
    (fun X hx => by obtain ⟨S,hS⟩ := hx; exact ⟨S,mem_univ _,hS⟩)
    (errorRate (s.choose 2)) ?_) ?_
  · intro S _
    have h : (full S).F.card = s.choose 2 := by simp [full, S.property]
    rw [← h]
    exact (full S).all_draws a
  · rw [card_univ, block_card]
    exact a.all_cost

theorem Incidence.repeat_bound (a : Sizes t d s m) :
    avg (fun X : Draws d s m => I (¬ Function.Injective X)) ≤ 1/8 := by
  refine le_trans (boxes (s := univ) (p := fun ij : Fin m × Fin m =>
    fun X => ij.1 ≠ ij.2 ∧ X ij.1 = X ij.2) ?_ _
    (fun ij _ => repeated_pair a ij.1 ij.2)) ?_
  · intro X hx
    unfold Function.Injective at hx
    push Not at hx
    obtain ⟨i,j,h,hn⟩ := hx
    exact ⟨(i,j),mem_univ _,hn,h⟩
  · rw [card_univ, Fintype.card_prod, Fintype.card_fin, block_card, Nat.cast_mul,
      ← sq, ← mul_div_assoc, mul_one]
    exact a.repeat_cost

end
end MordellWaring
