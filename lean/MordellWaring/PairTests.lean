import MordellWaring.FiniteDraws

/-! The two tests and their deterministic covering implications. -/
open Finset
open scoped Classical
namespace MordellWaring
open Incidence
noncomputable section

variable {d s m : ℕ}
abbrev Incidence.V (d : ℕ) := Finset (Fin d)

def Incidence.hit (F : Finset (V d)) (Y : V d) := F.filter (· ⊆ Y)

structure Incidence.Test (S : Block d s) where
  F : Finset (V d)
  c : ℕ
  pairs : F ⊆ S.val.powersetCard 2
  growth : ∀ R ⊆ S.val, 3 ≤ R.card → R.card ≤ c →
    ((hit F R).card:ℝ) ≤ ((s:ℝ)/4+2)*(R.card-2:ℝ)

def Incidence.overlap (S X : Block d s) := (S.val ∩ X.val).card

theorem Incidence.hits_eq {S : Block d s} (T : Test S) (Y : V d) :
    hit T.F Y = hit T.F (S.val ∩ Y) := by
  ext R
  simp only [hit, mem_filter, subset_inter_iff]
  exact ⟨fun h => ⟨h.1,(mem_powersetCard.mp (T.pairs h.1)).1,h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩

theorem Incidence.hits_le {S : Block d s} (T : Test S) (X : Block d s) :
    (hit T.F X.val).card ≤ (overlap S X).choose 2 := by
  rw [hits_eq T, overlap, ← card_powersetCard]
  apply card_le_card
  intro U hu
  obtain ⟨h,h'⟩ := mem_filter.mp hu
  exact mem_powersetCard.mpr ⟨h',(mem_powersetCard.mp (T.pairs h)).2⟩

def Incidence.full (S : Block d s) : Test S where
  F := S.val.powersetCard 2
  c := s/2
  pairs := Subset.rfl
  growth R _ hr hc := by
    have he : (hit (S.val.powersetCard 2) R).card ≤ R.card.choose 2 := by
      rw [← card_powersetCard]
      apply card_le_card
      intro U h
      obtain ⟨hh,h'⟩ := mem_filter.mp h
      exact mem_powersetCard.mpr ⟨h',(mem_powersetCard.mp hh).2⟩
    have hv : R.card.choose 2 * 2 = R.card*(R.card-1) := by
      simpa [Nat.sub_add_cancel (show 1 ≤ R.card by omega)] using
        (Nat.add_one_mul_choose_eq (R.card-1) 1).symm
    have hu : (R.card.choose 2:ℝ)*2 = (R.card:ℝ)*(R.card-1:ℝ) := by
      have h := congrArg (fun n : ℕ => (n:ℝ)) hv
      push_cast [Nat.cast_sub (by omega : 1 ≤ R.card)] at h
      exact h
    have hv' : 2*(R.card:ℝ) ≤ s := by exact_mod_cast (show 2*R.card ≤ s by omega)
    have hr' : (3:ℝ) ≤ R.card := by exact_mod_cast hr
    apply le_trans (Nat.cast_le.mpr he)
    nlinarith only [hu, hr', mul_nonneg (sub_nonneg.mpr hv')
      (show (0:ℝ) ≤ R.card-2 by linarith)]

def Incidence.edges (A B : V d) := (A ×ˢ B).image (fun p => {p.1, p.2} : _ → V d)

theorem Incidence.edges_card {A B : V d} (h : Disjoint A B) :
    (edges A B).card = A.card * B.card := by
  rw [edges, card_image_of_injOn, card_product]
  rintro ⟨u,v⟩ hu ⟨w,z⟩ hw he
  obtain ⟨hu,hv⟩ := mem_product.mp hu
  obtain ⟨hw,hz⟩ := mem_product.mp hw
  change ({u,v} : V d) = {w,z} at he
  have huv : u ∈ ({w,z} : V d) := he ▸ (by simp : u ∈ ({u,v} : V d))
  have hvw : v ∈ ({w,z} : V d) := he ▸ (by simp : v ∈ ({u,v} : V d))
  simp only [mem_insert, mem_singleton] at huv hvw
  have h₁ : u ≠ z := fun e => disjoint_left.mp h hu (e.symm ▸ hz)
  have h₂ : v ≠ w := fun e => disjoint_left.mp h hw (e ▸ hv)
  exact Prod.ext (huv.resolve_right h₁) (hvw.resolve_left h₂)

def Incidence.cross (S x : Block d s) : Test S where
  F := edges (S.val ∩ x.val) (S.val \ x.val)
  c := overlap S x
  pairs := by
    intro U hu
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hu
    simp only [mem_product, mem_inter, mem_sdiff] at h
    have hn : u ≠ v := fun e => h.2.2 (e ▸ h.1.2)
    exact mem_powersetCard.mpr ⟨insert_subset h.1.1 (singleton_subset_iff.mpr h.2.1), by simp [hn]⟩
  growth R hR hr _ := by
    have h : hit (edges (S.val ∩ x.val) (S.val \ x.val)) R ⊆
        edges (R ∩ x.val) (R \ x.val) := by
      intro U hu
      obtain ⟨he,hU⟩ := mem_filter.mp hu
      obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp he
      simp only [mem_product, mem_inter, mem_sdiff] at h
      exact mem_image.mpr ⟨(u,v), mem_product.mpr ⟨mem_inter.mpr ⟨hU (by simp),h.1.2⟩,
        mem_sdiff.mpr ⟨hU (by simp),h.2.2⟩⟩, rfl⟩
    apply le_trans (Nat.cast_le.mpr (card_le_card h))
    rw [edges_card (disjoint_sdiff_self_right.mono_left inter_subset_right), Nat.cast_mul]
    have hh : ((R ∩ x.val).card:ℝ) + (R \ x.val).card = R.card := by
      exact_mod_cast card_inter_add_card_sdiff R x.val
    have hs : (R.card:ℝ) ≤ s := by
      exact_mod_cast (card_le_card hR).trans_eq S.property
    have h₁ : (3:ℝ) ≤ R.card := by exact_mod_cast hr
    have h₂ : 4*((R ∩ x.val).card:ℝ)*(R \ x.val).card ≤ (R.card:ℝ)^2 := by
      rw [← hh]; nlinarith only [sq_nonneg (((R ∩ x.val).card:ℝ)-(R \ x.val).card)]
    nlinarith only [h₂, h₁, mul_nonneg (sub_nonneg.mpr hs)
      (show (0:ℝ) ≤ R.card-2 by linarith)]

section
open Incidence.Test
variable {S : Block d s} (T : Test S)
def Incidence.Test.Z (X : Block d s) :=
  if overlap S X ≤ T.c then (hit T.F X.val).card else 0

theorem Incidence.Test.covers (X : Draws d s m) (h : Clique X S) (J : Finset (Fin m))
    (hc : ∀ j ∈ J, overlap S (X j) ≤ T.c)
    (ho : ∀ j, j ∉ J → ∀ U ∈ T.F, ¬ U ⊆ (X j).val) :
    T.F.card ≤ ∑ j ∈ J, T.Z (X j) := by
  have hsub : T.F ⊆ J.biUnion (fun j => hit T.F (X j).val) := by
    intro U hu
    obtain ⟨hS,h2⟩ := mem_powersetCard.mp (T.pairs hu)
    obtain ⟨u,v,hn,rfl⟩ := card_eq_two.mp h2
    obtain ⟨i,hi,hj⟩ := h u (hS (by simp)) v (hS (by simp)) hn
    have hU : ({u,v} : V d) ⊆ (X i).val := insert_subset hi (singleton_subset_iff.mpr hj)
    exact mem_biUnion.mpr ⟨i, Classical.byContradiction fun hn => ho i hn _ hu hU, mem_filter.mpr ⟨hu,hU⟩⟩
  apply (card_le_card hsub).trans
  refine card_biUnion_le.trans (le_of_eq (sum_congr rfl ?_))
  intro j hj
  simp [Z, hc j hj]

end

end
end MordellWaring
