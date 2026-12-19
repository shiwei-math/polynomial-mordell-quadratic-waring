import MordellWaring.RecoveryCosts

/-! Every extra clique forces one of the tests. Maximality enters here only. -/
open Finset
open scoped Classical
namespace MordellWaring
open Incidence
noncomputable section

variable {t d s m : ℕ}

theorem Incidence.extra {X : Draws d s m} {S : Block d s}
    (h : Clique X S) (he : ¬ ∃ i, X i = S) : smallEvent X ∨ largeEvent X := by
  by_cases ha : ∀ j, overlap S (X j) ≤ s/2
  · exact Or.inl ⟨S, (full S).covers X h univ (fun j _ => ha j)
      (fun j hj => (hj (mem_univ j)).elim)⟩
  right
  push Not at ha
  obtain ⟨k,hk⟩ := ha
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => overlap S (X j)) ⟨k,mem_univ _⟩
  have hu : overlap S (X i) < s := by
    by_contra! hx
    have e : S.val ∩ (X i).val = S.val :=
      eq_of_subset_of_card_le inter_subset_left (S.property.trans_le hx)
    have e' : S.val ⊆ (X i).val := e ▸ (inter_subset_right : S.val ∩ (X i).val ⊆ (X i).val)
    exact he ⟨i, Subtype.ext (eq_of_subset_of_card_le e'
      ((X i).property.trans_le S.property.ge)).symm⟩
  have hl : s/2 < overlap S (X i) := lt_of_lt_of_le hk (hi k (mem_univ _))
  refine ⟨s-overlap S (X i),mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩,
    i,S,mem_filter.mpr ⟨mem_univ _,rfl⟩,?_⟩
  apply (cross S (X i)).covers X h _ (fun j _ => hi j (mem_univ _))
  intro j hj U hU hsub
  have hj' : j = i := by simpa using hj
  subst j
  obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp hU
  exact (mem_sdiff.mp (mem_product.mp hp).2).2 (hsub (by simp))

theorem Incidence.recovery (a : Sizes t d s m) :
    Fintype.card (Draws d s m) < 2 * Fintype.card {X : Draws d s m // Good X} := by
  let _ := inhabited a.sub
  have h (X : Draws d s m) : (1:ℝ) ≤
      I (Good X) + I (¬ Function.Injective X) + I (smallEvent X) + I (largeEvent X) := by
    have h₁ := ipos (smallEvent X)
    have h₂ := ipos (largeEvent X)
    have h₃ := ipos (Good X)
    have h₄ := ipos (¬ Function.Injective X)
    by_cases hi : Function.Injective X
    · by_cases hg : Good X
      · rw [it hg]; linarith
      · have hbad : ¬ ∀ S, Clique X S → ∃ i, X i = S := fun he => hg ⟨hi,he⟩
        push Not at hbad
        obtain ⟨S,hS,he⟩ := hbad
        rcases extra hS (not_exists.mpr he) with hl|hl <;> rw [it hl] <;> linarith
    · rw [it hi]; linarith
  have hh := mono h
  rw [avg_const, avg_add, avg_add, avg_add] at hh
  have hp : (1:ℝ)/2 < avg (fun X : Draws d s m => I (Good X)) := by
    linarith only [hh, repeat_bound a, small_bound a, large_bound a]
  have hn : 0 < Fintype.card (Draws d s m) := Fintype.card_pos
  rw [avg_eq, div_lt_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm] at hp
  exact_mod_cast hp

end
end MordellWaring

namespace MordellWaring
theorem pair_recovery :
  ∀ (t : ℕ), 1024 ≤ t →
    let d := 4 ^ t
    let s := 7 * t
    let m := familySize d s
    Fintype.card (Draws d s m) < 2 * Fintype.card {X : Draws d s m // Good X} := by
  intro t ht
  exact Incidence.recovery (t := t) ⟨ht,rfl,rfl,rfl⟩
end MordellWaring
