import MordellWaring.ExponentSpec
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A slack coordinate for the absolute values, and one bit per nonzero entry. -/
open Matrix Finset
open scoped Classical
namespace MordellWaring
noncomputable section
section

variable {α : Type} [Fintype α] {l d h : ℕ}
abbrev Signed.Mass (α : Type) [Fintype α] (l : ℕ) :=
  {p : Option α → ℕ // ∑ i, p i = l}
open Signed

def Signed.mass (f : α → ℤ) (hf : ∑ i, (f i).natAbs ≤ l) : Mass α l :=
  ⟨fun i => match i with
    | none => l - ∑ j, (f j).natAbs
    | some j => (f j).natAbs, by rw [Fintype.sum_option]; exact Nat.sub_add_cancel hf⟩

def Signed.indices (p : Mass α l) : {i : α // 0 < p.val (some i)} ↪ Fin l := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin, Fintype.card_subtype]
  have he := p.property
  rw [Fintype.sum_option] at he
  apply le_trans _ (show ∑ i, p.val (some i) ≤ l by omega)
  apply le_trans _ (sum_le_sum_of_subset (filter_subset (fun i => 0 < p.val (some i)) univ))
  simpa using (sum_le_sum (s := univ.filter (fun i => 0 < p.val (some i)))
    (f := fun _ => 1) (g := fun i => p.val (some i)) (fun i hi => (mem_filter.mp hi).2))

def Signed.signs (p : Mass α l) (f : α → ℤ) : Fin l → Bool :=
  Function.extend (indices p) (fun i => decide (f i.val < 0)) (fun _ => false)

abbrev Signed.Code (α : Type) (l : ℕ) := (Fin l → Bool) × Sym (Option α) l

def Signed.encode (f : α → ℤ) (hf : ∑ i, (f i).natAbs ≤ l) : Code α l :=
  (signs (mass f hf) f, (Sym.equivNatSumOfFintype _ _).symm (mass f hf))

theorem Signed.unique {f g : α → ℤ} {hf : ∑ i, (f i).natAbs ≤ l} {hg : ∑ i, (g i).natAbs ≤ l}
    (he : encode f hf = encode g hg) : f = g := by
  have hp : mass f hf = mass g hg :=
    (Sym.equivNatSumOfFintype _ _).symm.injective (congrArg Prod.snd he)
  have hb : signs (mass f hf) f = signs (mass g hg) g := congrArg Prod.fst he
  rw [← hp] at hb
  funext i
  have ha : (f i).natAbs = (g i).natAbs := congrArg (fun p => p.val (some i)) hp
  by_cases h : 0 < (f i).natAbs
  · let j : {i // 0 < (mass f hf).val (some i)} := ⟨i,h⟩
    have he' := congrFun hb (indices (mass f hf) j)
    unfold signs at he'
    rw [(indices _).injective.extend_apply, (indices _).injective.extend_apply] at he'
    change decide (f i < 0) = decide (g i < 0) at he'
    simp only [decide_eq_decide] at he'
    omega
  · omega

theorem Signed.trace_mass (B : Mat h d ℤ) (ht : (Bᵀ * B).trace = (l:ℤ)) :
    ∑ i : Fin h × Fin d, (B i.1 i.2).natAbs ≤ l := by
  rw [Fintype.sum_prod_type, sum_comm]
  apply Nat.cast_le (α := ℤ) |>.mp
  rw [← ht]
  simp only [Nat.cast_sum, trace, diag_apply, mul_apply, transpose_apply]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [← Int.natAbs_mul_self]
  exact_mod_cast Nat.le_mul_self _

theorem Signed.count (d h l : ℕ) :
    (shortGrams d h l).Finite ∧ (shortGrams d h l).ncard ≤ 2^l * Nat.choose (h*d+l) l := by
  choose B hB using fun G : shortGrams d h l => G.property.2
  have ht (G : shortGrams d h l) : ((B G)ᵀ * B G).trace = (l:ℤ) := by
    rw [hB]; exact G.property.1
  let code (G : shortGrams d h l) :=
    encode (fun i : Fin h × Fin d => B G i.1 i.2) (trace_mass _ (ht G))
  have hi : Function.Injective code := by
    intro G G' he
    have he' : B G = B G' := by
      ext i j
      exact congrFun (unique he) (i,j)
    exact Subtype.ext (by rw [← hB G, ← hB G', he'])
  let _ := Fintype.ofInjective code hi
  refine ⟨Set.finite_coe_iff.mp inferInstance, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  apply (Fintype.card_le_of_injective _ hi).trans
  rw [Fintype.card_prod, Fintype.card_fun, Sym.card_sym_eq_choose]
  simp [Fintype.card_option, Fintype.card_prod, Nat.add_right_comm]

theorem Signed.binomial (n l : ℕ) (hl : 0 < l) (hn : l ≤ n) :
    (n.choose l : ℝ) ≤ (3 * ((n:ℝ)/l)) ^ l := by
  have hp := lt_of_lt_of_le hl hn
  let x : ℝ := (l:ℝ)/n
  have hx : 0 < x := by unfold x; positivity
  have hc : x^l * (n.choose l : ℝ) ≤ (x+1)^n := by
    rw [add_pow]
    simpa using (single_le_sum (s := range (n+1))
      (f := fun k => x^k * (1:ℝ)^(n-k) * n.choose k)
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hn)))
  have he : (x+1)^n ≤ (3:ℝ)^l := by
    apply le_trans (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) n)
    rw [← Real.exp_nat_mul, show (n:ℝ)*x = (l:ℝ)*1 by unfold x; field_simp,
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  apply le_of_mul_le_mul_left _ (pow_pos hx l)
  rw [← mul_pow, show x * (3 * ((n:ℝ)/l)) = 3 by unfold x; field_simp]
  exact hc.trans he

theorem Signed.envelope (d h l : ℕ) (hl : 1 ≤ l) :
    ((2^l * Nat.choose (h*d+l) l : ℕ):ℝ) ≤ (6 * (1 + (h:ℝ)*d/l))^l := by
  push_cast
  apply (mul_le_mul_of_nonneg_left (binomial _ _ hl (Nat.le_add_left l (h*d)))
    (show (0:ℝ) ≤ 2^l by positivity)).trans
  rw [← mul_pow]
  push_cast
  exact le_of_eq (congrArg (· ^ l) (by field_simp; ring))
end

theorem signed_count :
  ∀ (d h l : ℕ), 1 ≤ d → 1 ≤ l →
    (shortGrams d h l).Finite ∧
    (shortGrams d h l).ncard ≤ 2 ^ l * Nat.choose (h*d + l) l ∧
    ((2 ^ l * Nat.choose (h*d + l) l : ℕ) : ℝ) ≤ (6 * (1 + (h:ℝ)*d/l)) ^ l := by
  intro d h l _ hl
  exact ⟨(Signed.count d h l).1,(Signed.count d h l).2,Signed.envelope d h l hl⟩

end
end MordellWaring
