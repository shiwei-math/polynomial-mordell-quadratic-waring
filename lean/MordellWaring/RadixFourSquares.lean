import MordellWaring.Spec
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Positive base-b² digits and the triangular relations in a primitive pivot. -/
open Matrix
namespace MordellWaring
noncomputable section

def push {α : Type*} {n : ℕ} (x : Fin n → α) (a : α) : Fin (n+1) → α :=
  Fin.snoc (α := fun _ => α) x a

@[simp] theorem push_last {α : Type*} {n : ℕ} (x : Fin n → α) (a : α) :
    push x a (Fin.last n) = a := Fin.snoc_last _ _

@[simp] theorem push_cast {α : Type*} {n : ℕ} (x : Fin n → α) (a : α) (i : Fin n) :
    push x a i.castSucc = x i := Fin.snoc_castSucc _ _ _

theorem push_dot {R : Type*} [Semiring R] {n : ℕ} (x y : Fin n → R) (a c : R) :
    push x a ⬝ᵥ push y c = x ⬝ᵥ y + a * c := by
  simp [dotProduct, Fin.sum_univ_castSucc]

/-- Each new coordinate equals a bounded multiple of an earlier one. -/
inductive Chain (b : ℕ) : {n : ℕ} → (Fin (n+1) → ℤ) → Prop
  | root : Chain b (n := 0) (fun _ => 1)
  | step {n : ℕ} {x : Fin (n+1) → ℤ} (prev : Chain b x)
      (i : Fin (n+1)) (a : ℕ) (ha : a ≤ b) : Chain b (push x (a * x i))

variable {b n : ℕ} {x : Fin (n+1) → ℤ}

theorem Chain.first (h : Chain b x) : x 0 = 1 := by
  induction h with
  | root => rfl
  | @step n x _ i a _ ih =>
    rw [← Fin.castSucc_zero (n := n+1), push_cast, ih]

theorem Chain.parents (h : Chain b x) (j : Fin n) :
    ∃ (i : Fin (n+1)) (a : ℕ), i < j.succ ∧ a ≤ b ∧ x j.succ = a * x i := by
  induction h with
  | root => exact Fin.elim0 j
  | @step n x _ i a ha ih =>
    cases j using Fin.lastCases with
    | last => exact ⟨i.castSucc, a, by rw [Fin.succ_last]; exact Fin.castSucc_lt_last i,
        ha, by simp⟩
    | cast j =>
      obtain ⟨k, c, hk, hc, hj⟩ := ih j
      exact ⟨k.castSucc, c, by rw [Fin.succ_castSucc]; exact Fin.castSucc_lt_castSucc_iff.mpr hk, hc,
        by rw [Fin.succ_castSucc, push_cast, push_cast, hj]⟩

theorem Chain.norm_pos (h : Chain b x) : 0 < x ⬝ᵥ x := by
  induction h with
  | root => simp [dotProduct]
  | step _ _ _ _ ih =>
    rw [push_dot]
    exact add_pos_of_pos_of_nonneg ih (mul_self_nonneg _)

private theorem four_small {r b : ℕ} (hr : r < b ^ 2) :
    ∃ i j k l : ℕ, i ≤ b ∧ j ≤ b ∧ k ≤ b ∧ l ≤ b ∧
      i ^ 2 + j ^ 2 + k ^ 2 + l ^ 2 = r := by
  obtain ⟨i,j,k,l,he⟩ := Nat.sum_four_squares r
  refine ⟨i,j,k,l,?_,?_,?_,?_,he⟩ <;>
    apply (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp <;> omega

/-- Append the four small squares belonging to a place already in the chain. -/
private theorem append_four (h : Chain b x) (i : Fin (n+1)) {r : ℕ} (hr : r < b ^ 2) :
    ∃ (y : Fin (n+4+1) → ℤ) (j : Fin (n+4+1)), Chain b y ∧ y j = x i ∧
      y ⬝ᵥ y = x ⬝ᵥ x + (r : ℤ) * (x i)^2 := by
  obtain ⟨a,c,d,e,ha,hc,hd,he,hs⟩ := four_small hr
  have h₁ := h.step i a ha
  have h₂ := h₁.step i.castSucc c hc
  have h₃ := h₂.step i.castSucc.castSucc d hd
  have h₄ := h₃.step i.castSucc.castSucc.castSucc e he
  refine ⟨_, i.castSucc.castSucc.castSucc.castSucc, h₄, by simp, ?_⟩
  simp only [push_dot, push_cast, ← hs]
  push_cast
  ring

private theorem digits_aux (hb : 2 ≤ b) (p : ℕ) (hp : 0 < p) (h : Chain b x)
    (i : Fin (n+1)) :
    ∃ (m : ℕ) (y : Fin (m+1) → ℤ), Chain b y ∧
      m ≤ n + 4 + 5 * Nat.log (b^2) p ∧ y ⬝ᵥ y = x ⬝ᵥ x + (p - 1 : ℤ) * (x i)^2 := by
  induction p using Nat.strong_induction_on generalizing n with
  | h p ih =>
    have hb' : 1 < b^2 := by nlinarith
    let q := (p-1) / b^2
    let r := (p-1) % b^2
    have he : r + b^2*q + 1 = p := by
      unfold r q
      rw [Nat.mod_add_div]
      omega
    have he' : (r : ℤ) + (b : ℤ)^2 * q + 1 = p := by exact_mod_cast he
    obtain ⟨y,j,hy,hj,hn⟩ := append_four h i (Nat.mod_lt (p-1) (by omega : 0 < b^2))
    change y ⬝ᵥ y = x ⬝ᵥ x + (r : ℤ) * (x i)^2 at hn
    by_cases hq : q = 0
    · refine ⟨_,y,hy,by omega,?_⟩
      have hpr : (p : ℤ) - 1 = r := by simp [hq] at he'; omega
      rw [hpr, hn]
    · have hqp : q < p := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      have hlog : Nat.log (b^2) q + 1 ≤ Nat.log (b^2) p := by
        rw [← Nat.log_mul_base hb' hq, Nat.mul_comm q]
        exact Nat.log_mono_right ((Nat.mul_div_le (p-1) (b^2)).trans (Nat.sub_le _ _))
      have hz := hy.step j b le_rfl
      obtain ⟨m,z,hz',hm,hw⟩ := ih q hqp (Nat.pos_of_ne_zero hq) hz (Fin.last _)
      refine ⟨m,z,hz',by omega,?_⟩
      rw [hw, push_dot, push_last, hj, hn, ← he']
      ring

theorem radix_four_squares (hb : 2 ≤ b) {p : ℕ} (hp : 0 < p) :
    ∃ (m : ℕ) (x : Fin (m+1) → ℤ), Chain b x ∧
      m + 1 ≤ 5 * (1 + Nat.log (b ^ 2) p) ∧ x 0 = 1 ∧ x ⬝ᵥ x = p := by
  obtain ⟨m,x,h,hm,he⟩ := digits_aux hb p hp Chain.root 0
  refine ⟨m,x,h,by omega,h.first,?_⟩
  simp [dotProduct] at he
  simpa [dotProduct] using he

/-- A matrix with short columns giving unique integral coordinates on the full kernel. -/
theorem Chain.kernel_basis (h : Chain b x) :
    ∃ K : Mat (n+1) n ℤ, (∀ j, x ⬝ᵥ K.col j = 0 ∧
      K.col j ⬝ᵥ K.col j ≤ (b : ℤ)^2 + 1) ∧
      ∀ y : Fin (n+1) → ℤ, x ⬝ᵥ y = 0 ↔ ∃! c : Fin n → ℤ, K *ᵥ c = y := by
  choose i a hi ha hx using h.parents
  let K : Mat (n+1) n ℤ := of fun u j =>
    ((Pi.single j.succ 1 - Pi.single (i j) (a j : ℤ)) : Fin (n+1) → ℤ) u
  have hk (j : Fin n) : K.col j = Pi.single j.succ (1 : ℤ) - Pi.single (i j) (a j : ℤ) :=
    rfl
  have ho (j : Fin n) : x ⬝ᵥ K.col j = 0 := by
    rw [hk, dotProduct_sub, dotProduct_single, dotProduct_single, hx]
    ring
  refine ⟨K, fun j => ⟨ho j, ?_⟩, ?_⟩
  · rw [hk, sub_dotProduct, single_dotProduct, single_dotProduct]
    simp only [Pi.sub_apply, Pi.single_apply, (hi j).ne, (hi j).ne', ↓reduceIte]
    have hle : (a j : ℤ)^2 ≤ (b : ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left (ha j) 2
    nlinarith
  let P := K.submatrix Fin.succ id
  have hP : P.det = 1 := by
    have hu : P.IsUpperTriangular := by
      intro u j hj
      change j < u at hj
      have hju := Fin.succ_lt_succ_iff.mpr hj
      simp [P, K, Pi.single_apply, hju.ne', (lt_trans (hi j) hju).ne']
    rw [det_of_isUpperTriangular hu]
    apply Finset.prod_eq_one
    intro j _
    simp [P,K, Pi.single_apply, (hi j).ne']
  have hp : IsUnit P.det := by rw [hP]; exact isUnit_one
  have hr (c : Fin n → ℤ) (u : Fin n) : (K *ᵥ c) u.succ = (P *ᵥ c) u := rfl
  have hz (c : Fin n → ℤ) : x ⬝ᵥ K *ᵥ c = 0 := by
    have hf : x ᵥ* K = 0 := funext ho
    rw [dotProduct_mulVec, hf, zero_dotProduct]
  intro y
  constructor
  · intro hy
    let v := fun j : Fin n => y j.succ
    let c := P⁻¹ *ᵥ v
    have hc : P *ᵥ c = v := by unfold c; rw [mulVec_mulVec, mul_nonsing_inv P hp, one_mulVec]
    have ht (j : Fin n) : (K *ᵥ c) j.succ = y j.succ := by
      rw [hr,hc]
    refine ⟨c, ?_, ?_⟩
    · have h₁ := hz c
      simp only [dotProduct, Fin.sum_univ_succ, ht, h.first, one_mul] at h₁ hy
      funext j
      cases j using Fin.cases with
      | zero => exact add_right_cancel (h₁.trans hy.symm)
      | succ j => exact ht j
    · intro d hd
      have h₂ : P *ᵥ d = v := funext fun j => (hr d j).symm.trans (congrFun hd j.succ)
      change d = P⁻¹ *ᵥ v
      rw [← h₂, mulVec_mulVec, nonsing_inv_mul P hp, one_mulVec]
  · rintro ⟨c,rfl,_⟩
    exact hz c

end
end MordellWaring
