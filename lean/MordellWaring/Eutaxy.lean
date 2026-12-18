import MordellWaring.Singular

/-! Count rows by their restriction to an entire sublattice. After a failure
we keep whole rows, including every cross term. -/
open Matrix Finset
open scoped Classical
namespace MordellWaring
noncomputable section
variable {N n m : ℕ}

def supportRows (A : Mat N n ℤ) := univ.filter fun i => A i ≠ 0

theorem eutactic_trace {A : Mat N n ℤ} {V : Mat n n ℝ}
    (he : normal V (realMat (Aᵀ * A)) = 1) :
    (∑ i : Fin N, ∑ j, ((V *ᵥ rv (A i)) j)^2) = n := by
  let W := V * (realMat A)ᵀ
  have hw : W * Wᵀ = 1 := by
    rw [normal,realMat_mul,realMat_transpose] at he
    unfold W
    rw [transpose_mul,transpose_transpose]
    simp only [Matrix.mul_assoc] at he ⊢
    exact he
  have ht : (Wᵀ * W).trace = n := by rw [trace_mul_comm,hw,trace_one,Fintype.card_fin]
  have hh (i : Fin N) (j : Fin n) : (V *ᵥ rv (A i)) j = W j i := rfl
  simpa only [trace, diag_apply, Matrix.mul_apply,transpose_apply,sq,hh] using ht

/-- The support times the squared dual minimum is at most the dimension. -/
theorem eutactic_support {A : Mat N n ℤ} {V : Mat n n ℝ}
    (he : normal V (realMat (Aᵀ * A)) = 1) {μ : ℝ}
    (hmin : ∀ x : Fin n → ℤ, x ≠ 0 → μ ≤ ∑ j, ((V *ᵥ rv x) j)^2) :
    ((supportRows A).card:ℝ) * μ ≤ (n:ℝ) := by
  rw [← eutactic_trace he]
  let f (i : Fin N) := ∑ j, ((V *ᵥ rv (A i)) j)^2
  calc
    _ = ∑ _ ∈ supportRows A, μ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ supportRows A, f i :=
      sum_le_sum (fun i hi => hmin (A i) (mem_filter.mp hi).2)
    _ ≤ ∑ i, f i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem retained_count {A : Mat N (n+1) ℤ} {V : Mat (n+1) (n+1) ℝ}
    (he : normal V (realMat (Aᵀ * A)) = 1) (h : Reduced V)
    (hfail : 1 < (m:ℝ) * z V 0) :
    (supportRows A).card ≤ (n+1)*m := by
  have hmin (x : Fin (n+1) → ℤ) (hx : x ≠ 0) :
      z V 0 ≤ ∑ j, ((V *ᵥ rv x) j)^2 := by
    rw [← norm_dual he]
    exact h.first_min he x hx
  have ht := eutactic_support he hmin
  have hh := mul_le_mul_of_nonneg_left hfail.le
    (Nat.cast_nonneg (α := ℝ) (supportRows A).card)
  have hu := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) m)
  have hx : ((supportRows A).card:ℝ) ≤ ((n+1:ℕ):ℝ) * m := by linarith
  exact_mod_cast hx

def dropCols (A : Mat N (n+1) ℤ) : Mat N n ℤ := A.submatrix id Fin.succ

theorem dropCols_normal {A : Mat N (n+1) ℤ} {V : Mat (n+1) (n+1) ℝ}
    (he : normal V (realMat (Aᵀ * A)) = 1) (h : Reduced V) :
    normal (tailM V) (realMat ((dropCols A)ᵀ * dropCols A)) = 1 := by
  have he' : realMat ((dropCols A)ᵀ * dropCols A) = tailM (realMat (Aᵀ * A)) := rfl
  rw [he']
  exact tail_normal_one h.upper he

/-- A failed projected minimum splits off a set of rows. Every other row
factors through a common map with k columns, for k strictly smaller than n. -/
def SplitRows (A : Mat N n ℤ) (m : ℕ) : Prop :=
  ∃ (k : ℕ) (I : Finset (Fin N)) (C : Mat N k ℤ) (P : Mat k n ℤ),
    k < n ∧ I.card ≤ (n-k)*m ∧ ∀ i ∉ I, ∀ j, A i j = (C * P) i j

theorem split_or_short (A : Mat N n ℤ) (m : ℕ) {V : Mat n n ℝ}
    (he : normal V (realMat (Aᵀ * A)) = 1) (h : Reduced V) :
    (∀ i, (m:ℝ)*z V i ≤ 1) ∨ SplitRows A m := by
  induction n with
  | zero => exact Or.inl fun i => Fin.elim0 i
  | succ n ih =>
    by_cases h0 : (m:ℝ)*z V 0 ≤ 1
    · rcases ih (dropCols A) (dropCols_normal he h) h.tail with hT|hs
      · left
        intro i
        cases i using Fin.cases with
        | zero => exact h0
        | succ i => exact hT i
      · obtain ⟨k,I,C,P,hk,hI,hA⟩ := hs
        let C' : Mat N (k+1) ℤ := of fun i => lead (A i 0) (C i)
        right
        refine ⟨k+1,I,C',augment P,by omega,by simpa using hI,?_⟩
        intro i hi j
        cases j using Fin.cases with
        | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ,C']
        | succ j =>
          simpa [Matrix.mul_apply, Fin.sum_univ_succ,C',dropCols] using hA i hi j
    · right
      refine ⟨0, supportRows A,0,0, Nat.succ_pos _,?_,?_⟩
      · exact retained_count he h (lt_of_not_ge h0)
      · intro i hi j
        have hz : A i = 0 := by simpa [supportRows] using hi
        rw [hz]; simp

end
end MordellWaring
