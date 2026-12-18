import MordellWaring.Eutaxy

/-! Strong induction on the number of columns. Null directions cost no rows.
A failed rank-ℓ restriction costs at most ℓM, and removes ℓ columns. -/
open Matrix Finset
namespace MordellWaring
noncomputable section
variable {N n k m r : ℕ} {G : Mat n n ℤ}

def HasGram (G : Mat n n ℤ) (m : ℕ) :=
  ∃ h ≤ m, ∃ B : Mat h n ℤ, Bᵀ * B = G

theorem HasGram.pull (h : HasGram G m) (P : Mat n k ℤ) :
    HasGram (Pᵀ * G * P) m := by
  obtain ⟨l,hl,B,hB⟩ := h
  exact ⟨l,hl,B * P,by rw [pull_gram,hB]⟩

theorem HasGram.mono (h : HasGram G m) (hle : m ≤ k) : HasGram G k := by
  obtain ⟨l,hl,hB⟩ := h
  exact ⟨l,hl.trans hle,hB⟩

theorem HasGram.undo {U : Mat n n ℤ} (hu : IsUnit U.det)
    (h : HasGram (Uᵀ * G * U) m) : HasGram G m := by
  have hh := h.pull U⁻¹
  rwa [← combine_change, mul_nonsing_inv _ hu, transpose_one,Matrix.one_mul,Matrix.mul_one] at hh

def rowEquiv (I : Finset (Fin N)) : Fin I.card ≃ ↥I :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm

def rows (A : Mat N n ℤ) (I : Finset (Fin N)) : Mat I.card n ℤ :=
  A.submatrix (fun i => (rowEquiv I i).val) id

theorem rows_gram (A : Mat N n ℤ) (I : Finset (Fin N)) (i j : Fin n) :
    ((rows A I)ᵀ * rows A I) i j = ∑ l ∈ I, A l i * A l j := by
  rw [← sum_coe_sort, ← Equiv.sum_comp (rowEquiv I)]
  rfl

theorem rows_partition (A : Mat N n ℤ) (I : Finset (Fin N)) :
    (rows A I)ᵀ * rows A I + (rows A Iᶜ)ᵀ * rows A Iᶜ = Aᵀ * A := by
  ext i j
  rw [Matrix.add_apply,rows_gram,rows_gram,sum_add_sum_compl]
  rfl

private theorem peel_cost (hk : k ≤ n) (hi : r ≤ (n-k)*M n .small) :
    r + bound k ≤ bound n := by
  rw [← M_small_eq,← M_small_eq]
  refine (Nat.add_le_add hi (Nat.mul_le_mul_left k (M_small_mono hk))).trans ?_
  rw [← add_mul, Nat.sub_add_cancel hk]

theorem peel (A : Mat N n ℤ) (hs : SplitRows A (M n .small))
    (ih : ∀ k < n, ∀ {l : ℕ} (X : Mat l k ℤ), HasGram (Xᵀ * X) (bound k)) :
    HasGram (Aᵀ * A) (bound n) := by
  obtain ⟨k,I,C,P,hk,hI,hA⟩ := hs
  have he : rows A Iᶜ = rows C Iᶜ * P := by
    ext i j
    exact hA (rowEquiv Iᶜ i).val (mem_compl.mp (rowEquiv Iᶜ i).property) j
  obtain ⟨h,hh,B,hB⟩ := (ih k hk (rows C Iᶜ)).pull P
  refine ⟨I.card+h, (Nat.add_le_add_left hh _).trans (peel_cost hk.le hI),
    stack (rows A I) B,?_⟩
  have hp := rows_partition A I
  rwa [he,pull_gram,← hB,← stack_gram] at hp

/-- Includes the empty-column case to make the induction uniform. -/
theorem compress (A : Mat N n ℤ) : HasGram (Aᵀ * A) (bound n) := by
  induction n using Nat.strong_induction_on generalizing N with
  | h n ih =>
    cases n with
    | zero => exact ⟨0,Nat.zero_le _,0,Subsingleton.elim _ _⟩
    | succ n =>
      by_cases hp : (realMat (Aᵀ * A)).PosDef
      · obtain ⟨U,V,hU,he,hV⟩ := dual_flag hp
        rw [← pull_gram] at he
        apply HasGram.undo hU
        rw [← pull_gram]
        rcases split_or_short (A * U) (M (n+1) .small) he hV with hT|hs
        · obtain ⟨B,hB,_⟩ := embedding_of_reduced (Nat.succ_pos n) .small (gram_symm (A * U))
            he hV hT
          exact ⟨_,H_small_le (Nat.succ_pos n),B,hB⟩
        · exact peel _ hs (fun k hk {_} X => ih k hk X)
      · obtain ⟨F,P,hP⟩ := singular_step (psd_gram A) hp
        have hh := (ih n (Nat.lt_succ_self n) (A * F)).pull P
        rw [pull_gram,hP] at hh
        exact hh.mono (bound_mono (Nat.le_succ n))

theorem waring_checked : Spec.mordell_waring_poly :=
  fun _ _ _ A => compress A

end
end MordellWaring
