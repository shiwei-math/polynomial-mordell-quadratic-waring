import MordellWaring.DigitBudget
import MordellWaring.Assembly

/-! Assemble the deterministic primitive embedding. Row allowances are fixed
before elimination. The used shift count plus all remaining allowances is bounded. -/
open Matrix
namespace MordellWaring
noncomputable section
variable {d n k : ℕ} {a : Mode}

private theorem eliminate (hd : 1 ≤ d) {D : Mat n n ℤ} {V : Mat n n ℝ}
    (hs : D.IsSymm) (hu : ∀ i j, j < i → V i j = 0) (hv : ∀ i, 0 < V i i)
    (b : Fin n → ℕ) (hb : ∀ i, 2 ≤ b i)
    (hsize : ∀ i j, j ≤ i → (M d a : ℝ) * ((b i:ℝ)^2 + 1) * z V j ≤ 5)
    (hbudget : k + (∑ i, 5 * places (b i) (z V i)) ≤ H d a)
    (hc : Active d (M d a) k (normal V (realMat D))) :
    ∃ h ≤ (∑ i, 5 * places (b i) (z V i)), TriGram D h := by
  induction n generalizing k with
  | zero =>
    refine ⟨0,Nat.zero_le _,0,Fin.elim0,?_,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    exact Subsingleton.elim _ _
  | succ n ih =>
    let i := Fin.last n
    have hk : k ≤ H d a := (Nat.le_add_right _ _).trans hbudget
    have ht := (reserve_pos hd a hk).le
    obtain ⟨hp,hp'⟩ := active_pivot hu hs ht hc
    let p := (corner D).toNat
    have hpc : (p : ℤ) = corner D := Int.toNat_of_nonneg hp.le
    have hp0 : 0 < p := by omega
    have hz : 0 < z V i := pow_pos (hv i) _
    have hz' : z V i * p ≤ 1 := by
      rw [← Int.cast_natCast, hpc]
      exact hp'
    obtain ⟨r,x,hx,hr,hx0,hx'⟩ := radix_four_squares (hb i) hp0
    have hr' : r+1 ≤ 5 * places (b i) (z V i) :=
      hr.trans (Nat.mul_le_mul_left _ (places_le hz hz'))
    have hm : (0 : ℝ) < M d a := by exact_mod_cast M_pos hd a
    have hmd : 4096 * (d:ℝ) ≤ M d a := by exact_mod_cast M_lower hd a
    have hex : x ⬝ᵥ x = corner D := hx'.trans hpc
    obtain ⟨Y,hY,hc'⟩ := pivot_residual hu hv hs ht hm hmd hc
      (fun j => hsize i j (Fin.le_last j)) hx hex
    let b' (j : Fin n) := b j.castSucc
    have he : (∑ j, 5 * places (b j) (z V j)) =
        (∑ j, 5 * places (b' j) (z (front V) j)) + 5 * places (b i) (z V i) :=
      Fin.sum_univ_castSucc _
    rw [he] at hbudget ⊢
    have hk' : k+r + (∑ j, 5 * places (b' j) (z (front V) j)) ≤ H d a := by omega
    obtain ⟨h,hh,hX⟩ := ih ((hs.submatrix Fin.castSucc).sub (gram_symm Y))
      (V := front V) (fun u v hvu => hu _ _ (Fin.castSucc_lt_castSucc_iff.mpr hvu))
      (fun j => hv _) b' (fun j => hb _)
      (fun u v hvu => hsize _ _ (Fin.castSucc_le_castSucc_iff.mpr hvu))
      hk' hc'
    exact ⟨_,Nat.add_le_add hh hr',TriGram.prepend hs hY hex hx0 hX⟩

theorem embedding_of_reduced (hd : 1 ≤ d) (a : Mode) {D : Mat d d ℤ} {V : Mat d d ℝ}
    (hs : D.IsSymm) (he : normal V (realMat D) = 1) (hr : Reduced V)
    (ht : ∀ i, (T d a : ℝ) * z V i ≤ 1) : PrimitiveGram D (H d a) := by
  obtain ⟨b,hb,hsize,hbgt⟩ := radix_budget hd a hr ht
  have hinit : Active d (M d a) 0 (normal V (realMat D)) := by
    rw [he]; exact active_start _ _
  obtain ⟨h,hh,hg⟩ := eliminate hd hs hr.upper hr.pos b hb hsize (by simpa using hbgt) hinit
  exact (hg.pad (hh.trans hbgt)).primitive

theorem int_symm {G : Mat n n ℤ} (h : (realMat G).IsSymm) : G.IsSymm :=
  realMat_inj (realMat_transpose G |>.trans h.eq)

theorem symm_change {G : Mat n n ℤ} (hs : G.IsSymm) (U : Mat n d ℤ) :
    (Uᵀ * G * U).IsSymm := by
  rw [IsSymm,transpose_mul,transpose_mul,transpose_transpose,hs.eq,Matrix.mul_assoc]

theorem short_dual_checked : Spec.short_dual_primitive_embedding := by
  intro d hd a G hG hs
  obtain ⟨U,V,hU,hV,hu,hp,hm⟩ := hs
  exact PrimitiveGram.change hU (embedding_of_reduced hd a
    (symm_change (int_symm hG.isHermitian.isSymm) U) hV
    ⟨hu, fun i => (hp i).1,hm⟩ (fun i => (hp i).2))

end
end MordellWaring
