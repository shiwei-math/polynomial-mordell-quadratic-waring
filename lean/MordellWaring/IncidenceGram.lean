import MordellWaring.PairRecovery

/-! The Gram with an identity block remembers the unordered list of blocks. -/
open Matrix
open Finset
open scoped Classical
namespace MordellWaring
open Incidence
noncomputable section

variable {d s m : ℕ}

def Incidence.gram (A : Mat m d ℤ) := (1 : Mat d d ℤ) + Aᵀ * A

theorem Incidence.positive (A : Mat m d ℤ) : (realMat (gram A)).PosDef := by
  have he : realMat (gram A) = 1 + (realMat A)ᴴ * realMat A := by
    rw [conjTranspose_eq_transpose_of_trivial, ← realMat_transpose, ← realMat_mul,
      ← realMat_one]
    ext; simp only [gram,realMat_apply, Matrix.add_apply, Int.cast_add]
  rw [he]
  exact PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self _)

theorem Incidence.binary (A : Mat m d ℤ) (h : ∀ i j, A i j = 0 ∨ A i j = 1) :
    binaryIdentity (gram A) := by
  refine ⟨d+m, stack 1 A, by simp [stack_gram,gram], ?_, Fin.castAddEmb m, ?_⟩
  · intro i j
    cases i using Fin.addCases with
    | left i => by_cases hi : i = j <;> simp [hi]
    | right i => simpa using h i j
  · ext i j
    exact stack_left 1 A i j

def Incidence.rows (X : Draws d s m) : Mat m d ℤ :=
  Matrix.of fun i u => if u ∈ (X i).val then 1 else 0

theorem Incidence.entries (X : Draws d s m) (i : Fin m) (u : Fin d) :
    rows X i u = 0 ∨ rows X i u = 1 := by simp [rows]; tauto

def Incidence.G (X : Draws d s m) := gram (rows X)

theorem Incidence.total (X : Draws d s m) : (G X).trace = ((m*s+d : ℕ):ℤ) := by
  have he (i : Fin m) : ∑ u, rows X i u * rows X i u = (s:ℤ) := by
    simp [rows, (X i).property]
  rw [G, gram, trace_add, trace_one]
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]
  rw [sum_comm]
  simp [he, add_comm]

theorem Incidence.edge (X : Draws d s m) (u v : Fin d) (h : u ≠ v) :
    0 < G X u v ↔ ∃ i, u ∈ (X i).val ∧ v ∈ (X i).val := by
  have e (i : Fin m) : rows X i u * rows X i v =
      if u ∈ (X i).val ∧ v ∈ (X i).val then 1 else 0 := by
    by_cases hu : u ∈ (X i).val <;> simp [rows,hu]
  simp only [G, gram, Matrix.add_apply, Matrix.one_apply_ne h, zero_add,
    Matrix.mul_apply, transpose_apply, e, sum_boole]
  norm_cast
  simp [card_pos, Finset.Nonempty]

theorem Incidence.reorder {X Y : Draws d s m} (hx : Good X) (hy : Good Y) (he : G X = G Y) :
    ∃ σ : Equiv.Perm (Fin m), Y ∘ σ = X := by
  have h (i : Fin m) : ∃ j, Y j = X i := by
    apply hy.2
    intro u hu v hv hn
    rw [← edge Y u v hn, ← he, edge X u v hn]
    exact ⟨i,hu,hv⟩
  choose f hf using h
  have hi : Function.Injective f := by
    intro i j e
    apply hx.1
    rw [← hf i, ← hf j, e]
  exact ⟨Equiv.ofBijective _ hi.bijective_of_finite, funext hf⟩

def Incidence.lists (d s m : ℕ) := univ.filter (Good (d := d) (s := s) (m := m))
def Incidence.grams (d s m : ℕ) := (lists d s m).image G

theorem Incidence.multiplicity {g : Mat d d ℤ} (hg : g ∈ grams d s m) :
    ((lists d s m).filter (fun X => G X = g)).card ≤ m.factorial := by
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hg
  have hs : (lists d s m).filter (fun X => G X = G Y) ⊆
      univ.image (fun σ : Equiv.Perm (Fin m) => Y ∘ σ) := by
    intro X hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    obtain ⟨σ,hσ⟩ := reorder (mem_filter.mp h₁).2 (mem_filter.mp hY).2 h₂
    exact mem_image.mpr ⟨σ,mem_univ _,hσ⟩
  apply ((card_le_card hs).trans card_image_le).trans
  simp [Fintype.card_perm]

theorem Incidence.many {t : ℕ} (a : Sizes t d s m) :
    d.choose s ^ m < 2 * ((grams d s m).card * m.factorial) := by
  have hr := recovery a
  rw [Fintype.card_subtype, Fintype.card_fun, block_card, Fintype.card_fin] at hr
  apply lt_of_lt_of_le hr
  apply Nat.mul_le_mul_left
  change (lists d s m).card ≤ _
  rw [card_eq_sum_card_fiberwise (f := G) (t := grams d s m)
    (fun _ hx => mem_image_of_mem G hx)]
  simpa using (sum_le_sum (s := grams d s m) (g := fun _ => m.factorial)
    (f := fun g => ((lists d s m).filter (fun X => G X = g)).card)
    (fun _ hg => multiplicity hg))

end
end MordellWaring
