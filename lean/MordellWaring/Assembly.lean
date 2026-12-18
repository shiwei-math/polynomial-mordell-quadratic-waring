import MordellWaring.Pivot

/-! Stack the integral blocks, track the triangular minor, and undo the
unimodular change of basis. -/
open Matrix
namespace MordellWaring
noncomputable section
variable {m n l h : ℕ}

def stack (X : Mat m n ℤ) (Y : Mat l n ℤ) : Mat (m+l) n ℤ :=
  of (Fin.append (fun i => X i) (fun i => Y i))

@[simp] theorem stack_left (X : Mat m n ℤ) (Y : Mat l n ℤ) (i : Fin m) (j : Fin n) :
    stack X Y (Fin.castAdd l i) j = X i j := by simp [stack]

@[simp] theorem stack_right (X : Mat m n ℤ) (Y : Mat l n ℤ) (i : Fin l) (j : Fin n) :
    stack X Y (Fin.natAdd m i) j = Y i j := by simp [stack]

theorem stack_gram (X : Mat m n ℤ) (Y : Mat l n ℤ) :
    (stack X Y)ᵀ * stack X Y = Xᵀ * X + Yᵀ * Y := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_add]

def addCol (X : Mat m n ℤ) (x : Fin m → ℤ) : Mat m (n+1) ℤ :=
  of fun i => push (X i) (x i)

@[simp] theorem addCol_cast (X : Mat m n ℤ) (x : Fin m → ℤ) (i : Fin m) (j : Fin n) :
    addCol X x i j.castSucc = X i j := by simp [addCol]

@[simp] theorem addCol_last (X : Mat m n ℤ) (x : Fin m → ℤ) (i : Fin m) :
    addCol X x i (Fin.last n) = x i := by simp [addCol]

theorem gram_symm (X : Mat m n ℤ) : (Xᵀ * X).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose]

def TriGram (D : Mat n n ℤ) (m : ℕ) : Prop :=
  ∃ (X : Mat m n ℤ) (f : Fin n → Fin m), Xᵀ * X = D ∧
    (∀ i, X (f i) i = 1) ∧ ∀ i j, i < j → X (f i) j = 0

theorem TriGram.primitive {D : Mat n n ℤ} (h : TriGram D m) : PrimitiveGram D m := by
  obtain ⟨X,f,hx,hd,hu⟩ := h
  have hi : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i j with h|h|h
    · have hh := hu i j h
      rw [hij,hd] at hh
      contradiction
    · exact h
    · have hh := hu j i h
      rw [← hij,hd] at hh
      contradiction
  let r : Fin n ↪ Fin m := ⟨f,hi⟩
  refine ⟨X,hx,r,Or.inl ?_⟩
  have hl : (X.submatrix r id).IsLowerTriangular := fun i j h => hu i j h
  rw [det_of_isLowerTriangular _ hl]
  exact Finset.prod_eq_one (fun i _ => hd i)

theorem TriGram.pad {D : Mat n n ℤ} (hX : TriGram D m) (hle : m ≤ h) : TriGram D h := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨X,f,hx,hd,hu⟩ := hX
  refine ⟨stack X (0 : Mat k n ℤ), fun i => Fin.castAdd k (f i),?_,?_,?_⟩
  · simp [stack_gram, hx]
  · simpa using hd
  · simpa using hu

theorem combine_gram {D : Mat (n+1) (n+1) ℤ} (hs : D.IsSymm)
    {X : Mat m n ℤ} {Y : Mat l n ℤ} {x : Fin l → ℤ}
    (hX : Xᵀ * X = front D - Yᵀ * Y) (hY : Yᵀ *ᵥ x = rim D) (hx : x ⬝ᵥ x = corner D) :
    let A := stack (addCol X 0) (addCol Y x)
    Aᵀ * A = D := by
  dsimp only
  rw [stack_gram]
  have he : Xᵀ * X + Yᵀ * Y = front D := by rw [hX,sub_add_cancel]
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simpa [Matrix.mul_apply,dotProduct,corner] using hx
  · rename_i j
    rw [hs.apply j.castSucc (Fin.last n)]
    simpa [Matrix.mul_apply,mulVec,dotProduct,rim,mul_comm] using congrFun hY j
  · rename_i i
    simpa [Matrix.mul_apply,mulVec,dotProduct,rim] using congrFun hY i
  · rename_i i j
    simpa [Matrix.mul_apply,front] using congrArg (fun A => A i j) he

theorem TriGram.prepend {D : Mat (n+1) (n+1) ℤ} (hs : D.IsSymm)
    {Y : Mat (l+1) n ℤ} {x : Fin (l+1) → ℤ}
    (hY : Yᵀ *ᵥ x = rim D) (hx : x ⬝ᵥ x = corner D) (hx0 : x 0 = 1)
    (hX : TriGram (front D - Yᵀ * Y) m) : TriGram D (m+(l+1)) := by
  obtain ⟨X,f,hg,hd,hu⟩ := hX
  let g := push (fun i => Fin.castAdd (l+1) (f i)) (Fin.natAdd m (0 : Fin (l+1)))
  refine ⟨_,g,combine_gram hs hg hY hx,?_,?_⟩
  · intro i
    cases i using Fin.lastCases <;> simp [g,hd,hx0]
  · intro i j hij
    cases i using Fin.lastCases with
    | last => exact False.elim (not_lt_of_ge (Fin.le_last _) hij)
    | cast i =>
      cases j using Fin.lastCases with
      | last => simp [g]
      | cast j => simpa [g] using hu i j (Fin.castSucc_lt_castSucc_iff.mp hij)

theorem PrimitiveGram.change {G : Mat n n ℤ} {U : Mat n n ℤ} (hu : IsUnit U.det)
    (hp : PrimitiveGram (Uᵀ * G * U) h) : PrimitiveGram G h := by
  obtain ⟨A,hA,r,hr⟩ := hp
  refine ⟨A * U⁻¹,?_,r,?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA,
      Matrix.mul_assoc (Uᵀ * G), mul_nonsing_inv U hu, Matrix.mul_one, ← Matrix.mul_assoc,
      ← transpose_mul, mul_nonsing_inv U hu, transpose_one, Matrix.one_mul]
  · have hdet : (A * U⁻¹).submatrix r id = (A.submatrix r id) * U⁻¹ := rfl
    rw [hdet, det_mul]
    exact Int.isUnit_iff.mp ((Int.isUnit_iff.mpr hr).mul (isUnit_nonsing_inv_det _ hu))

end
end MordellWaring
