import MordellWaring.Coordinates

/-! Orthogonal elimination of one kernel coordinate at a time. If x is extended by
a, the new normalized error row is scaled by √((p + a²)/p), where p = xᵀx.
This avoids constructing normalized tensor bases. -/
open Matrix
namespace MordellWaring
noncomputable section
variable {n r b k : ℕ} {d m : ℝ}

def addRow (Y : Mat r n ℤ) (y : Fin n → ℤ) : Mat (r+1) n ℤ :=
  of (push (fun i => Y i) y)

@[simp] theorem addRow_last (Y : Mat r n ℤ) (y : Fin n → ℤ) (j : Fin n) :
    addRow Y y (Fin.last r) j = y j := by simp [addRow]

@[simp] theorem addRow_cast (Y : Mat r n ℤ) (y : Fin n → ℤ) (i : Fin r) (j : Fin n) :
    addRow Y y i.castSucc j = Y i j := by simp [addRow]

theorem addRow_pair (Y : Mat r n ℤ) (y : Fin n → ℤ) (x : Fin r → ℤ) (a : ℤ) :
    (addRow Y y)ᵀ *ᵥ push x a = Yᵀ *ᵥ x + a • y := by
  funext i
  simp [mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm]

theorem addRow_gram (Y : Mat r n ℤ) (y : Fin n → ℤ) (i j : Fin n) :
    ((addRow Y y)ᵀ * addRow Y y) i j = (Yᵀ * Y) i j + y i * y j := by
  simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

def cost (p : ℤ) (c : Fin n → ℤ) (Y : Mat r n ℤ) : Mat n n ℝ :=
  realMat (Yᵀ * Y) - (p : ℝ)⁻¹ • out (rv c)

private theorem ratio_identity {p a t : ℝ} (hp : 0 < p) (ht : t^2 = (p+a*a)/p)
    (ci cj yi yj : ℝ) :
    yi*yj - (p+a*a)⁻¹*(ci*cj) =
      t*(yi-a/(p+a*a)*ci) * (t*(yj-a/(p+a*a)*cj)) -
      p⁻¹*((ci-a*yi)*(cj-a*yj)) := by
  have h : 0 < p + a*a := add_pos_of_pos_of_nonneg hp (mul_self_nonneg a)
  rw [show ∀ u v : ℝ, t * u * (t * v) = t^2 * (u*v) by intros; ring, ht]
  field_simp
  ring

theorem cost_extend (p a : ℤ) (hp : 0 < p) {t : ℝ}
    (ht : t^2 = ((p:ℝ)+a*a)/p)
    (c y : Fin n → ℤ) (Y : Mat r n ℤ) :
    cost (p+a*a) c (addRow Y y) =
      out (t • (rv y - ((a:ℝ)/(p+a*a)) • rv c)) + cost p (c - a • y) Y := by
  ext i j
  simp only [cost, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, out_apply, realMat_apply,
    addRow_gram, Pi.smul_apply, Pi.sub_apply, rv_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul,
    Int.cast_add]
  have hu := ratio_identity (by exact_mod_cast hp : 0 < (p:ℝ)) ht (c i) (c j) (y i) (y j)
  linarith

private theorem bound_component (x : Fin (r+1) → ℤ) (i : Fin (r+1)) :
    (x i : ℝ)^2 ≤ ↑(x ⬝ᵥ x) := by
  have he : x i * x i ≤ x ⬝ᵥ x :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [sq]
  exact_mod_cast he

private theorem ratio_bound {p a : ℝ} (hp : 0 < p)
    (ha : a^2 ≤ (b:ℝ)^2 * p) :
    ∃ t : ℝ, 0 < t ∧ t^2 = (p+a*a)/p ∧ t^2 ≤ (b:ℝ)^2 + 1 := by
  have hh := div_pos (add_pos_of_pos_of_nonneg hp (mul_self_nonneg a)) hp
  refine ⟨Real.sqrt _, Real.sqrt_pos.mpr hh, Real.sq_sqrt hh.le, ?_⟩
  rw [Real.sq_sqrt hh.le, div_le_iff₀ hp]
  linarith

/-- Pick the integer trailing columns with prescribed cross terms. The error consumes
exactly r barrier shifts for a block with r+1 coordinates. -/
theorem fill_block {V C : Mat n n ℝ} (hu : ∀ i j, j < i → V i j = 0)
    (hv : ∀ i, 0 < V i i) (hm : 0 < m) (hmd : 4096*d ≤ m)
    (hb : ∀ i, m * ((b:ℝ)^2 + 1) * (V i i)^2 ≤ 5)
    (hc : Active d m k C)
    {x : Fin (r+1) → ℤ} (hx : Chain b x) (c : Fin n → ℤ) :
    ∃ Y : Mat (r+1) n ℤ, Yᵀ *ᵥ x = c ∧
      Active d m (k+r) (C - normal V (cost (x ⬝ᵥ x) c Y)) := by
  induction hx generalizing C k c with
  | root =>
    let Y : Mat 1 n ℤ := of fun _ i => c i
    have h0 : cost ((fun _ : Fin 1 => (1:ℤ)) ⬝ᵥ (fun _ => 1)) c Y = 0 := by
      ext; simp [cost,Y,Matrix.mul_apply,dotProduct]
    refine ⟨Y, ?_, ?_⟩
    · funext; simp [mulVec, dotProduct, Y]
    · simpa only [h0,normal, Matrix.mul_zero, Matrix.zero_mul, sub_zero, Nat.add_zero] using hc
  | @step r x hx i a ha ih =>
    let p := x ⬝ᵥ x
    let A : ℤ := a * x i
    have hp : 0 < p := hx.norm_pos
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
    have hA : (A : ℝ)^2 ≤ (b : ℝ)^2 * p := by
      unfold A
      rw [Int.cast_mul, mul_pow, Int.cast_natCast]
      exact mul_le_mul (by exact_mod_cast Nat.pow_le_pow_left ha 2)
        (bound_component x i) (sq_nonneg _) (sq_nonneg _)
    obtain ⟨t,ht,hte,htb⟩ := ratio_bound hp' hA
    have ht' (j : Fin n) : m * (t * V j j)^2 ≤ 5 := by
      rw [mul_pow, ← mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htb hm.le)
        (sq_nonneg _)) (hb j)
    let u := ((A : ℝ)/(p+A*A)) • rv c
    let S (w : Vec n) := ∃ y : Fin n → ℤ, w = t • (V *ᵥ (rv y - u))
    have pick (P : Mat n n ℝ) (hP : P.PosSemidef) :
        ∃ w, S w ∧ qf P w ≤ 5/(4*m) * P.trace := by
      obtain ⟨y,hy⟩ := round_row hP hu hv ht hm ht' u
      exact ⟨_,⟨y,rfl⟩,hy⟩
    obtain ⟨w,⟨y,rfl⟩,hw⟩ := hc.advance hm hmd S pick
    obtain ⟨Y,hY,hc'⟩ := ih hw (c - A • y)
    refine ⟨addRow Y y, ?_, ?_⟩
    · rw [addRow_pair, hY, sub_add_cancel]
    · rw [push_dot, cost_extend p A hp hte, normal, Matrix.mul_add, Matrix.add_mul, out_transform,
        mulVec_smul, ← sub_sub, show k + (r+1) = k+1+r by omega]
      exact hc'

variable {V : Mat (n+1) (n+1) ℝ} {D : Mat (n+1) (n+1) ℤ}

theorem realMat_symm {G : Mat n n ℤ} (hs : G.IsSymm) : (realMat G).IsSymm := by
  unfold IsSymm
  rw [← realMat_transpose, hs.eq]

theorem active_pivot (hu : ∀ i j, j < i → V i j = 0)
    (hs : D.IsSymm) (ht : 0 ≤ reserve m k)
    (h : Active d m k (normal V (realMat D))) :
    0 < corner D ∧ (corner V)^2 * (↑(corner D) : ℝ) ≤ 1 := by
  have he : corner (normal V (realMat D)) = (corner V)^2 * (↑(corner D) : ℝ) :=
    normal_corner hu (realMat_symm hs)
  have hp : 0 < corner (normal V (realMat D)) := (h.positive ht).diag_pos
  rw [he] at hp
  have hq := pos_of_mul_pos_right hp (sq_nonneg _)
  exact ⟨by exact_mod_cast hq, he ▸ h.diag (Fin.last n)⟩

/-- The exact integral active residual after a complete pivot block. -/
theorem pivot_residual (hu : ∀ i j, j < i → V i j = 0) (hv : ∀ i, 0 < V i i)
    (hs : D.IsSymm) (ht : 0 ≤ reserve m k) (hm : 0 < m) (hmd : 4096*d ≤ m)
    (h : Active d m k (normal V (realMat D)))
    (hb : ∀ i, m * ((b:ℝ)^2 + 1) * (V i i)^2 ≤ 5)
    {x : Fin (r+1) → ℤ} (hx : Chain b x) (he : x ⬝ᵥ x = corner D) :
    ∃ Y : Mat (r+1) n ℤ, Yᵀ *ᵥ x = rim D ∧
      Active d m (k+r) (normal (front V) (realMat (front D - Yᵀ * Y))) := by
  have hc := h.schur ht
  have hp : 0 < corner (realMat D) := by
    change 0 < (↑(corner D) : ℝ)
    exact_mod_cast he ▸ hx.norm_pos
  rw [cut_normal hu (realMat_symm hs) (hv _) hp] at hc
  obtain ⟨Y,hY,hact⟩ := fill_block (V := front V)
    (fun i j hji => hu _ _ (Fin.castSucc_lt_castSucc_iff.mpr hji))
    (fun i => hv _) hm hmd (fun i => hb _) hc hx (rim D)
  refine ⟨Y,hY,?_⟩
  rw [← normal_sub, cut, cost, he] at hact
  have hcancel (X Y Z : Mat n n ℝ) : X - Z - (Y - Z) = X - Y := by
    rw [sub_sub_sub_cancel_right]
  change Active _ _ _ (normal _ (realMat (front D) - _ -
    (realMat (Yᵀ * Y) - (corner (realMat D))⁻¹ • out (rim (realMat D))))) at hact
  rw [hcancel, ← realMat_sub] at hact
  exact hact

end
end MordellWaring
