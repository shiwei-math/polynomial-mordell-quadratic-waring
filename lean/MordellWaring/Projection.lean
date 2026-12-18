import MordellWaring.Consequences

/-! Lattice statements in ambient coordinates. We give the last-record
criterion, the dual of an orthogonal projection, and rank-sensitive
consequences for possibly singular inputs. -/
open Matrix
namespace MordellWaring
noncomputable section
variable {d n : ℕ}

/-- The pointwise test in the locked specification is precisely the
last running maximum test when there is at least one pivot. -/
theorem shortDual_iff_last_record (G : Mat (n+1) (n+1) ℤ) {t : ℕ} (ht : 1 ≤ t) :
    ShortDual G t ↔ ∃ (U : Mat (n+1) (n+1) ℤ) (V : Mat (n+1) (n+1) ℝ),
      IsUnit U.det ∧ normal V (realMat (Uᵀ * G * U)) = 1 ∧ Reduced V ∧
      record V (Fin.last n) ≤ 1 / (t:ℝ) := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  constructor
  · rintro ⟨U,V,hU,hV,hu,hp,hm⟩
    refine ⟨U,V,hU,hV,⟨hu,fun i => (hp i).1,hm⟩,?_⟩
    obtain ⟨i,_,hi⟩ := record_eq V (Fin.last n)
    rw [hi,le_div_iff₀ ht',mul_comm]
    exact (hp i).2
  · rintro ⟨U,V,hU,hV,hr,hq⟩
    refine ⟨U,V,hU,hV,hr.upper,fun i => ⟨hr.pos i,?_⟩,hr.shortest⟩
    rw [mul_comm]
    exact (le_div_iff₀ ht').mp ((z_le_record V (Fin.le_last i)).trans hq)

/-- In orthonormal coordinates, discard the first r components. -/
def orthogonalTail (r : ℕ) (x : Vec n) : Vec n :=
  fun i => if i.val < r then 0 else x i

/-- The columns of V are the dual basis and those of V D are the primal
basis. In the last n - r coordinates the dual of the projected dual lattice
is exactly the intersection with the primal lattice. -/
theorem dual_projection_intersection {V D : Mat n n ℝ} (he : normal V D = 1) (r : ℕ) :
    {x : Vec n | (∀ i : Fin n, i.val < r → x i = 0) ∧
      ∀ z : Fin n → ℤ, ∃ a : ℤ, x ⬝ᵥ orthogonalTail r (V *ᵥ rv z) = (a:ℝ)} =
    {x : Vec n | (∀ i : Fin n, i.val < r → x i = 0) ∧
      ∃ y : Fin n → ℤ, (V * D) *ᵥ rv y = x} := by
  change V * D * Vᵀ = 1 at he
  ext x
  simp only [Set.mem_ofPred_eq]
  apply and_congr_right
  intro hx
  have hp (z : Fin n → ℤ) :
      x ⬝ᵥ orthogonalTail r (V *ᵥ rv z) = (Vᵀ *ᵥ x) ⬝ᵥ rv z := by
    rw [mulVec_transpose, ← dotProduct_mulVec]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.val < r
    · simp [hx i h]
    · simp [orthogonalTail, h]
  constructor
  · intro h
    have hc (i : Fin n) : ∃ a : ℤ, (Vᵀ *ᵥ x) i = (a:ℝ) := by
      obtain ⟨a,ha⟩ := h (Pi.single i 1)
      have haxis : rv (Pi.single i 1) = axis i := by
        funext j
        by_cases hji : j = i <;> simp [hji]
      rw [hp,haxis,dot_axis] at ha
      exact ⟨a,ha⟩
    choose y hy using hc
    have hy' : rv y = Vᵀ *ᵥ x := funext fun i => (hy i).symm
    exact ⟨y,by rw [hy',mulVec_mulVec,he,one_mulVec]⟩
  · rintro ⟨y,hy⟩ z
    refine ⟨y ⬝ᵥ z,?_⟩
    rw [hp,← hy,mulVec_mulVec,mul_eq_one_comm.mp he,one_mulVec]
    simp [dotProduct]

/-- On the positive rank model the round trip is an integral isometry.
Its determinant is a unit, so the coordinates generate the full lattice. -/
theorem rank_model_surjective {G : Mat n n ℤ} {U : Mat n d ℤ} {P : Mat d n ℤ}
    (hd : (realMat (Uᵀ * G * U)).PosDef)
    (hP : Pᵀ * (Uᵀ * G * U) * P = G) : Function.Surjective P.mulVec := by
  let D := Uᵀ * G * U
  have hdet : D.det ≠ 0 := by
    have h : 0 < (realMat D).det := hd.det_pos
    rw [realMat_det] at h
    exact (show 0 < D.det by exact_mod_cast h).ne'
  have he : (P * U)ᵀ * D * (P * U) = D := by
    unfold D
    rw [combine_change,hP]
  have hs := congrArg Matrix.det he
  rw [det_mul,det_mul,det_transpose] at hs
  have hu : IsUnit (P * U).det := by
    have hsq : (P * U).det * (P * U).det = 1 := by
      apply mul_right_cancel₀ hdet
      rw [one_mul,mul_right_comm]
      exact hs
    exact ⟨⟨_,_,hsq,hsq⟩,rfl⟩
  intro y
  obtain ⟨v,hv⟩ := mulVec_surjective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hu) y
  exact ⟨U *ᵥ v,by rw [mulVec_mulVec,hv]⟩

/-- Even with redundant input columns, the image of the factor can be
chosen primitive in the output lattice. -/
theorem scaling_primitive_image (hd : 1 ≤ d) (a : Mode) (G : Mat n n ℤ)
    (hg : (realMat G).PosSemidef) (hr : (realMat G).rank = d)
    (s : ℤ) (hs : ↑(d * T d a) ≤ s) :
    ∃ B : Mat (H d a) n ℤ, Bᵀ * B = s • G ∧
      Module.IsTorsionFree ℤ ((Fin (H d a) → ℤ) ⧸ LinearMap.range B.mulVecLin) := by
  obtain ⟨r,U,P,hR,hU,hP⟩ := rank_model hg
  have he := hR.trans hr
  clear hR
  subst r
  have hs' : 0 < s := lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos hd (T_pos hd a)) hs
  have hD : (realMat (s • (Uᵀ * G * U))).PosDef := by
    rw [realMat_smul]
    exact hU.smul (by exact_mod_cast hs' : 0 < (s:ℝ))
  obtain ⟨A,hA,_,hfree⟩ := (large_primitive hd a hD (Or.inr ⟨s,_,hs,rfl⟩)).torsion_free
  refine ⟨A * P,by rw [pull_gram,hA,Matrix.mul_smul,Matrix.smul_mul,hP],?_⟩
  have hrange : LinearMap.range (A * P).mulVecLin = LinearMap.range A.mulVecLin := by
    ext x
    rw [LinearMap.mem_range,LinearMap.mem_range]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨P *ᵥ y,mulVec_mulVec y A P⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨y,rfl⟩ := rank_model_surjective hU hP z
      exact ⟨y,(mulVec_mulVec y A P).symm⟩
  rw [hrange]
  exact hfree

/-- The first failing rank agrees whether one ranges over all integral PSD
matrices or only over positive definite integral matrices of that size. -/
theorem failures_iff_posDef (s d : ℕ) :
    d ∈ failures s ↔ ∃ G : Mat d d ℤ, (realMat G).PosDef ∧
      ¬ ∃ (h : ℕ) (B : Mat h d ℤ), Bᵀ * B = (s:ℤ) • G := by
  constructor
  · rintro ⟨n,G,hg,hr,hf⟩
    obtain ⟨r,U,P,hR,hU,hP⟩ := rank_model hg
    have he := hR.trans hr
    clear hR
    subst r
    refine ⟨_,hU,?_⟩
    rintro ⟨h,B,hB⟩
    exact hf ⟨h,B * P,by rw [pull_gram,hB,Matrix.mul_smul,Matrix.smul_mul,hP]⟩
  · rintro ⟨G,hG,hf⟩
    exact ⟨d,G,hG.posSemidef,by simpa using rank_of_isUnit _ hG.isUnit,hf⟩

/-- Compression may also be charged to the actual rank of the input Gram. -/
theorem compress_rank {N : ℕ} (A : Mat N n ℤ) :
    HasGram (Aᵀ * A) (bound (realMat (Aᵀ * A)).rank) := by
  obtain ⟨r,U,P,hR,_,hP⟩ := rank_model (psd_gram A)
  rw [← hR]
  have hh := (compress (A * U)).pull P
  rwa [pull_gram,hP] at hh

end
end MordellWaring
