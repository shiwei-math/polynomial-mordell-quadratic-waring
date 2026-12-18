import MordellWaring.Singular

/-! The minimum and integral scaling hypotheses both bound every projected
dual minimum. In rank r the two inequalities used are μ^r ≤ r^r det D and
z^r det D ≤ r^r. -/
open Matrix
namespace MordellWaring
noncomputable section
variable {n d t : ℕ} {D V : Mat n n ℝ}

theorem primal_cube [NeZero n] (hd : D.PosDef) (he : normal V D = 1)
    {μ : ℝ} (hμ : 0 < μ) (hl : ∀ x : Fin n → ℤ, x ≠ 0 → μ ≤ qf D (rv x)) :
    μ^n ≤ (n:ℝ)^n * D.det := by
  let W := V * D
  have hw : Wᵀ * W = D := by
    unfold W
    rw [transpose_mul, hd.isHermitian.isSymm.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᵀ, ← dual_gram he, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hd.isUnit),
      Matrix.mul_one]
  have hv : IsUnit V := by
    apply (isUnit_iff_isUnit_det _).mpr
    apply isUnit_det_of_right_inverse (B := D * Vᵀ)
    rw [← Matrix.mul_assoc]; exact he
  have hh (x : Fin n → ℤ) (hx : x ≠ 0) : μ ≤ ∑ i, (W.mulVec (rv x) i)^2 := by
    have hh' := hl x hx
    rw [← hw,qf,← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at hh'
    simpa only [dotProduct,sq] using hh'
  have hc := cube_bound (V := W) (hv.mul hd.isUnit) hμ hh
  have he' : W.det ^ 2 = D.det := by
    have hr := congrArg Matrix.det hw
    rwa [det_mul,det_transpose,← sq] at hr
  rwa [he',Fintype.card_fin] at hc

theorem dual_cube {D V : Mat (n+1) (n+1) ℝ} (hd : D.PosDef)
    (he : normal V D = 1) (hr : Reduced V) :
    (z V 0)^(n+1) * D.det ≤ ((n+1:ℕ):ℝ)^(n+1) := by
  have hv : IsUnit V := by
    rw [isUnit_iff_isUnit_det]
    apply isUnit_det_of_right_inverse (B := D * Vᵀ)
    rw [← Matrix.mul_assoc]; exact he
  have hh (x : Fin (n+1) → ℤ) (hx : x ≠ 0) :
      z V 0 ≤ ∑ i, (V.mulVec (rv x) i)^2 := by
    rw [← norm_dual he]
    exact hr.first_min he x hx
  have hc := cube_bound hv (hr.z_pos 0) hh
  rw [Fintype.card_fin] at hc
  have hdet : V.det^2 * D.det = 1 := by
    have hq := congrArg Matrix.det he
    rw [normal,det_mul,det_mul,det_transpose,det_one] at hq
    linarith
  have hz := mul_le_mul_of_nonneg_right hc hd.det_pos.le
  rwa [mul_assoc _ (V.det ^ 2),hdet,mul_one] at hz

/-- Either hypothesis is inherited under restriction to any primitive part. -/
def Large (d t : ℕ) (G : Mat n n ℤ) : Prop :=
  (∀ x : Fin n → ℤ, x ≠ 0 → (d:ℝ)^2 * t ≤ qf (realMat G) (rv x)) ∨
  ∃ (s : ℤ) (G₀ : Mat n n ℤ), ↑(d*t) ≤ s ∧ G = s • G₀

theorem Large.change {G : Mat n n ℤ} (hl : Large d t G) {m : ℕ} (U : Mat n m ℤ)
    (hu : Function.Injective U.mulVec) : Large d t (Uᵀ * G * U) := by
  rcases hl with h|⟨s,G₀,hs,rfl⟩
  · left
    intro x hx
    rw [realMat_mul, realMat_mul,realMat_transpose,qf_congr,← rv_mulVec]
    apply h
    intro he; exact hx (hu (he.trans (mulVec_zero _).symm))
  · exact Or.inr ⟨s,Uᵀ * G₀ * U,hs,by rw [Matrix.mul_smul,Matrix.smul_mul]⟩

theorem Large.tail {G : Mat (n+1) (n+1) ℤ} (hl : Large d t G) : Large d t (tailM G) := by
  rcases hl with h|⟨s,G₀,hs,rfl⟩
  · left
    intro x hx
    have he : lead 0 x ≠ 0 := by
      intro he
      exact hx (funext fun j => by simpa using congrFun he j.succ)
    have hh := h _ he
    simpa [qf,dotProduct,mulVec,Fin.sum_univ_succ] using hh
  · exact Or.inr ⟨s,tailM G₀,hs,rfl⟩

@[simp] theorem realMat_smul (s : ℤ) (G : Mat n n ℤ) :
    realMat (s • G) = (s:ℝ) • realMat G := by
  ext; simp only [realMat_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]

theorem Large.det_bound [NeZero n] {G : Mat n n ℤ}
    (hl : Large d t G) (hn : n ≤ d) (ht : 0 < t)
    (hg : (realMat G).PosDef) (he : normal V (realMat G) = 1) :
    ((d:ℝ)*t)^n ≤ (realMat G).det := by
  have hd : 0 < d := (NeZero.pos n).trans_le hn
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rcases hl with h|⟨s,G₀,hs,rfl⟩
  · have hc := primal_cube hg he (by positivity) h
    apply le_of_mul_le_mul_left _ (pow_pos hd' n)
    rw [← mul_pow, ← mul_assoc, ← sq]
    exact hc.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) n) hg.det_pos.le)
  · have hsc : (d:ℝ)*t ≤ s := by exact_mod_cast hs
    have hpos : 0 < (s:ℝ) := lt_of_lt_of_le (by positivity) hsc
    have hx := hg.det_pos
    rw [realMat_smul,det_smul,Fintype.card_fin] at hx ⊢
    have h0 := pos_of_mul_pos_right hx (pow_pos hpos n).le
    rw [realMat_det] at h0
    have h1 : 1 ≤ G₀.det := by
      have : 0 < G₀.det := by exact_mod_cast h0
      omega
    apply (pow_le_pow_left₀ (by positivity) hsc n).trans
    exact le_mul_of_one_le_right (pow_pos hpos _).le (by rw [realMat_det]; exact_mod_cast h1)

theorem Large.all_short {G : Mat n n ℤ} (hl : Large d t G) (hn : n ≤ d) (ht : 0 < t)
    (hg : (realMat G).PosDef) (he : normal V (realMat G) = 1) (hr : Reduced V) :
    ∀ i, (t:ℝ) * z V i ≤ 1 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i
    cases i using Fin.cases with
    | zero =>
      have hdet := hl.det_bound hn ht hg he
      have hz := dual_cube hg he hr
      have hd : 0 < d := by omega
      have hs := (mul_le_mul_of_nonneg_left hdet (pow_pos (hr.z_pos 0) (n+1)).le).trans hz
      rw [← mul_pow] at hs
      have hw := le_of_pow_le_pow_left₀ (Nat.succ_ne_zero n) (by positivity) hs
      apply le_of_mul_le_mul_left _ (by exact_mod_cast hd : 0 < (d:ℝ))
      have hl' : ((n+1:ℕ):ℝ) ≤ d := by exact_mod_cast hn
      linarith
    | succ i =>
      have eqTail : realMat (tailM G) = tailM (realMat G) := rfl
      have hpos : (realMat (tailM G)).PosDef := by
        rw [eqTail]
        exact hg.submatrix (Fin.succ_injective _)
      have he' : normal (tailM V) (realMat (tailM G)) = 1 := by
        rw [eqTail]
        exact tail_normal_one hr.upper he
      exact ih (V := tailM V) (G := tailM G) hl.tail (Nat.le_of_succ_le hn) hpos he' hr.tail i

theorem T_pos (hd : 1 ≤ d) (a : Mode) : 0 < T d a := by
  obtain ⟨_,_,_,_,_,h,_⟩ := mode_parameters hd a
  exact (M_pos hd a).trans_le h

theorem large_primitive (hd : 1 ≤ d) (a : Mode) {G : Mat d d ℤ}
    (hg : (realMat G).PosDef) (hl : Large d (T d a) G) : PrimitiveGram G (H d a) := by
  obtain ⟨U,V,hU,hV,hr⟩ := dual_flag hg
  have h' := hl.change U (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hU))
  have hs := h'.all_short le_rfl (T_pos hd a) (pd_change hg hU) hV hr
  exact PrimitiveGram.change hU (embedding_of_reduced hd a
    (symm_change (int_symm hg.isHermitian.isSymm) _) hV hr hs)

theorem large_minimum (hd : 1 ≤ d) (a : Mode) (G : Mat d d ℤ)
    (hg : (realMat G).PosDef)
    (hmin : ∀ x : Fin d → ℤ, x ≠ 0 → (↑(d^2*T d a) : ℤ) ≤ x ⬝ᵥ G *ᵥ x) :
    PrimitiveGram G (H d a) := by
  apply large_primitive hd a hg
  left
  intro x hx
  rw [rv_qf]
  exact_mod_cast hmin x hx

theorem scaling (hd : 1 ≤ d) (a : Mode) {n : ℕ} (G : Mat n n ℤ)
    (hg : (realMat G).PosSemidef) (hr : (realMat G).rank = d)
    (s : ℤ) (hs : ↑(d * T d a) ≤ s) :
    ∃ h ≤ H d a, ∃ B : Mat h n ℤ, Bᵀ * B = s • G := by
  obtain ⟨r,U,P,hR,hU,hP⟩ := rank_model hg
  have he := hR.trans hr
  clear hR
  subst r
  have hs' : 0 < s := lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos hd (T_pos hd a)) hs
  have hD : (realMat (s • (Uᵀ * G * U))).PosDef := by
    rw [realMat_smul]
    exact hU.smul (by exact_mod_cast hs' : 0 < (s:ℝ))
  obtain ⟨A,hA,_⟩ := large_primitive hd a hD (Or.inr ⟨s,_,hs,rfl⟩)
  refine ⟨_,le_rfl,A * P,?_⟩
  rw [pull_gram, hA, Matrix.mul_smul, Matrix.smul_mul, hP]

private theorem zero_rank_gram {G : Mat n n ℤ} (hg : (realMat G).PosSemidef)
    (hr : (realMat G).rank = 0) : G = 0 := by
  obtain ⟨r,U,P,hR,_,hP⟩ := rank_model hg
  have he := hR.trans hr
  clear hR
  subst r
  rw [← hP]
  ext i j; simp [Matrix.mul_apply]

/-- Every failing rank satisfies the strict bound, hence so does the first one. -/
theorem failing_rank {s : ℕ} (hs : 1 ≤ s) (G : Mat n n ℤ)
    (hg : (realMat G).PosSemidef)
    (hf : ¬ ∃ (h : ℕ) (B : Mat h n ℤ), Bᵀ * B = (s : ℤ) • G) :
    (1/64:ℝ) * Real.sqrt ((s:ℝ)/L s) < ((realMat G).rank : ℝ) := by
  let r := (realMat G).rank
  have hr : 1 ≤ r := by
    by_contra! h
    have he := zero_rank_gram hg (show r = 0 by omega)
    exact hf ⟨0,0,by rw [he]; simp⟩
  have hb : s < bound r := by
    by_contra! h
    have he : r * T r .small = bound r := M_small_eq r
    obtain ⟨h',_,B,hB⟩ := scaling hr .small G hg rfl s
      (by rw [he]; exact_mod_cast h)
    exact hf ⟨h',B,hB⟩
  have hLs := L_pos hs
  have hu : s < 4096 * r^2 * L s := by
    rcases le_total r s with h|h
    · exact hb.trans_le (Nat.mul_le_mul_left _ (L_mono h))
    · have ht : r < 4096 * r^2 := by nlinarith
      exact lt_of_le_of_lt h (ht.trans_le (Nat.le_mul_of_pos_right _ hLs))
  have hl : 0 < (L s : ℝ) := by exact_mod_cast hLs
  have hl' : (s:ℝ)/L s < (64*(r:ℝ))^2 := by
    rw [div_lt_iff₀ hl]
    have h' : (s:ℝ) < 4096 * (r:ℝ)^2 * L s := by exact_mod_cast hu
    linarith
  have hsqrt := (Real.sqrt_lt (by positivity) (by positivity)).mpr hl'
  change _ < (r:ℝ)
  linarith

theorem large_and_scaling_checked : Spec.large_minimum_and_scaling_embedding :=
  ⟨fun _ hd a G => large_minimum hd a G, fun _ hd a _ G => scaling hd a G,
    fun _ hs _ G => failing_rank hs G⟩

end
end MordellWaring
