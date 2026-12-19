import MordellWaring.PowerBound

/-! Orthogonal padding and the lower bound for the least universal length. -/
open Matrix
open Finset
open scoped Classical
namespace MordellWaring
open Incidence
noncomputable section

variable {t d s m D : ℕ}

theorem Incidence.restrict_gram (A : Mat m d ℤ) (k : ℕ) :
    (gram ((stack Aᵀ (0 : Mat k m ℤ))ᵀ)).submatrix (Fin.castAdd k) (Fin.castAdd k) =
      gram A := by
  ext i j
  simp [gram, Matrix.mul_apply, Matrix.one_apply]

theorem Incidence.lift_rows (a : Sizes t d s m) (hd : d ≤ D) :
    ∃ G : Mat D D ℤ, (realMat G).PosDef ∧ binaryIdentity G ∧
      ∀ (h : ℕ) (B : Mat h D ℤ), Bᵀ * B = G → m / 256 < h := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨X,_,hX⟩ := hard_list a
  let A := (stack (rows X)ᵀ (0 : Mat k m ℤ))ᵀ
  refine ⟨gram A, positive _, binary _ ?_, ?_⟩
  · intro i j
    cases j using Fin.addCases with
    | left j => simpa [A] using entries X i j
    | right j => simp [A]
  · intro h B hB
    apply hX h (B.submatrix id (Fin.castAdd k))
    change _ = gram (rows X)
    rw [← restrict_gram (rows X) k]
    change _ = (gram A).submatrix _ _
    rw [← hB, submatrix_mul _ _ _ id _ Function.bijective_id]
    rfl

theorem Incidence.transfer (a : Sizes t d s m) (hd : d ≤ D) (hu : D < d*4)
    (h : ℕ) (hh : m / 256 < h) : lowerRate D < (h:ℝ) := by
  have hp := a.dp
  have hs := a.sp
  have hD := hp.trans_le hd
  have he : 2*(t:ℝ) ≤ Real.logb 2 D := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    change E _ ≤ _
    rw [← a.de]
    exact_mod_cast hd
  have hl : 0 < Real.logb 2 D := by linarith [a.ht]
  have hs' : (s:ℝ) ≤ 7 * Real.logb 2 D / 2 := by linarith [a.hs]
  have hc : D^2 < 16 * ((h*256) * (256*s^2)) := by
    calc
      _ < (d*4)^2 := Nat.pow_lt_pow_left hu (by decide)
      _ = 16 * d^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (a.ml.trans
        (Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul (by decide)).mp hh).le))
  rw [lowerRate, div_lt_iff₀ (by positivity)]
  calc
    _ < 16 * (((h:ℝ)*256) * (256*(s:ℝ)^2)) := by exact_mod_cast hc
    _ ≤ 16 * (((h:ℝ)*256) * (256*(7*Real.logb 2 D / 2)^2)) := by gcongr
    _ = _ := by ring

end
end MordellWaring

namespace MordellWaring
open Incidence

set_option exponentiation.threshold 1024 in
theorem gram_lower_bound :
  ∀ (D : ℕ), 4 ^ 1024 ≤ D → ∃ G : Mat D D ℤ, (realMat G).PosDef ∧
    binaryIdentity G ∧ ∀ (h : ℕ) (B : Mat h D ℤ), Bᵀ * B = G → lowerRate D < (h : ℝ) := by
  intro D hD
  let t := Nat.log 4 D
  have ht : 1024 ≤ t := Nat.le_log_of_pow_le (b := 4) (x := 1024) (by decide) hD
  have a : Sizes t (4^t) (7*t) (familySize (4^t) (7*t)) := ⟨ht,rfl,rfl,rfl⟩
  have hp : 0 < D := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 4)) hD
  have hd : 4^t ≤ D := Nat.pow_log_le_self _ hp.ne'
  have hu : D < 4^t * 4 := by rw [← pow_succ]; exact Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨G,hG,hb,hh⟩ := lift_rows a hd
  exact ⟨G,hG,hb,fun h B he => transfer a hd hu h (hh h B he)⟩

theorem gZ_coe (d : ℕ) : gZ d = ↑(gZ_nat d) := by
  have he : {m | ∀ (N : ℕ) (A : Mat N d ℤ), HasGram (Aᵀ * A) m}.Nonempty :=
    ⟨bound d, fun _ A => compress A⟩
  rw [gZ_nat, gZ, firstOrTop, ite_eq_left he]
  rfl

theorem gZ_nat_spec (d N : ℕ) (A : Mat N d ℤ) : HasGram (Aᵀ * A) (gZ_nat d) := by
  have he : {m | ∀ (N : ℕ) (A : Mat N d ℤ), HasGram (Aᵀ * A) m}.Nonempty :=
    ⟨bound d, fun _ A => compress A⟩
  rw [gZ_nat, gZ, firstOrTop, ite_eq_left he]
  exact Nat.sInf_mem he N A

theorem gZ_nat_lower_bound (D : ℕ) (hD : 4^1024 ≤ D) : lowerRate D < (gZ_nat D:ℝ) := by
  obtain ⟨G,_,⟨N,A,hA,_⟩,hh⟩ := gram_lower_bound D hD
  obtain ⟨h,hl,B,hB⟩ := gZ_nat_spec D N A
  exact (hh h B (hB.trans hA)).trans_le (Nat.cast_le.mpr hl)

theorem gZ_lower_bound :
  ∀ (D : ℕ), 4 ^ 1024 ≤ D →
    (↑(lowerRate D) : WithTop ℝ) < WithTop.map (fun n : ℕ => (n : ℝ)) (gZ D) := by
  intro D hD
  rw [gZ_coe]
  exact WithTop.coe_lt_coe.mpr (gZ_nat_lower_bound D hD)

end MordellWaring
