import MordellWaring.Active

/-! The two sets of numerical parameters, with integer powers in place of
real logarithms or approximate roots. -/
namespace MordellWaring
noncomputable section

variable {d : ℕ}

theorem L_pos (hd : 1 ≤ d) : 1 ≤ L d :=
  Nat.clog_pos (by decide : 1 < 2) (by omega)

theorem L_mono : Monotone L := fun _ _ h => Nat.clog_mono_right _ (by omega)

theorem M_lower (hd : 1 ≤ d) (a : Mode) : 4096 * d ≤ M d a := by
  cases a with
  | small => exact Nat.le_mul_of_pos_right _ (L_pos hd)
  | linear t ht =>
    rw [M]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ ht)

theorem M_pos (hd : 1 ≤ d) (a : Mode) : 0 < M d a :=
  lt_of_lt_of_le (by omega) (M_lower hd a)

theorem H_upper (d : ℕ) (a : Mode) : 64 * H d a ≤ M d a := by
  cases a with
  | small => simp only [H,M]; exact le_of_eq (by ring)
  | linear t ht =>
    simp only [H,M]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right d (by omega)

theorem reserve_pos (hd : 1 ≤ d) (a : Mode) {k : ℕ} (hk : k ≤ H d a) :
    0 < reserve (M d a) k := by
  have hm : (0 : ℝ) < M d a := by exact_mod_cast M_pos hd a
  have hh : 64 * (k : ℝ) ≤ M d a := by
    exact_mod_cast (Nat.mul_le_mul_left 64 hk).trans (H_upper d a)
  rw [reserve, sub_pos, ← mul_div_assoc, div_lt_iff₀ hm]
  linarith

theorem M_small_eq (d : ℕ) : d * M d .small = bound d := by
  rw [M,bound]; ring

theorem M_small_mono : Monotone (fun d => M d .small) :=
  fun _ _ h => Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (L_mono h)

theorem bound_mono : Monotone bound := by
  intro d e h
  rw [← M_small_eq, ← M_small_eq]
  exact Nat.mul_le_mul h (M_small_mono h)

theorem H_small_le (hd : 1 ≤ d) : H d .small ≤ bound d := by
  rw [← M_small_eq]
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 64)).trans
    ((H_upper d .small).trans (Nat.le_mul_of_pos_left _ hd))

private theorem B₀_spec {m t : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (ht : 1 ≤ t) :
    2 ≤ B₀ d m t ∧ 4*m*d ≤ (B₀ d m t ^ 2)^t := by
  have hmd : 4 ≤ 4*m*d := le_trans (Nat.le_mul_of_pos_right _ hm) (Nat.le_mul_of_pos_right _ hd)
  have hn : {b : ℕ | 4*m*d ≤ (b^2)^t}.Nonempty := by
    refine ⟨4*m*d, ?_⟩
    change 4*m*d ≤ ((4*m*d)^2)^t
    rw [← pow_mul]
    exact Nat.le_self_pow (by omega) _
  have hb : 4*m*d ≤ (B₀ d m t ^ 2)^t := Nat.sInf_mem hn
  refine ⟨?_,hb⟩
  by_contra! h
  have he := Nat.pow_le_pow_left (Nat.pow_le_pow_left (show B₀ d m t ≤ 1 by omega) 2) t
  simp only [one_pow] at he
  omega

/-- The radix floor B and common exponent t in the digit budget. -/
theorem mode_parameters (hd : 1 ≤ d) (a : Mode) :
    ∃ B t : ℕ, 2 ≤ B ∧ 4 * M d a * d ≤ (B ^ 2)^t ∧ 5*(2+t)*d ≤ H d a ∧
      M d a ≤ T d a ∧ (B = 2 ∨ M d a * B^2 ≤ T d a) := by
  cases a with
  | small =>
    refine ⟨2, 7 + 2*L d, le_rfl, ?_, ?_, le_rfl, Or.inl rfl⟩
    · have h1 : d ≤ 2 ^ L d :=
        (by omega : d ≤ 2*d).trans (Nat.le_pow_clog (by decide) (2*d))
      have h2 : L d ≤ 2 ^ L d := le_of_lt (Nat.lt_two_pow_self)
      have h3 : 1 ≤ 2 ^ L d := hd.trans h1
      rw [M, ← pow_mul, show 2*(7+2*L d) = 14 + 4*L d by ring,
        pow_add, mul_comm 4 (L d), pow_mul]
      calc
        _ ≤ 4 * (4096 * 2 ^ L d * 2 ^ L d) * 2 ^ L d :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2)) h1
        _ ≤ 4 * (4096 * 2 ^ L d * 2 ^ L d) * 2 ^ L d * 2 ^ L d :=
          Nat.le_mul_of_pos_right _ h3
        _ = _ := by ring
    · rw [H, mul_right_comm 64]
      have hl := L_pos hd
      exact Nat.mul_le_mul_right _ (by omega)
  | linear t ht =>
    obtain ⟨hb,hs⟩ := B₀_spec hd (M_pos hd (.linear t ht)) ht
    refine ⟨_, t, hb, hs, ?_, ?_, Or.inr le_rfl⟩
    · rw [H, add_comm 2]
    · rw [T]
      exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)

end
end MordellWaring
