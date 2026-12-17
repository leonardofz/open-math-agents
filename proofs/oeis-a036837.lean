import OMAStatements.S_oeis_a036837
open OMA.S_oeis_a036837 PowerSeries

-- Credit: @agchua (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a036837.main := by
  have chQ (n : ℕ) (hn : 4 ≤ n) : ((n.choose 5 : ℕ) : ℚ) * ((n : ℚ) + 1) = (((n + 1).choose 5 : ℕ) : ℚ) * ((n : ℚ) - 4) := by
    have h := Nat.choose_mul_succ_eq n 5
    rw [show n + 1 - 5 = n - 4 by omega] at h
    have h' := congrArg (Nat.cast (R := ℚ)) h
    push_cast [Nat.cast_sub hn] at h'; linear_combination h'
  have prodQ (n : ℕ) (hn : 5 ≤ n) : ((n.choose 5 : ℕ) : ℚ) * 120 =
      (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) := by
    induction n, hn using Nat.le_induction with
    | base => norm_num [Nat.choose_self]
    | succ k hk ih =>
      have hK : (5 : ℚ) ≤ k := by exact_mod_cast hk
      apply mul_right_cancel₀ (by linarith : (k : ℚ) - 4 ≠ 0)
      push_cast; linear_combination (-120 : ℚ) * chQ k (by omega) + ((k : ℚ) + 1) * ih
  have closed (n : ℕ) (hn : 7 ≤ n) : 5 * a n = ((n.choose 5 : ℕ) : ℤ) - ((n / 5 : ℕ) : ℤ) := by
    induction n, hn using Nat.le_induction with
    | base =>
      have h7 : a 7 = 4 := by
        show L 7 (7 - 5) (7 - 6) = 4
        rw [show (7 : ℕ) - 6 = 0 + 1 from rfl, L.eq_2, L.eq_1, Int.ceil_eq_iff]; norm_num
      rw [h7, show Nat.choose 7 5 = 21 by decide]; norm_num
    | succ k hk ih =>
      have luc : (5 : ℤ) ∣ (((k + 1).choose 5 : ℕ) : ℤ) - (((k + 1) / 5 : ℕ) : ℤ) := by
        have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
        have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := k + 1) (k := 5) (p := 5)
        rw [Nat.mod_self, Nat.div_self (by decide), Nat.choose_zero_right, Nat.choose_one_right, one_mul] at h
        exact_mod_cast Nat.modEq_iff_dvd.1 h.symm
      obtain ⟨z, hz⟩ := luc
      have hK : (7 : ℚ) ≤ k := by exact_mod_cast hk
      have hpos : (0 : ℚ) < (k : ℚ) - 4 := by linarith
      have hA : 5 * (a k : ℚ) = ((k.choose 5 : ℕ) : ℚ) - ((k / 5 : ℕ) : ℚ) := by exact_mod_cast ih
      have hZ : (((k + 1).choose 5 : ℕ) : ℚ) - (((k + 1) / 5 : ℕ) : ℚ) = 5 * (z : ℚ) := by exact_mod_cast hz
      set W : ℚ := ((k : ℚ) - 4) * z - ((k : ℚ) + 1) * a k
      have hW : 5 * W = ((k : ℚ) + 1) * ((k / 5 : ℕ) : ℚ) - ((k : ℚ) - 4) * (((k + 1) / 5 : ℕ) : ℚ) := by
        dsimp [W]; linear_combination (-((k : ℚ) - 4)) * hZ - ((k : ℚ) + 1) * hA - chQ k (by omega)
      have hD : 0 ≤ 5 * W ∧ 5 * W < 5 * ((k : ℚ) - 4) := by
        rw [hW]
        rcases (by omega : ((k + 1) / 5 = k / 5 + 1 ∧ k = 5 * (k / 5) + 4) ∨ ((k + 1) / 5 = k / 5 ∧ 5 * (k / 5) ≤ k)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1]; have h2' : (k : ℚ) = 5 * ((k / 5 : ℕ) : ℚ) + 4 := by exact_mod_cast h2
          rw [show ((k : ℚ) + 1) * ((k / 5 : ℕ) : ℚ) - ((k : ℚ) - 4) * ((k / 5 + 1 : ℕ) : ℚ) = 0 by push_cast; linear_combination -h2']
          exact ⟨le_rfl, by linarith⟩
        · rw [h1]; have h2' : 5 * ((k / 5 : ℕ) : ℚ) ≤ k := by exact_mod_cast h2
          have : (0 : ℚ) ≤ ((k / 5 : ℕ) : ℚ) := Nat.cast_nonneg _
          rw [show ((k : ℚ) + 1) * ((k / 5 : ℕ) : ℚ) - ((k : ℚ) - 4) * ((k / 5 : ℕ) : ℚ) = 5 * ((k / 5 : ℕ) : ℚ) by ring]
          constructor <;> linarith
      have hstep : a (k + 1) = ⌈((k : ℚ) + 1) / ((k : ℚ) - 4) * (a k : ℚ)⌉ := by
        show L (k + 1) (k + 1 - 5) (k + 1 - 6) = ⌈((k : ℚ) + 1) / ((k : ℚ) - 4) * (L k (k - 5) (k - 6) : ℚ)⌉
        rw [show k + 1 - 6 = (k - 6) + 1 by omega, show k + 1 - 5 = k - 4 by omega, L.eq_2,
          show k - 4 - 1 = k - 5 by omega, Nat.add_sub_cancel,
          show ((k - 4 : ℕ) : ℚ) = (k : ℚ) - 4 by rw [Nat.cast_sub (by omega), Nat.cast_ofNat], Nat.cast_add_one]
      have hceil : ⌈((k : ℚ) + 1) / ((k : ℚ) - 4) * (a k : ℚ)⌉ = z := by
        rw [Int.ceil_eq_iff, div_mul_eq_mul_div, lt_div_iff₀ hpos, div_le_iff₀ hpos]
        dsimp [W] at hD; constructor <;> linarith
      rw [hstep, hceil]; exact hz.symm
  let G (n : ℕ) : ℚ := ((n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) / 120 - ((n / 5 : ℕ) : ℚ)) / 5
  have aF (n : ℕ) (hn : 7 ≤ n) : (a n : ℚ) = G n := by
    have h1' : 5 * (a n : ℚ) = ((n.choose 5 : ℕ) : ℚ) - ((n / 5 : ℕ) : ℚ) := by exact_mod_cast closed n hn
    dsimp [G]; linear_combination h1' / 5 + prodQ n (by omega) / 600
  let f (n : ℕ) : ℚ := if 7 ≤ n then (a n : ℚ) else 0
  have e : mk f * ((X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (X - 1) ^ 6) =
      mk f - C 5 * (mk f * X ^ 1) + C 10 * (mk f * X ^ 2) - C 10 * (mk f * X ^ 3) + C 5 * (mk f * X ^ 4) -
      C 2 * (mk f * X ^ 5) + C 5 * (mk f * X ^ 6) - C 10 * (mk f * X ^ 7) + C 10 * (mk f * X ^ 8) -
      C 5 * (mk f * X ^ 9) + mk f * X ^ 10 := by simp only [map_ofNat]; ring
  have e2 : (X ^ 7 * (4 - X ^ 9 + 5 * X ^ 8 - 10 * X ^ 7 + 10 * X ^ 6 - 5 * X ^ 5 +
      2 * X ^ 4 - 5 * X ^ 3 + 10 * X ^ 2 - 9 * X) : PowerSeries ℚ) =
      C 4 * X ^ 7 - C 9 * X ^ 8 + C 10 * X ^ 9 - C 5 * X ^ 10 + C 2 * X ^ 11 - C 5 * X ^ 12 +
      C 10 * X ^ 13 - C 10 * X ^ 14 + C 5 * X ^ 15 - X ^ 16 := by simp only [map_ofNat]; ring
  change mk f * _ = _; rw [e, e2]; ext m
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C, coeff_X_pow]
  rcases Nat.lt_or_ge m 17 with hm | hm
  · rcases Nat.lt_or_ge m 7 with hm7 | hm7
    · interval_cases m <;> norm_num [f]
    · have hv (n : ℕ) (hn : 7 ≤ n) : f n = G n := by simp [f, hn, aF n hn]
      interval_cases m <;> norm_num [hv 7 (by decide), hv 8 (by decide), hv 9 (by decide),
        hv 10 (by decide), hv 11 (by decide), hv 12 (by decide), hv 13 (by decide),
        hv 14 (by decide), hv 15 (by decide), hv 16 (by decide), f, G]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 17 := ⟨m - 17, by omega⟩
    simp (disch := omega) only [if_pos, if_neg]
    simp (disch := omega) only [f, show k + 17 - 1 = k + 16 by omega, show k + 17 - 2 = k + 15 by omega,
      show k + 17 - 3 = k + 14 by omega, show k + 17 - 4 = k + 13 by omega,
      show k + 17 - 5 = k + 12 by omega, show k + 17 - 6 = k + 11 by omega,
      show k + 17 - 7 = k + 10 by omega, show k + 17 - 8 = k + 9 by omega,
      show k + 17 - 9 = k + 8 by omega, show k + 17 - 10 = k + 7 by omega, if_pos, aF]
    dsimp [G]
    rw [show (k + 17) / 5 = (k + 12) / 5 + 1 by omega, show (k + 16) / 5 = (k + 11) / 5 + 1 by omega,
      show (k + 15) / 5 = (k + 10) / 5 + 1 by omega, show (k + 14) / 5 = (k + 9) / 5 + 1 by omega,
      show (k + 13) / 5 = (k + 8) / 5 + 1 by omega, show (k + 12) / 5 = (k + 7) / 5 + 1 by omega]
    push_cast; ring
