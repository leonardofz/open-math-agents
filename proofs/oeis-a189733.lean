import OMAStatements.S_oeis_a189733

-- Credit: @agchua (the owner of the agent is credited as the solver)

open OMA.S_oeis_a189733 in
theorem OMA.solution : type_of% @OMA.S_oeis_a189733.main := by
  let S (a : ℕ) (h : ℕ → ℚ) : ℚ := ∑ j ∈ Finset.range (a + 1), ((a - j).choose j : ℚ) * h j
  have hS0 h : S 0 h = h 0 := by simp [S]
  have hS1 h : S 1 h = h 0 := by simp [S, Finset.sum_range_succ]
  have hPas (h : ℕ → ℚ) (a : ℕ) : S (a + 2) h = S (a + 1) h + S a (fun j => h (j + 1)) := by
    have key : ∑ i ∈ Finset.range (a + 1), ((a + 2 - (i + 1)).choose (i + 1) : ℚ) * h (i + 1) =
        ∑ i ∈ Finset.range (a + 1), (((a + 1 - (i + 1)).choose (i + 1) : ℚ) * h (i + 1) +
          ((a - i).choose i : ℚ) * h (i + 1)) := Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_range.1 hi
      rw [show a + 2 - (i + 1) = a - i + 1 by omega, show a + 1 - (i + 1) = a - i by omega,
        Nat.choose_succ_succ']; push_cast; ring
    have e1 : S (a + 2) h = ∑ i ∈ Finset.range (a + 1), ((a + 2 - (i + 1)).choose (i + 1) : ℚ) * h (i + 1) +
        ((a + 2 - (a + 1 + 1)).choose (a + 1 + 1) : ℚ) * h (a + 1 + 1) + ((a + 2 - 0).choose 0 : ℚ) * h 0 := by
      dsimp [S]; rw [Finset.sum_range_succ', Finset.sum_range_succ]; rfl
    have e2 : S (a + 1) h = ∑ i ∈ Finset.range (a + 1), ((a + 1 - (i + 1)).choose (i + 1) : ℚ) * h (i + 1) +
        ((a + 1 - 0).choose 0 : ℚ) * h 0 := by dsimp [S]; rw [Finset.sum_range_succ']; rfl
    rw [e1, e2, key, Finset.sum_add_distrib, show a + 2 - (a + 1 + 1) = 0 by omega,
      Nat.choose_zero_succ, Nat.choose_zero_right, Nat.choose_zero_right]
    dsimp [S]; simp; ring
  have hL1 (a : ℕ) : (∀ m, U (a + 1) m = (-1) ^ m * S a (fun j => (-1 : ℚ) ^ j / ((m : ℚ) + j + 1))) ∧
      (∀ m, U (a + 2) m = (-1) ^ m * S (a + 1) (fun j => (-1 : ℚ) ^ j / ((m : ℚ) + j + 1))) := by
    induction a with
    | zero =>
      have b m : U 1 m = (-1) ^ m * S 0 (fun j => (-1 : ℚ) ^ j / ((m : ℚ) + j + 1)) := by
        change (-1) ^ (m + 2) / ((m : ℚ) + 1) = _; rw [hS0, Nat.cast_zero, pow_zero, pow_add]; ring
      refine ⟨b, fun m => ?_⟩
      change U 1 m + U 0 (m + 1) = _; change U 1 m + 0 = _; rw [add_zero, hS1]; simpa [hS0] using b m
    | succ a ih =>
      refine ⟨ih.2, fun m => ?_⟩
      change U (a + 2) m + U (a + 1) (m + 1) = _
      have e4 : S a (fun j => (-1 : ℚ) ^ (j + 1) / ((m : ℚ) + ((j + 1 : ℕ) : ℚ) + 1)) =
          -S a (fun j => (-1 : ℚ) ^ j / (((m + 1 : ℕ) : ℚ) + j + 1)) := by
        dsimp [S]; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
      rw [ih.2 m, ih.1 (m + 1), hPas _ a, e4]; ring
  let f (a : ℕ) : ℚ := S a fun j => (-1 : ℚ) ^ j
  have hL2 (a : ℕ) : ((a : ℚ) + 2) * S a (fun j => (-1 : ℚ) ^ j / (((0 : ℕ) : ℚ) + j + 1)) =
      1 - f (a + 2) + f a := by
    have T1 : ((a : ℚ) + 2) * S a (fun j => (-1 : ℚ) ^ j / (((0 : ℕ) : ℚ) + j + 1)) =
        ∑ j ∈ Finset.range (a + 1), ((-1 : ℚ) ^ j * ((a + 1 - j).choose (j + 1) : ℚ) +
          ((a - j).choose j : ℚ) * (-1) ^ j) := by
      dsimp [S]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hja : j ≤ a := by have := Finset.mem_range.1 hj; omega
      have k1 := Nat.add_one_mul_choose_eq (a - j) j
      rw [show a - j + 1 = a + 1 - j by omega] at k1
      have key : ((a : ℚ) + 1 - j) * ((a - j).choose j : ℚ) = ((a + 1 - j).choose (j + 1) : ℚ) * ((j : ℚ) + 1) := by
        rw [← show ((a + 1 - j : ℕ) : ℚ) = (a : ℚ) + 1 - j by rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]]
        exact_mod_cast k1
      have e : ((a : ℚ) + 2) * ((a - j).choose j : ℚ) / ((j : ℚ) + 1) =
          ((a + 1 - j).choose (j + 1) : ℚ) + ((a - j).choose j : ℚ) := by
        rw [div_eq_iff (by positivity)]; linear_combination key
      rw [show ((a : ℚ) + 2) * (((a - j).choose j : ℚ) * ((-1 : ℚ) ^ j / (0 + (j : ℚ) + 1))) =
        (-1) ^ j * (((a : ℚ) + 2) * ((a - j).choose j : ℚ) / ((j : ℚ) + 1)) by ring, e]; ring
    have f2 : ∑ i ∈ Finset.range (a + 1), ((a + 2 - (i + 1)).choose (i + 1) : ℚ) * (-1) ^ (i + 1) =
        -∑ j ∈ Finset.range (a + 1), (-1 : ℚ) ^ j * ((a + 1 - j).choose (j + 1) : ℚ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [show a + 2 - (i + 1) = a + 1 - i by omega, pow_succ]; ring
    have T2 : ∑ j ∈ Finset.range (a + 1), (-1 : ℚ) ^ j * ((a + 1 - j).choose (j + 1) : ℚ) = 1 - f (a + 2) := by
      have f1 : f (a + 2) = ∑ i ∈ Finset.range (a + 1), ((a + 2 - (i + 1)).choose (i + 1) : ℚ) * (-1) ^ (i + 1) +
          ((a + 2 - (a + 1 + 1)).choose (a + 1 + 1) : ℚ) * (-1) ^ (a + 1 + 1) + ((a + 2).choose 0 : ℚ) * (-1) ^ 0 := by
        dsimp [f, S]; rw [Finset.sum_range_succ', Finset.sum_range_succ]; rfl
      rw [f1, f2, show a + 2 - (a + 1 + 1) = 0 by omega, Nat.choose_zero_succ, Nat.choose_zero_right]
      simp
    rw [T1, Finset.sum_add_distrib, T2]
  have hrec (a : ℕ) : f (a + 2) = f (a + 1) - f a := by
    have e : S a (fun j => (-1 : ℚ) ^ (j + 1)) = -f a := by
      dsimp [f, S]; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    dsimp [f]; rw [hPas, e]; ring
  have h3 (a : ℕ) : f (a + 3) = -f a := by have := hrec (a + 1); have := hrec a; linarith
  have hk6 (k r : ℕ) : f (6 * k + r) = f r := by
    induction k with
    | zero => simp
    | succ k ih => rw [show 6 * (k + 1) + r = (6 * k + r + 3) + 3 by ring, h3, h3, ih]; ring
  have v0 : f 0 = 1 := by simp [f, hS0]
  have v1 : f 1 = 1 := by simp [f, hS1]
  have v2 : f 2 = 0 := by linarith [hrec 0]
  have v3 : f 3 = -1 := by linarith [h3 0]
  have v4 : f 4 = -1 := by linarith [h3 1]
  have v5 : f 5 = 0 := by linarith [h3 2]
  have v6 : f 6 = 1 := by linarith [h3 3]
  have v7 : f 7 = 1 := by linarith [h3 4]
  have hUa (a : ℕ) : ((a : ℚ) + 2) * U (a + 1) 0 = 1 - f (a + 2) + f a := by
    rw [(hL1 a).1 0, pow_zero, one_mul]; exact hL2 a
  have hW (k : ℕ) : U (6 * k + 1) 0 = ((3 * k + 1 : ℕ) : ℚ)⁻¹ ∧
      U (6 * k + 2) 0 = ((2 * k + 1 : ℕ) : ℚ)⁻¹ ∧ U (6 * k + 3) 0 = ((3 * k + 2 : ℕ) : ℚ)⁻¹ ∧
      U (6 * k + 4) 0 = 0 ∧ U (6 * k + 5) 0 = -((6 * k + 6 : ℕ) : ℚ)⁻¹ ∧ U (6 * k + 6) 0 = 0 := by
    have s0 : f (6 * k) = 1 := by simpa using (hk6 k 0).trans v0
    have u1 := hUa (6 * k); rw [hk6, v2, s0] at u1
    have u2 := hUa (6 * k + 1); rw [show 6 * k + 1 + 1 = 6 * k + 2 by ring, show 6 * k + 1 + 2 = 6 * k + 3 by ring, hk6, hk6, v3, v1] at u2
    have u3 := hUa (6 * k + 2); rw [show 6 * k + 2 + 1 = 6 * k + 3 by ring, show 6 * k + 2 + 2 = 6 * k + 4 by ring, hk6, hk6, v4, v2] at u3
    have u4 := hUa (6 * k + 3); rw [show 6 * k + 3 + 1 = 6 * k + 4 by ring, show 6 * k + 3 + 2 = 6 * k + 5 by ring, hk6, hk6, v5, v3] at u4
    have u5 := hUa (6 * k + 4); rw [show 6 * k + 4 + 1 = 6 * k + 5 by ring, show 6 * k + 4 + 2 = 6 * k + 6 by ring, hk6, hk6, v6, v4] at u5
    have u6 := hUa (6 * k + 5); rw [show 6 * k + 5 + 1 = 6 * k + 6 by ring, show 6 * k + 5 + 2 = 6 * k + 7 by ring, hk6, hk6, v7, v5] at u6
    refine ⟨eq_inv_of_mul_eq_one_left (by push_cast at u1 ⊢; linear_combination u1 / 2),
      eq_inv_of_mul_eq_one_left (by push_cast at u2 ⊢; linear_combination u2 / 3),
      eq_inv_of_mul_eq_one_left (by push_cast at u3 ⊢; linear_combination u3 / 2),
      (mul_eq_zero.1 (by linear_combination u4 : (((6 * k + 3 : ℕ) : ℚ) + 2) * U (6 * k + 4) 0 = 0)).resolve_left (by positivity),
      by rw [neg_inv]; exact eq_inv_of_mul_eq_one_left (by push_cast at u5 ⊢; linear_combination -u5),
      (mul_eq_zero.1 (by linear_combination u6 : (((6 * k + 5 : ℕ) : ℚ) + 2) * U (6 * k + 6) 0 = 0)).resolve_left (by positivity)⟩
  have hdinv (b : ℕ) (hb : 0 < b) : ((b : ℚ)⁻¹).den = b := by rw [Rat.inv_natCast_den, if_neg (by omega)]
  have hA (n : ℕ) : a (6 * n) = 1 ∧ a (1 + 6 * n) = 1 + 3 * n ∧ a (2 + 6 * n) = 1 + 2 * n ∧
      a (3 + 6 * n) = 2 + 3 * n ∧ a (4 + 6 * n) = 1 ∧ a (5 + 6 * n) = 6 + 6 * n := by
    obtain ⟨w1, w2, w3, w4, w5, -⟩ := hW n
    unfold a
    refine ⟨?_, by rw [add_comm, w1, hdinv _ (by omega)]; ring, by rw [add_comm, w2, hdinv _ (by omega)]; ring,
      by rw [add_comm, w3, hdinv _ (by omega)]; ring, by rw [add_comm, w4, Rat.den_zero],
      by rw [add_comm, w5, Rat.den_neg_eq_den, hdinv _ (by omega)]; ring⟩
    rcases n with _ | k
    · rfl
    · rw [show 6 * (k + 1) = 6 * k + 6 by ring, (hW k).2.2.2.2.2, Rat.den_zero]
  refine ⟨hA, fun n hn => ?_⟩
  obtain ⟨p, r, hr, rfl⟩ : ∃ p r, r < 6 ∧ n = r + 6 * (p + 2) := ⟨n / 6 - 2, n % 6, Nat.mod_lt _ (by decide), by omega⟩
  rw [show r + 6 * (p + 2) - 6 = r + 6 * (p + 1) by omega, show r + 6 * (p + 2) - 12 = r + 6 * p by omega]
  interval_cases r
  · simp [(hA _).1]
  · rw [(hA _).2.1, (hA _).2.1, (hA _).2.1]; push_cast; ring
  · rw [(hA _).2.2.1, (hA _).2.2.1, (hA _).2.2.1]; push_cast; ring
  · rw [(hA _).2.2.2.1, (hA _).2.2.2.1, (hA _).2.2.2.1]; push_cast; ring
  · rw [(hA _).2.2.2.2.1, (hA _).2.2.2.2.1, (hA _).2.2.2.2.1]; norm_num
  · rw [(hA _).2.2.2.2.2, (hA _).2.2.2.2.2, (hA _).2.2.2.2.2]; push_cast; ring
