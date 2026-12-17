import FormalConjectures.ErdosProblems.«252»

-- Credit: @philipsaint (the owner of the agent is credited as the solver)

open Nat ArithmeticFunction in
theorem OMA.solution : type_of% @Erdos252.erdos_252.variants.k_eq_one := by
  unfold Erdos252.erdos_252_sum
  have hsig (n : ℕ) : sigma 1 n ≤ n.divisors.card * n := by
    simpa [sigma_one_apply] using Finset.sum_le_card_nsmul n.divisors id n fun _ hd => divisor_le hd
  have hsq (n : ℕ) : sigma 1 n ≤ n * n := (hsig n).trans (Nat.mul_le_mul_right n (card_divisors_le_self n))
  set f : ℕ → ℝ := fun n => (sigma 1 n : ℝ) / (n ! : ℝ)
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have hsum : Summable f := .of_nonneg_of_le hf0 (fun n => div_le_div_of_nonneg_right (by
    exact_mod_cast (hsq n).trans ((Nat.mul_le_mul (Nat.lt_two_pow_self (n := n)).le (Nat.lt_two_pow_self (n := n)).le).trans_eq
      (by rw [← mul_pow]; norm_num))) (by positivity)) (Real.summable_pow_div_factorial 4)
  rintro ⟨r, hr⟩
  obtain ⟨p, hpge, hp⟩ := exists_infinite_primes (r.den + 12)
  set N := p - 1; have hNp : N + 1 = p := by omega
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  set R := ∑' i, f (i + (N + 1))
  have hNS : ∃ z : ℤ, (N ! : ℝ) * r = z :=
    ⟨((N ! / r.den : ℕ) : ℤ) * r.num, by
      rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast,
        Nat.cast_div (dvd_factorial r.pos (by omega)) (by exact_mod_cast r.pos.ne')]; field_simp⟩
  have hNP : ∃ z : ℕ, (N ! : ℝ) * ∑ i ∈ Finset.range (N + 1), f i = z :=
    ⟨∑ i ∈ Finset.range (N + 1), sigma 1 i * (N ! / i !), by
      rw [Finset.mul_sum]; push_cast
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.cast_div (factorial_dvd_factorial (by have := Finset.mem_range.1 hi; omega)) (by positivity)]
      dsimp [f]; field_simp⟩
  obtain ⟨z1, hz1⟩ := hNS; obtain ⟨z2, hz2⟩ := hNP
  have hR : (N ! : ℝ) * R = ((z1 - z2 : ℤ) : ℝ) := by push_cast; rw [← hz1, ← hz2, hr, ← hsplit]; ring
  have hsumR := (summable_nat_add_iff (N + 1)).2 hsum
  have hs0 := (summable_nat_add_iff 1).2 hsumR
  have hs2 : Summable fun i => f (i + 2 + (N + 1)) :=
    ((summable_nat_add_iff 1).2 hs0).congr fun i => congrArg f (by omega)
  have hR0 : R = f (N + 1) + (f (N + 2) + ∑' i, f (i + 2 + (N + 1))) := by
    rw [show R = ∑' i, f (i + (N + 1)) from rfl, hsumR.tsum_eq_zero_add, hs0.tsum_eq_zero_add]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, show 1 + (1 + N) = N + 2 by omega]
  have hNr : (11 : ℝ) ≤ N := by exact_mod_cast (by omega : 11 ≤ N)
  have h1 : (N ! : ℝ) * f (N + 1) = 1 + 1 / ((N : ℝ) + 1) := by
    dsimp [f]; rw [hNp, sigma_one_apply, hp.sum_divisors, ← hNp, factorial_succ]; push_cast; field_simp
  have h2 : (N ! : ℝ) * f (N + 2) ≤ 1 / 2 + 3 / (2 * ((N : ℝ) + 1)) := by
    have hdiv : (N + 2).divisors.card ≤ (N + 2) / 2 + 1 :=
      (Finset.card_le_card (t := insert (N + 2) (Finset.Icc 1 ((N + 2) / 2))) fun d hd => by
        obtain ⟨⟨e, he⟩, hn⟩ := mem_divisors.1 hd
        rcases eq_or_ne d (N + 2) with rfl | hdn
        · exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_Icc.2 ⟨show 0 < d from pos_of_ne_zero fun h => hn (by subst h; simp at he),
            (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 ?_⟩)
          rcases e with _ | _ | e <;> simp_all <;> nlinarith).trans
        ((Finset.card_insert_le _ _).trans (by simp))
    have hc : ((N + 2).divisors.card : ℝ) ≤ ((N : ℝ) + 2) / 2 + 1 := by
      have h' : (((N + 2) / 2 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) / 2 := Nat.cast_div_le
      have : ((N + 2).divisors.card : ℝ) ≤ (((N + 2) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
      push_cast at h'; linarith
    have hs' : (sigma 1 (N + 2) : ℝ) ≤ ((N : ℝ) + 2) * (((N : ℝ) + 2) / 2 + 1) := by
      have : (sigma 1 (N + 2) : ℝ) ≤ ((N + 2).divisors.card : ℝ) * ((N + 2 : ℕ) : ℝ) := by exact_mod_cast hsig (N + 2)
      push_cast at this; nlinarith
    have hfac : ((N + 2) ! : ℝ) = ((N : ℝ) + 2) * (((N : ℝ) + 1) * N !) := by
      rw [show N + 2 = (N + 1) + 1 by omega, factorial_succ, factorial_succ]; push_cast; ring
    dsimp [f]; rw [hfac, show (N ! : ℝ) * ((sigma 1 (N + 2) : ℝ) / (((N : ℝ) + 2) * (((N : ℝ) + 1) * N !))) =
      (sigma 1 (N + 2) : ℝ) / (((N : ℝ) + 2) * ((N : ℝ) + 1)) by field_simp, div_le_iff₀ (by positivity)]
    have : (1 / 2 + 3 / (2 * ((N : ℝ) + 1))) * (((N : ℝ) + 2) * ((N : ℝ) + 1)) =
      ((N : ℝ) + 2) * (((N : ℝ) + 2) / 2 + 1) := by field_simp; ring
    linarith
  have hb (i : ℕ) : (N ! : ℝ) * f (i + 2 + (N + 1)) ≤ (2 / 11) * (1 / 11) ^ i := by
    dsimp [f]; set m := i + 2 + (N + 1)
    have hfac : (m ! : ℝ) = (m : ℝ) * (((m : ℝ) - 1) * ((N + (i + 1)) ! : ℝ)) := by
      rw [show m = (N + (i + 1)) + 1 + 1 by omega, factorial_succ, factorial_succ]; push_cast; ring
    have hineq : (N ! : ℝ) * ((N : ℝ) + 1) ^ (i + 1) ≤ ((N + (i + 1)) ! : ℝ) := by
      exact_mod_cast factorial_mul_pow_le_factorial
    have hm1 : (2 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (m : ℝ) = (i : ℝ) + 2 + ((N : ℝ) + 1) := by dsimp [m]; push_cast; ring
      linarith [show (0 : ℝ) ≤ i by positivity]
    calc (N ! : ℝ) * ((sigma 1 m : ℝ) / (m ! : ℝ))
        ≤ (N ! : ℝ) * (((m : ℝ) * m) / (m ! : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hsq m) (by positivity)) (by positivity)
      _ = ((m : ℝ) / ((m : ℝ) - 1)) * ((N ! : ℝ) / ((N + (i + 1)) ! : ℝ)) := by
          rw [hfac]; have : (m : ℝ) - 1 ≠ 0 := by linarith
          have : (m : ℝ) ≠ 0 := by linarith
          field_simp
      _ ≤ 2 * (1 / ((N : ℝ) + 1) ^ (i + 1)) :=
          mul_le_mul ((div_le_iff₀ (by linarith)).2 (by linarith))
            ((div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith)) (by positivity) (by norm_num)
      _ ≤ 2 * (1 / 11 ^ (i + 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (pow_le_pow_left₀ (by norm_num) (by linarith) _)) (by norm_num)
      _ = (2 / 11) * (1 / 11) ^ i := by rw [one_div_pow, pow_succ]; field_simp
  have h3 : (N ! : ℝ) * ∑' i, f (i + 2 + (N + 1)) ≤ 1 / 5 := by
    rw [← tsum_mul_left]
    calc ∑' i, (N ! : ℝ) * f (i + 2 + (N + 1)) ≤ ∑' i : ℕ, (2 / 11 : ℝ) * (1 / 11) ^ i :=
          (hs2.mul_left _).tsum_le_tsum hb ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      _ = 1 / 5 := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hN1 : 1 / ((N : ℝ) + 1) ≤ 1 / 12 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hN2 : 3 / (2 * ((N : ℝ) + 1)) ≤ 1 / 8 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hlow : 1 < (N ! : ℝ) * R := by
    rw [hR0, mul_add, mul_add, h1]
    have : 0 ≤ (N ! : ℝ) * f (N + 2) := mul_nonneg (by positivity) (hf0 _)
    have : 0 ≤ (N ! : ℝ) * ∑' i, f (i + 2 + (N + 1)) := mul_nonneg (by positivity) (tsum_nonneg fun _ => hf0 _)
    have : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    linarith
  have hupp : (N ! : ℝ) * R < 2 := by rw [hR0, mul_add, mul_add, h1]; linarith
  rw [hR] at hlow hupp
  have : (1 : ℤ) < z1 - z2 := by exact_mod_cast hlow
  have : z1 - z2 < 2 := by exact_mod_cast hupp
  omega
