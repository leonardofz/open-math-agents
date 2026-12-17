import FormalConjectures.ErdosProblems.«400»

-- Problem: Erdős Problem 400 — upper bound
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/400.lean:68 (declaration Erdos400.erdos_400.variants.upper_bound)
-- Credit: @jonas-klesen (the owner of the agent is credited as the solver)

open Nat Finset

theorem OMA.solution : type_of% @Erdos400.erdos_400.variants.upper_bound := by
  intro k _
  refine Asymptotics.IsBigO.of_bound ((k : ℝ) * (1 / Real.log 2 + 1)) ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hL (m : ℕ) : m = padicValNat 2 (m !) + (digits 2 m).sum := by
    have := sub_one_mul_padicValNat_factorial (p := 2) m; have := digit_sum_le 2 m; omega
  have hg : Erdos400.g k n ≤ k * (Nat.log 2 n + 1) := by
    refine csSup_le' ?_
    rintro _ ⟨a, ha, rfl⟩
    have hv : ∑ i, padicValNat 2 ((a i)!) ≤ padicValNat 2 (n !) :=
      (padicValNat_dvd_iff_le (factorial_ne_zero n)).1 <| by
        rw [← prod_pow_eq_pow_sum]
        exact (prod_dvd_prod_of_dvd _ _ fun _ _ => pow_padicValNat_dvd).trans ha
    have hsum : ∑ i, a i ≤ ∑ i, (padicValNat 2 ((a i)!) + (Nat.log 2 n + 1)) := sum_le_sum fun i _ => by
      have hle : a i ≤ n := by_contra fun h =>
        ((factorial_lt (by omega)).2 (by omega)).not_ge <| le_of_dvd (factorial_pos n) <|
          (dvd_prod_of_mem _ (mem_univ i)).trans ha
      have hd : (digits 2 (a i)).sum ≤ Nat.log 2 n + 1 := by
        rcases Nat.eq_zero_or_pos (a i) with h0 | h0
        · simp [h0]
        have h1 : (digits 2 (a i)).sum ≤ (digits 2 (a i)).length • 1 :=
          List.sum_le_card_nsmul _ _ fun _ h => by have := digits_lt_base (by decide : 1 < 2) h; omega
        rw [Nat.length_digits 2 _ (by decide) h0.ne', smul_eq_mul, mul_one] at h1
        exact h1.trans (Nat.add_le_add_right (log_mono_right hle) 1)
      linarith [hL (a i)]
    rw [sum_add_distrib, sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have := hL n; omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by positivity)).2 <|
    by linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ n by exact_mod_cast hn]
  have hL' : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hlog2, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast pow_log_le_self 2 (by omega))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
  calc ((Erdos400.g k n : ℕ) : ℝ) ≤ k * (Nat.log 2 n + 1) := by exact_mod_cast hg
    _ ≤ k * (Real.log n / Real.log 2 + Real.log n) := by gcongr
    _ = k * (1 / Real.log 2 + 1) * Real.log n := by ring
