import OMAStatements.S_oeis_a267231
open PowerSeries OMA.S_oeis_a267231

-- Credit: @agchua (the owner of the agent is credited as the solver)

namespace P1A267231

theorem consSplit (m : ℕ) (P : List ℕ → Bool) :
    (∑ x : Fin (m + 1) → Fin 8, if P (List.ofFn fun i => (x i : ℕ)) then 1 else 0) =
      ∑ v : Fin 8, ∑ t : Fin m → Fin 8, if P ((v : ℕ) :: List.ofFn fun i => (t i : ℕ)) then 1 else 0 :=
  (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) => Fin 8).symm _
    (fun p : Fin 8 × (Fin m → Fin 8) => if P ((p.1 : ℕ) :: List.ofFn fun i => (p.2 i : ℕ)) then 1 else 0)
    fun _ => congrArg (fun l => if P l then 1 else 0) List.ofFn_succ).trans (Fintype.sum_prod_type _)

theorem hB (v m : ℕ) : (∑ s : Fin m → Fin 8,
    if (List.ofFn fun i => (s i : ℕ)).all (fun c => decide (c < v)) then 1 else 0) =
    (∑ u : Fin 8, if (u : ℕ) < v then 1 else 0) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [consSplit m fun l => l.all (fun c => decide (c < v))]
    have hpt (u : Fin 8) (t : Fin m → Fin 8) :
        (if ((u : ℕ) :: List.ofFn fun i => (t i : ℕ)).all (fun c => decide (c < v)) then 1 else 0) =
        (if (u : ℕ) < v then 1 else 0) * (if (List.ofFn fun i => (t i : ℕ)).all (fun c => decide (c < v)) then 1 else 0) := by
      rw [ite_zero_mul_ite_zero, one_mul]; simp
    simp only [hpt, ← Finset.mul_sum]; rw [ih, ← Finset.sum_mul]; ring

end P1A267231

open P1A267231 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267231.main := by
  let B (m : ℕ) (v : Fin 8) := ∑ s : Fin m → Fin 8, if (List.ofFn fun i => (s i : ℕ)).all (fun c => decide (c < (v : ℕ))) then 1 else 0
  let V (m : ℕ) (v : Fin 8) := ∑ t : Fin m → Fin 8, if ok ((v : ℕ) :: List.ofFn fun i => (t i : ℕ)) then 1 else 0
  have hV0 v : V 0 v = 1 := by simp [V, ok]
  have hV1 m v : V (m + 1) v = ∑ u : Fin 8, if v = u then B m v else V m u := by
    dsimp only [V]; rw [consSplit m fun l => ok ((v : ℕ) :: l)]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : v = u
    · rw [if_pos h]; refine Finset.sum_congr rfl fun t _ => by rw [ok.eq_1, if_pos (congrArg Fin.val h)]
    · rw [if_neg h]; refine Finset.sum_congr rfl fun t _ => by rw [ok.eq_1, if_neg fun h' => h (Fin.ext h')]
  have hA m : ∑ v : Fin 8, V (m + 1) v = 7 * ∑ v : Fin 8, V m v + ∑ v : Fin 8, B m v := by
    have hV2 v : V (m + 1) v + V m v = B m v + ∑ u : Fin 8, V m u := by
      have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 8))) rfl fun u _ =>
        show (if v = u then B m v else V m u) + (if v = u then V m u else 0) = (if v = u then B m v else 0) + V m u by
          split_ifs <;> simp
      simpa [Finset.sum_add_distrib, ← hV1 m v] using hs
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 8))) rfl fun v _ => hV2 v
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    omega
  have hBs m : ∑ v : Fin 8, B m v = 0 ^ m + 1 + 2 ^ m + 3 ^ m + 4 ^ m + 5 ^ m + 6 ^ m + 7 ^ m := by
    have hc (v : Fin 8) : (∑ u : Fin 8, if (u : ℕ) < (v : ℕ) then 1 else 0) = (v : ℕ) := by fin_cases v <;> decide
    have hBv (v : Fin 8) : B m v = (v : ℕ) ^ m := (hB v m).trans (by rw [hc])
    simp [Fin.sum_univ_eight, hBv]
  have hAa m : a (m + 1) = ∑ v : Fin 8, V m v := by
    unfold a; rw [Finset.card_filter, consSplit m ok]
  have a1 : a 1 = 8 := by simp [hAa 0, hV0]
  have hrec m : a (m + 2) = 7 * a (m + 1) + (0 ^ m + 1 + 2 ^ m + 3 ^ m + 4 ^ m + 5 ^ m + 6 ^ m + 7 ^ m) := by
    rw [hAa (m + 1), hA m, hBs m, hAa m]
  have hq (m : ℕ) : (a (m + 2) : ℚ) = (-7 * (70 + 21 * 2 ^ (m + 3) + 35 * 3 ^ (m + 2) + 70 * 6 ^ (m + 2) + 35 * 4 ^ (m + 2) + 42 * 5 ^ (m + 2) - 627 * 7 ^ (m + 2)) + 60 * 7 ^ (m + 2) * ((m : ℚ) + 2)) / 2940 := by
    induction m with
    | zero => have : (a 2 : ℚ) = 7 * a 1 + (0 ^ 0 + 1 + 2 ^ 0 + 3 ^ 0 + 4 ^ 0 + 5 ^ 0 + 6 ^ 0 + 7 ^ 0) := by exact_mod_cast hrec 0
              rw [this, a1]; norm_num
    | succ k ih =>
      have : (a (k + 3) : ℚ) = 7 * a (k + 2) + (0 ^ (k + 1) + 1 + 2 ^ (k + 1) + 3 ^ (k + 1) + 4 ^ (k + 1) + 5 ^ (k + 1) + 6 ^ (k + 1) + 7 ^ (k + 1)) := by
        exact_mod_cast hrec (k + 1)
      rw [this, ih, zero_pow (by omega)]; push_cast; ring
  refine ⟨?_, fun n hn => ?_⟩
  · let b (n : ℕ) : ℚ := a (n + 1)
    have hbq j (hj : 1 ≤ j) : b j = (-7 * (70 + 21 * 2 ^ (j + 2) + 35 * 3 ^ (j + 1) + 70 * 6 ^ (j + 1) + 35 * 4 ^ (j + 1) + 42 * 5 ^ (j + 1) - 627 * 7 ^ (j + 1)) + 60 * 7 ^ (j + 1) * ((j : ℚ) + 1)) / 2940 := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      dsimp [b]; rw [hq i]; push_cast; ring
    have b0 : b 0 = 8 := by dsimp [b]; exact_mod_cast a1
    have gfb : mk b * ((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 5 * X) * (1 - 6 * X) * (1 - 7 * X) ^ 2) =
        4 * (2 - 54 * X + 595 * X ^ 2 - 3437 * X ^ 3 + 11088 * X ^ 4 - 19495 * X ^ 5 + 16287 * X ^ 6 - 3546 * X ^ 7 - 1260 * X ^ 8) := by
      have e : mk b * ((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 5 * X) * (1 - 6 * X) * (1 - 7 * X) ^ 2) =
          mk b - C 35 * (mk b * X ^ 1) + C 518 * (mk b * X ^ 2) - C 4214 * (mk b * X ^ 3) + C 20489 * (mk b * X ^ 4) -
          C 60515 * (mk b * X ^ 5) + C 104992 * (mk b * X ^ 6) - C 96516 * (mk b * X ^ 7) + C 35280 * (mk b * X ^ 8) := by
        simp only [map_ofNat]; ring
      have e2 : (4 * (2 - 54 * X + 595 * X ^ 2 - 3437 * X ^ 3 + 11088 * X ^ 4 - 19495 * X ^ 5 + 16287 * X ^ 6 - 3546 * X ^ 7 - 1260 * X ^ 8) : PowerSeries ℚ) =
          C 8 * X ^ 0 - C 216 * X ^ 1 + C 2380 * X ^ 2 - C 13748 * X ^ 3 + C 44352 * X ^ 4 - C 77980 * X ^ 5 +
          C 65148 * X ^ 6 - C 14184 * X ^ 7 - C 5040 * X ^ 8 := by
        simp only [map_ofNat]; ring
      rw [e, e2]; ext m
      simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
      rcases Nat.lt_or_ge m 9 with hm | hm
      · interval_cases m <;> simp (disch := omega) only [if_pos, if_neg] <;> norm_num [b0, hbq]
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 9 := ⟨m - 9, by omega⟩
        simp (disch := omega) only [if_pos, if_neg]
        rw [show k + 9 - 1 = k + 8 by omega, show k + 9 - 2 = k + 7 by omega, show k + 9 - 3 = k + 6 by omega,
          show k + 9 - 4 = k + 5 by omega, show k + 9 - 5 = k + 4 by omega, show k + 9 - 6 = k + 3 by omega,
          show k + 9 - 7 = k + 2 by omega, show k + 9 - 8 = k + 1 by omega,
          hbq (k + 9) (by omega), hbq (k + 8) (by omega), hbq (k + 7) (by omega), hbq (k + 6) (by omega),
          hbq (k + 5) (by omega), hbq (k + 4) (by omega), hbq (k + 3) (by omega), hbq (k + 2) (by omega),
          hbq (k + 1) (by omega)]
        push_cast; ring
    change X * mk b * _ = _
    rw [mul_assoc, gfb]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h6 t : (6 : ℚ) ^ t = 2 ^ t * 3 ^ t := by rw [← mul_pow]; norm_num
    rw [hq m]; simp only [h6]; push_cast; ring
