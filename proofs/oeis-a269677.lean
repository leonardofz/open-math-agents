import OMAStatements.S_oeis_a269677
open PowerSeries OMA.S_oeis_a269677

-- Credit: @agchua (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a269677.main := by
  have consSplit (m : ℕ) (P : List ℕ → Bool) :
      (∑ x : Fin (m + 1) → Fin 8, if P (List.ofFn fun i => (x i : ℕ)) then 1 else 0) =
        ∑ v : Fin 8, ∑ t : Fin m → Fin 8, if P ((v : ℕ) :: List.ofFn fun i => (t i : ℕ)) then 1 else 0 :=
    (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) => Fin 8).symm _
      (fun p : Fin 8 × (Fin m → Fin 8) => if P ((p.1 : ℕ) :: List.ofFn fun i => (p.2 i : ℕ)) then 1 else 0)
      fun _ => congrArg (fun l => if P l then 1 else 0) List.ofFn_succ).trans (Fintype.sum_prod_type _)
  have hcrr : ∀ r : Fin 8, compat (some (r : ℕ)) (r : ℕ) ≠ true := by decide
  have hcnt (v : Fin 8) : (∑ r : Fin 8, if compat (some (r : ℕ)) (v : ℕ) then 1 else 0) = 2 := by
    rw [Fin.sum_univ_eight]; revert v; decide
  let V (m : ℕ) (p : Option ℕ) (v : Fin 8) :=
    ∑ t : Fin m → Fin 8, if ok p ((v : ℕ) :: List.ofFn fun i => (t i : ℕ)) then 1 else 0
  have hV0 p v : V 0 p v = 1 := by simp [V, ok]
  have hV1 m p v : V (m + 1) p v = ∑ u : Fin 8,
      if v = u then (if compat p (v : ℕ) then V m (some (v : ℕ)) u else 0) else V m p u := by
    dsimp only [V]; rw [consSplit m fun l => ok p ((v : ℕ) :: l)]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : v = u
    · have hvu : (v : ℕ) = (u : ℕ) := congrArg Fin.val h
      rw [if_pos h]; cases hc : compat p (v : ℕ)
      · rw [if_neg (by decide)]; exact Finset.sum_eq_zero fun t _ => by rw [ok.eq_1, if_pos hvu, hc]; simp
      · rw [if_pos rfl]; exact Finset.sum_congr rfl fun t _ => by rw [ok.eq_1, if_pos hvu, hc]; simp
    · rw [if_neg h]; exact Finset.sum_congr rfl fun t _ => by rw [ok.eq_1, if_neg fun h' => h (Fin.ext h')]
  have hV2 m p v : V (m + 1) p v + V m p v =
      (if compat p (v : ℕ) then V m (some (v : ℕ)) v else 0) + ∑ u : Fin 8, V m p u := by
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 8))) rfl fun u _ =>
      show (if v = u then (if compat p (v : ℕ) then V m (some (v : ℕ)) u else 0) else V m p u) +
        (if v = u then V m p u else 0) =
        (if v = u then (if compat p (v : ℕ) then V m (some (v : ℕ)) u else 0) else 0) + V m p u by
        split_ifs <;> simp
    simpa [Finset.sum_add_distrib, ← hV1 m p v] using hs
  let F (m : ℕ) := ∑ v : Fin 8, V m none v
  let G (m : ℕ) := ∑ r : Fin 8, V m (some (r : ℕ)) r
  let T (m : ℕ) := ∑ r : Fin 8, ∑ v : Fin 8, V m (some (r : ℕ)) v
  have eF m : F (m + 1) = 7 * F m + G m := by
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 8))) rfl fun v _ => by
      simpa [compat] using hV2 m none v
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    dsimp only [F, G]; omega
  have eG m : G (m + 1) + G m = T m := by
    have hs : ∑ r : Fin 8, (V (m + 1) (some (r : ℕ)) r + V m (some (r : ℕ)) r) =
        ∑ r : Fin 8, ∑ u : Fin 8, V m (some (r : ℕ)) u :=
      Finset.sum_congr rfl fun r _ => by have := hV2 m (some (r : ℕ)) r; rwa [if_neg (hcrr r), zero_add] at this
    rwa [Finset.sum_add_distrib] at hs
  have eT m : T (m + 1) = 2 * G m + 7 * T m := by
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 8))) rfl fun r _ => by
      have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 8))) rfl fun v _ => hV2 m (some (r : ℕ)) v
      simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h
    have hdbl : ∑ r : Fin 8, ∑ v : Fin 8, (if compat (some (r : ℕ)) (v : ℕ) then V m (some (v : ℕ)) v else 0) = 2 * G m := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← hcnt v, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
    simp only [Finset.sum_add_distrib, hdbl, ← Finset.mul_sum] at hs
    dsimp only [T]; omega
  have hAa m : a (m + 1) = F m := by unfold a; rw [Finset.card_filter, consSplit m (ok none)]
  have hF0 : F 0 = 8 := by simp [F, hV0]
  have hG0 : G 0 = 8 := by simp [G, hV0]
  have hT0 : T 0 = 64 := by simp [T, hV0]
  have hF1 : F 1 = 64 := by have := eF 0; rw [show (0 : ℕ) + 1 = 1 from rfl] at this; omega
  have hG1 : G 1 = 56 := by have := eG 0; rw [show (0 : ℕ) + 1 = 1 from rfl] at this; omega
  have hF2 : F 2 = 504 := by have := eF 1; rw [show (1 : ℕ) + 1 = 2 from rfl] at this; omega
  have hrecF k : F (k + 3) + 33 * F (k + 1) + 63 * F k = 13 * F (k + 2) := by
    have e1 := eF k; have e2 := eF (k + 1); have e3 := eF (k + 2)
    have g1 := eG k; have g2 := eG (k + 1); have t1 := eT k
    rw [show k + 1 + 1 = k + 2 by omega] at e2 g2
    rw [show k + 2 + 1 = k + 3 by omega] at e3; omega
  refine ⟨?_, ?_⟩
  · let b (n : ℕ) : ℚ := F n
    have hb0 : b 0 = 8 := by dsimp [b]; exact_mod_cast hF0
    have hb1 : b 1 = 64 := by dsimp [b]; exact_mod_cast hF1
    have hb2 : b 2 = 504 := by dsimp [b]; exact_mod_cast hF2
    have gfb : mk b * ((1 - 7 * X) * (1 - 6 * X - 9 * X ^ 2)) = 8 * (1 - 5 * X - 8 * X ^ 2) := by
      have e : mk b * ((1 - 7 * X) * (1 - 6 * X - 9 * X ^ 2)) =
          mk b - C 13 * (mk b * X ^ 1) + C 33 * (mk b * X ^ 2) + C 63 * (mk b * X ^ 3) := by
        simp only [map_ofNat]; ring
      have e2 : (8 * (1 - 5 * X - 8 * X ^ 2) : PowerSeries ℚ) =
          C 8 * X ^ 0 - C 40 * X ^ 1 - C 64 * X ^ 2 := by
        simp only [map_ofNat]; ring
      rw [e, e2]; ext m
      simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
      rcases Nat.lt_or_ge m 3 with hm | hm
      · interval_cases m <;> norm_num [hb0, hb1, hb2]
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        simp (disch := omega) only [if_pos, if_neg]
        have h' : (F (k + 3) : ℚ) + 33 * F (k + 1) + 63 * F k = 13 * F (k + 2) := by exact_mod_cast hrecF k
        dsimp [b]
        rw [show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega]
        linarith
    have hmk : mk (fun n => (a (n + 1) : ℚ)) = mk b := by congr 1; funext n; simp [b, hAa]
    rw [hmk, mul_assoc, gfb]; ring
  · have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    let c (x : ℕ) : ℝ := (-216 * 7 ^ x + (140 - 98 * Real.sqrt 2) * (3 - 3 * Real.sqrt 2) ^ x +
      14 * (3 * (1 + Real.sqrt 2)) ^ x * (10 + 7 * Real.sqrt 2)) / 63
    have trip m : (F m : ℝ) = c (m + 1) ∧ (F (m + 1) : ℝ) = c (m + 2) ∧ (F (m + 2) : ℝ) = c (m + 3) := by
      induction m with
      | zero =>
        have h0 : (F 0 : ℝ) = 8 := by exact_mod_cast hF0
        have h1 : (F 1 : ℝ) = 64 := by exact_mod_cast hF1
        have h2 : (F 2 : ℝ) = 504 := by exact_mod_cast hF2
        refine ⟨by rw [h0]; dsimp [c]; linear_combination (-28 / 3) * hsq,
          by rw [h1]; dsimp [c]; linear_combination (-96) * hsq,
          by rw [h2]; dsimp [c]; linear_combination ((-780) + (-84) * Real.sqrt 2 ^ 2) * hsq⟩
      | succ k ih =>
        obtain ⟨i1, i2, i3⟩ := ih
        refine ⟨i2, i3, ?_⟩
        have hR : (F (k + 3) : ℝ) + 33 * F (k + 1) + 63 * F k = 13 * F (k + 2) := by exact_mod_cast hrecF k
        dsimp [c] at i1 i2 i3 ⊢
        linear_combination hR + 13 * i3 - 33 * i2 - 63 * i1 +
          (-(9 * (140 - 98 * Real.sqrt 2) * (3 - 3 * Real.sqrt 2) ^ (k + 1) * (-4 - 3 * Real.sqrt 2) +
            9 * 14 * (3 * (1 + Real.sqrt 2)) ^ (k + 1) * (10 + 7 * Real.sqrt 2) *
              (3 * (1 + Real.sqrt 2) - 7)) / 63) * hsq
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hAa m, (trip m).1]
