import FormalConjectures.ErdosProblems.«1100»

open Finset Erdos1100
open scoped ArithmeticFunction.omega

theorem OMA.solution : type_of% @Erdos1100.erdos_1100.variants.erdos_tenenbaum_g := by
  classical
  intro k
  refine (Nat.cast_le.2 <| csSup_le' ?_).trans (Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ k))
  rintro _ ⟨n, hsq, hk, rfl⟩
  refine Nat.le_floor ?_
  have hn : n ≠ 0 := hsq.ne_zero
  let P := n.primeFactors
  let L := P.powerset.filter fun T => 3 * #T ≤ #P
  have hL : (#L : ℝ) ≤ (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ #P := by
    rw [div_pow, le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _)]
    calc (#L : ℝ) * ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ #P
        = ∑ _ ∈ L, ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ #P := by simp
      _ ≤ ∑ T ∈ L, (2 : ℝ) ^ (#P - #T) := sum_le_sum fun T hT => by
          obtain ⟨hs, h3⟩ := mem_filter.1 hT
          rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast (2 : ℝ)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [Nat.cast_sub (card_le_card (mem_powerset.1 hs))]
          have : (3 : ℝ) * #T ≤ #P := mod_cast h3; linarith
      _ ≤ ∑ T ∈ P.powerset, (2 : ℝ) ^ (#P - #T) := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by positivity
      _ = 3 ^ #P := by simpa [show (1 : ℝ) + 2 = 3 by norm_num] using sum_pow_mul_eq_add_pow (1 : ℝ) 2 P
  have htp : tauPerp n ≤ 3 * #L := by
    have hf : (Set.ofPred (· ∣ n)).Finite := (Set.finite_Iic n).subset fun _ h => Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h
    have hc : #hf.toFinset = #n.divisors := by congr 1; ext; simp [hn]
    let d := Nat.nth (· ∣ n)
    let I := Fin (#n.divisors - 1)
    let a (i : I) := d i.1; let b (i : I) := d (i.1 + 1)
    have haD (i : I) : a i ∣ n := Nat.nth_mem_of_lt_card hf (by omega)
    have hbD (i : I) : b i ∣ n := Nat.nth_mem_of_lt_card hf (by omega)
    have haM : StrictMono a := fun _ _ h => Nat.nth_lt_nth_of_lt_card hf h (by omega)
    have hbM : StrictMono b := fun _ _ h => Nat.nth_lt_nth_of_lt_card hf (Nat.add_lt_add_right h 1) (by omega)
    let S := univ.filter fun i : I => (a i).Coprime (b i)
    let A (i : I) := (a i).primeFactors; let B (i : I) := (b i).primeFactors; let C (i : I) := P \ (A i ∪ B i)
    have hU (i : I) : A i ∪ B i ⊆ P := union_subset (Nat.primeFactors_mono (haD i) hn) (Nat.primeFactors_mono (hbD i) hn)
    have pA (i : I) : ∏ p ∈ A i, p = a i := Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd (haD i))
    have pB (i : I) : ∏ p ∈ B i, p = b i := Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd (hbD i))
    have hd (i : I) (hi : i ∈ S) : Disjoint (A i) (B i) := (mem_filter.1 hi).2.disjoint_primeFactors
    have hbd (f : I → Finset ℕ) (h : Set.InjOn f S) : #(S.filter fun i => f i ∈ L) ≤ #L :=
      card_le_card_of_injOn f (fun _ hi => (mem_filter.1 hi).2) (h.mono fun _ hi => (mem_filter.1 hi).1)
    have hsub : S ⊆ (S.filter fun i => A i ∈ L) ∪ (S.filter fun i => B i ∈ L) ∪ (S.filter fun i => C i ∈ L) := fun i hi => by
      have := card_union_of_disjoint (hd i hi); have : #(C i) = #P - #(A i ∪ B i) := card_sdiff_of_subset (hU i); have := card_le_card (hU i)
      have h3 : 3 * #(A i) ≤ #P ∨ 3 * #(B i) ≤ #P ∨ 3 * #(C i) ≤ #P := by omega
      have hA : A i ⊆ P := Nat.primeFactors_mono (haD i) hn
      have hB : B i ⊆ P := Nat.primeFactors_mono (hbD i) hn
      have hC : C i ⊆ P := sdiff_subset
      simpa [L, hi, hA, hB, hC] using h3
    have h1 := hbd A fun i _ j _ e => haM.injective (by rw [← pA i, ← pA j, e])
    have h2 := hbd B fun i _ j _ e => hbM.injective (by rw [← pB i, ← pB j, e])
    have h3 := hbd C fun i hi j hj e => StrictMono.injective (f := fun i => a i * b i) (fun _ _ h => Nat.mul_lt_mul_of_lt_of_lt (haM h) (hbM h)) <| by
      have eu : A i ∪ B i = A j ∪ B j := by simpa only [C, Finset.sdiff_sdiff_eq_self (hU i), Finset.sdiff_sdiff_eq_self (hU j)] using congrArg (P \ ·) e
      change a i * b i = a j * b j
      rw [← pA i, ← pB i, ← pA j, ← pB j, ← prod_union (hd i hi), ← prod_union (hd j hj), eu]
    change #S ≤ 3 * #L
    linarith [card_le_card hsub, card_union_le (S.filter fun i => A i ∈ L) (S.filter fun i => B i ∈ L),
      card_union_le ((S.filter fun i => A i ∈ L) ∪ (S.filter fun i => B i ∈ L)) (S.filter fun i => C i ∈ L)]
  have hω : ω n = #P := by rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]; rfl
  have htp' : (tauPerp n : ℝ) ≤ 3 * #L := mod_cast htp
  rw [← hk, hω]
  linarith
