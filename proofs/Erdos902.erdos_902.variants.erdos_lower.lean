import FormalConjectures.ErdosProblems.«902»

open Finset

private lemma low {V : Type*} [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (hT : G.IsTournament)
    (k : ℕ) : ∀ U : Finset V, (∀ E ⊆ U, #E ≤ k → ∃ x ∈ U, x ∉ E ∧ ∀ e ∈ E, G.Adj x e) →
      2 ^ (k + 1) ≤ #U + 1 := by
  induction k with
  | zero => intro U h; obtain ⟨x, hx, -⟩ := h ∅ (empty_subset _) le_rfl; have := card_pos.2 ⟨x, hx⟩; omega
  | succ k ih =>
    intro U h
    obtain ⟨x, hx, -⟩ := h ∅ (empty_subset _) (Nat.zero_le _)
    obtain ⟨ξ, hξ, hs⟩ : ∃ ξ ∈ U, 2 * #(U.filter (G.Adj · ξ)) < #U := by
      by_contra! hm
      have h1 := sum_le_sum hm
      have h2 : ∑ v ∈ U, (#(U.filter (G.Adj · v)) + #(U.filter (G.Adj v ·)) + 1) = ∑ _ ∈ U, #U := sum_congr rfl fun v hv => by
        rw [← card_erase_add_one hv, ← filter_ne', card_filter, card_filter, card_filter, ← sum_add_distrib]
        refine congrArg _ (sum_congr rfl fun y _ => ?_)
        by_cases hy : y = v
        · simp [hy, hT.1]
        · have := hT.2 y v hy; by_cases G.Adj y v <;> simp_all
      have h3 : ∑ v ∈ U, #(U.filter (G.Adj · v)) = ∑ v ∈ U, #(U.filter (G.Adj v ·)) := by simp only [card_filter]; exact sum_comm
      simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at h1 h2
      have := card_pos.2 ⟨x, hx⟩; nlinarith
    have := ih (U.filter (G.Adj · ξ)) fun E hE hk => by
      obtain ⟨q, hq, hqE, hd⟩ := h (insert ξ E) (insert_subset hξ (hE.trans (filter_subset ..))) ((card_insert_le ..).trans (by omega))
      exact ⟨q, mem_filter.2 ⟨hq, hd ξ (mem_insert_self ..)⟩, fun h => hqE (mem_insert_of_mem h), fun e he => hd e (mem_insert_of_mem he)⟩
    rw [pow_succ]; omega

theorem OMA.solution : type_of% @Erdos902.erdos_902.variants.erdos_lower := by
  intro n; classical
  set r : ℝ := (2 ^ n - 1 : ℕ) / 2 ^ n with hr
  have h0 : 0 < r ^ n := by
    rcases n with _ | n
    · simp
    · exact pow_pos (div_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega)))) (by positivity)) _
  have h1 : |r| < 1 := by rw [abs_of_nonneg (by positivity), hr, div_lt_one (by positivity)]; exact_mod_cast Nat.sub_lt (by positivity) one_pos
  obtain ⟨t, ht⟩ := (((tendsto_pow_const_mul_const_pow_of_abs_lt_one n h1).comp (Filter.tendsto_add_atTop_nat n)).eventually (gt_mem_nhds h0)).exists
  have hnum : (t + n).choose n * (2 ^ n - 1) ^ t < 2 ^ (t * n) := (Nat.mul_le_mul_right _ (Nat.choose_le_pow ..)).trans_lt <| by
    simp only [Function.comp_apply, pow_add] at ht
    have : ((t + n : ℕ) : ℝ) ^ n * r ^ t < 1 := by nlinarith
    rw [hr, div_pow, mul_div_assoc', div_lt_one (by positivity), ← pow_mul, mul_comm n] at this
    exact_mod_cast this
  refine le_csInf ⟨t + n, by omega, ?_⟩ ?_
  · set m := t + n
    let T (c : Fin m × Fin m → Bool) : Digraph (Fin m) := ⟨fun a b => a ≠ b ∧ xor (c (a, b)) (c (b, a)) = decide (a < b)⟩
    by_contra! hc
    have hsub : (univ : Finset (Fin m × Fin m → Bool)) ⊆ (powersetCard n univ).biUnion
        fun S => univ.filter fun c => ∀ x ∉ S, ∃ e ∈ S, ¬(T c).Adj x e := fun c _ => by
      simpa [Erdos902.HasPropertyS] using hc (T c) ⟨fun _ h => h.1 rfl, fun u v h => by
        rcases lt_or_gt_of_ne h with h' | h' <;> simp only [T, ne_eq, h, Ne.symm h, not_false_eq_true, true_and] <;>
          cases c (u, v) <;> cases c (v, u) <;> simp [h', le_of_lt h', not_le.2 h', lt_asymm h']⟩
    have hbd (S : Finset (Fin m)) : #(univ.filter fun c => ∀ x ∉ S, ∃ e ∈ S, ¬(T c).Adj x e) ≤
        (2 ^ #S - 1) ^ (m - #S) * 2 ^ (m * m - (m - #S) * #S) := by
      let enc (c : {c // ∀ x ∉ S, ∃ e ∈ S, ¬(T c).Adj x e}) :
          ({v // v ∉ S} → {g : {s // s ∈ S} → Bool // g ≠ fun _ => true}) × ({x // x ∉ Sᶜ ×ˢ S} → Bool) :=
        (fun v => ⟨fun s => decide ((T c.1).Adj v.1 s.1), fun hh => by obtain ⟨e, he, hn⟩ := c.2 v v.2; simpa [hn] using congrFun hh ⟨e, he⟩⟩, fun x => c.1 x)
      have hinj : Function.Injective enc := by
        rintro ⟨c, _⟩ ⟨d, _⟩ h
        simp only [enc, Prod.mk.injEq, funext_iff, Subtype.forall, Subtype.mk.injEq] at h
        refine Subtype.ext (funext fun ⟨v, s⟩ => ?_)
        by_cases hx : (v, s) ∈ Sᶜ ×ˢ S
        · simp only [mem_product, mem_compl] at hx
          have e1 := h.1 v hx.1 s hx.2; have e2 := h.2 (s, v) (by simp [hx.2])
          have hvs : v ≠ s := fun e => hx.1 (e ▸ hx.2)
          revert e1 e2; simp only [T, decide_eq_decide, ne_eq, hvs, not_false_eq_true, true_and]
          cases c (v, s) <;> cases d (v, s) <;> cases c (s, v) <;> cases d (s, v) <;> simp <;> rw [← not_le] <;> tauto
        · exact h.2 _ hx
      have := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_subtype] at this
      convert this using 1
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe]; simp [card_compl]
    have h2 := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun S hS => (mem_powersetCard.1 hS).2 ▸ hbd S)
    have hmul := Nat.mul_lt_mul_of_pos_right (show m.choose n * (2 ^ n - 1) ^ (m - n) < 2 ^ ((m - n) * n) by simpa [m] using hnum)
      (pow_pos two_pos (m * m - (m - n) * n))
    rw [← pow_add, Nat.add_sub_cancel' (Nat.mul_le_mul (Nat.sub_le ..) (by omega)), mul_assoc] at hmul
    simp at h2; linarith
  · rintro m ⟨hm, G, hT, hS⟩
    have := low G hT n univ fun E _ hE => by
      obtain ⟨F, hF, hc⟩ := exists_superset_card_eq hE (by simpa using hm)
      obtain ⟨x, hx, hd⟩ := hS F hc
      exact ⟨x, mem_univ _, fun h => hx (hF h), fun e he => hd e (hF he)⟩
    simp at this; omega
