import FormalConjectures.ErdosProblems.«902»

open Erdos902 Finset

private lemma many_lower {V : Type} [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hG : G.IsTournament) (m : ℕ) (hm : 0 < m) (k : ℕ) :
    ∀ U : Finset V, (∀ A ⊆ U, #A ≤ k → m ≤ #(U.filter fun v => ∀ a ∈ A, G.Adj v a)) →
      2 ^ k * (m + 1) ≤ #U + 1 := by
  induction k with
  | zero => intro U h; have := h ∅ (empty_subset _) le_rfl; simp at this; omega
  | succ k ih =>
    intro U h
    have hpos : 0 < #U := hm.trans_le (by simpa using h ∅ (empty_subset _) (Nat.zero_le _))
    obtain ⟨ξ, hξ, hs⟩ : ∃ ξ ∈ U, 2 * #(U.filter (G.Adj · ξ)) < #U := by
      by_contra! hle
      have h1 := sum_le_sum hle
      have h2 : ∑ v ∈ U, (#(U.filter (G.Adj · v)) + #(U.filter (G.Adj v ·)) + 1) = ∑ _ ∈ U, #U := sum_congr rfl fun v hv => by
        rw [← card_erase_add_one hv, ← filter_ne', card_filter, card_filter, card_filter, ← sum_add_distrib]
        refine congrArg _ (sum_congr rfl fun y _ => ?_)
        by_cases hy : y = v
        · simp [hy, hG.1]
        · have := hG.2 y v hy; by_cases G.Adj y v <;> simp_all
      have h3 : ∑ v ∈ U, #(U.filter (G.Adj · v)) = ∑ v ∈ U, #(U.filter (G.Adj v ·)) := by simp only [card_filter]; exact sum_comm
      simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at h1 h2; nlinarith
    have hih := ih (U.filter (G.Adj · ξ)) fun A hA hk => by
      have hsub : (U.filter fun v => ∀ a ∈ insert ξ A, G.Adj v a) ⊆ (U.filter (G.Adj · ξ)).filter fun v => ∀ a ∈ A, G.Adj v a :=
        fun v hv => by simp_all
      exact (h (insert ξ A) (insert_subset hξ (hA.trans (filter_subset ..))) ((card_insert_le ..).trans (by omega))).trans (card_le_card hsub)
    rw [pow_succ]; nlinarith

theorem OMA.solution : type_of% @Erdos902.erdos_902.variants.szekeres_lower := by
  classical
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hex : {m : ℕ | n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G n}.Nonempty := by
    let M := n * (n + 1) + 1
    let V := Fin M × {S : Finset (Fin M) // #S ≤ n}
    let idx := Fintype.equivFin V
    let sel (x y : V) : Prop := y.1 ∈ x.2.1 ∧ x.1 ∉ y.2.1
    let H : Digraph V := ⟨fun x y => sel x y ∨ (¬ sel y x ∧ idx x < idx y)⟩
    have hHt : H.IsTournament := ⟨fun x => by simp [H, sel], fun x y hne => by
      change (sel x y ∨ (¬ sel y x ∧ idx x < idx y)) ↔ ¬ (sel y x ∨ (¬ sel x y ∧ idx y < idx x))
      by_cases hxy : sel x y
      · simp [hxy, show ¬ sel y x from fun h => hxy.2 h.1]
      by_cases hyx : sel y x
      · simp [hxy, hyx]
      rcases lt_or_gt_of_ne (fun h => hne (idx.injective h)) with h | h <;> simp [hxy, hyx, h, not_lt_of_ge h.le]⟩
    have hM : M ≤ Fintype.card V := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (fun i : Fin M => ((i, ⟨∅, by simp⟩) : V)) fun _ _ h => congrArg Prod.fst h
    refine ⟨Fintype.card V, (by dsimp [M]; nlinarith : n ≤ M).trans hM,
      ⟨fun x y => H.Adj (idx.symm x) (idx.symm y)⟩,
      ⟨fun x => hHt.1 _, fun x y hne => hHt.2 _ _ fun h => hne (idx.symm.injective h)⟩, fun A hA => by
        let B := A.map idx.symm.toEmbedding
        have hB : #B = n := by simpa [B] using hA
        have hU : #(B.biUnion fun v => insert v.1 v.2.1) ≤ n * (n + 1) :=
          (card_biUnion_le_card_mul B _ (n + 1) fun v _ => (card_insert_le ..).trans (Nat.add_le_add_right v.2.2 1)).trans_eq (by rw [hB])
        obtain ⟨i, hi⟩ : ∃ i : Fin M, i ∉ B.biUnion fun v => insert v.1 v.2.1 := by
          by_contra! hall; rw [eq_univ_of_forall hall, card_univ, Fintype.card_fin] at hU; dsimp [M] at hU; omega
        let x : V := (i, ⟨B.image Prod.fst, card_image_le.trans_eq hB⟩)
        have hd : ∀ y ∈ B, H.Adj x y := fun y hy => .inl ⟨mem_image_of_mem Prod.fst hy, fun hiy => hi (mem_biUnion.2 ⟨y, hy, mem_insert_of_mem hiy⟩)⟩
        refine ⟨idx x, fun hx => hHt.1 x (hd x (by simpa [B] using mem_map_of_mem idx.symm.toEmbedding hx)), fun a ha => ?_⟩
        change H.Adj (idx.symm (idx x)) (idx.symm a); rw [Equiv.symm_apply_apply]; exact hd _ (mem_map_of_mem idx.symm.toEmbedding ha)⟩
  obtain ⟨hm, G, ht, hS⟩ : Erdos902.f n ∈ {m : ℕ | n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G n} := Nat.sInf_mem hex
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hdom {A : Finset (Fin (Erdos902.f (k + 1)))} (hA : #A ≤ k + 1) : ∃ v ∉ A, ∀ a ∈ A, G.Adj v a := by
    obtain ⟨B, hAB, _, hB⟩ := exists_subsuperset_card_eq (subset_univ A) hA (by simpa using hm)
    obtain ⟨v, hv, hd⟩ := hS B hB
    exact ⟨v, fun h => hv (hAB h), fun a ha => hd a (hAB ha)⟩
  have hb := many_lower G ht (k + 2) (by omega) k univ fun A _ hA => by
    by_contra! hsm
    obtain ⟨x, hx, hxd⟩ := hdom (Nat.lt_succ_iff.1 hsm)
    obtain ⟨y, _, hyd⟩ := hdom ((card_insert_le x A).trans (Nat.add_le_add_right hA 1))
    have hyD : ∀ z ∈ A, G.Adj y z := fun z hz => hyd z (mem_insert_of_mem hz)
    exact ((ht.2 x y fun he => hx (by simpa [he] using hyD)).1 (hxd y (by simpa using hyD))) (hyd x (mem_insert_self ..))
  simp only [card_univ, Fintype.card_fin] at hb
  have hnat : (k + 1) * 2 ^ (k + 1) ≤ 2 * Erdos902.f (k + 1) := by rw [pow_succ]; nlinarith [one_le_pow₀ (show 1 ≤ (2 : ℕ) by decide) (n := k)]
  have hreal : ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) ≤ 2 * (Erdos902.f (k + 1) : ℝ) := by exact_mod_cast hnat
  linarith
