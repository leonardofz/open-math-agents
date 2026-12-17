import FormalConjectures.ErdosProblems.«712»

open Filter Finset Hypergraph
open scoped Topology Classical

theorem OMA.solution : type_of% @Erdos712.erdos_712.variants.graph_case := by
  have hto {α : Type} [DecidableEq α] {x y : Sym2 α} (hx : ¬ x.IsDiag) (hy : ¬ y.IsDiag)
      (h : x.toFinset = y.toFinset) : x = y := by
    induction x with | h a b =>
    induction y with | h c d =>
    simp only [Sym2.mk_isDiag_iff, Sym2.toFinset_mk_eq] at hx hy h
    have ha : a ∈ ({c, d} : Finset α) := h ▸ mem_insert_self ..
    have hb : b ∈ ({c, d} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | exact Sym2.eq_swap | exact (hx rfl).elim
  have hEq (n k : ℕ) (hk : 2 ≤ k) : cliqueExtremalNumber n 2 k = #(SimpleGraph.turanGraph n (k - 1)).edgeFinset := by
    have cEq (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] : #(G.edgeFinset.image Sym2.toFinset) = #G.edgeFinset :=
      card_image_of_injOn fun _ hx _ hy => hto (G.not_isDiag_of_mem_edgeFinset hx) (G.not_isDiag_of_mem_edgeFinset hy)
    unfold cliqueExtremalNumber extremalNumber
    refine le_antisymm (Finset.sup_le fun H hH => ?_) ?_
    · simp only [mem_filter, mem_powerset] at hH
      obtain ⟨hM, h0⟩ := hH
      let G : SimpleGraph (Fin n) := ⟨fun u v => u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ H,
        ⟨fun u v h => ⟨h.1.symm, pair_comm u v ▸ h.2⟩⟩, ⟨fun _ h => h.1 rfl⟩⟩
      have im : G.edgeFinset.image Sym2.toFinset = H := by
        ext e; simp only [mem_image, SimpleGraph.mem_edgeFinset]
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact z.ind (fun _ _ hz => by simpa [Sym2.toFinset_mk_eq] using hz.2) hz
        · intro he
          obtain ⟨u, v, q, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 (hM he)).2
          exact ⟨s(u, v), ⟨q, he⟩, Sym2.toFinset_mk_eq⟩
      have g : G.CliqueFree (k - 1 + 1) := by
        rw [show k - 1 + 1 = k by omega]
        refine fun S hS => h0 ⟨S, hS.card_eq, fun e he => ?_⟩
        obtain ⟨hA, hc2⟩ := mem_powersetCard.1 he
        obtain ⟨u, v, q, rfl⟩ := card_eq_two.1 hc2
        exact (hS.isClique (hA (by simp)) (hA (by simp)) q).2
      have hl := g.card_edgeFinset_le; dsimp only at hl
      rw [Fintype.card_fin, ← SimpleGraph.card_edgeFinset_turanGraph] at hl
      rw [← im, cEq G]; exact hl
    · let T := SimpleGraph.turanGraph n (k - 1)
      have hmem : T.edgeFinset.image Sym2.toFinset ∈ ((univ : Finset (Fin n)).powersetCard 2).powerset.filter
          (fun H => ¬ H.ContainsCompleteHypergraph 2 k) := by
        rw [mem_filter, mem_powerset]
        refine ⟨fun e he => ?_, fun ⟨S, hB, hC⟩ => ?_⟩
        · obtain ⟨z, hz, rfl⟩ := mem_image.1 he
          exact mem_powersetCard.2 ⟨subset_univ _, Sym2.card_toFinset_of_not_isDiag _ (T.not_isDiag_of_mem_edgeFinset hz)⟩
        · refine (show T.CliqueFree k from (show k = k - 1 + 1 by omega) ▸ SimpleGraph.turanGraph_cliqueFree (by omega)) S ⟨fun u hu v hv q => ?_, hB⟩
          obtain ⟨z, hz, hze⟩ := mem_image.1 (hC (mem_powersetCard.2 ⟨by simpa [insert_subset_iff] using And.intro hu hv, card_pair q⟩))
          rw [hto (T.not_isDiag_of_mem_edgeFinset hz) (by simpa [Sym2.mk_isDiag_iff] using q) (hze.trans Sym2.toFinset_mk_eq.symm)] at hz
          exact SimpleGraph.mem_edgeFinset.1 hz
      exact (cEq T).symm.trans_le (Finset.le_sup (f := card) (by convert hmem))
  intro k hk
  let r := k - 1
  have hr : 1 ≤ r := by omega
  have hrR : (r : ℝ) = k - 1 := by dsimp [r]; rw [Nat.cast_sub (by omega)]; norm_num
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; norm_num
  let c : ℝ := (r - 1) / (2 * r)
  have hs : Tendsto (fun n : ℕ => (cliqueExtremalNumber n 2 k : ℝ) / n ^ 2) atTop (𝓝 c) := by
    have hlow : Tendsto (fun n : ℕ => c - ((r : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).sub
        ((tendsto_const_nhds (x := (r : ℝ) ^ 2 + 1)).div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hEq n k hk]
      have h1 := SimpleGraph.card_edgeFinset_turanGraph (n := n) (r := r)
      set X := (n ^ 2 - (n % r) ^ 2) * (r - 1)
      have hd : 2 * r * (X / (2 * r)) ≤ 2 * r * #(SimpleGraph.turanGraph n r).edgeFinset :=
        Nat.mul_le_mul_left _ (h1 ▸ Nat.le_add_right _ _)
      have := Nat.div_add_mod X (2 * r); have := Nat.mod_lt X (by omega : 0 < 2 * r)
      have h5 : (n % r) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.mod_lt n hr).le 2
      have h6 : (n % r) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.mod_le n r) 2
      have : X + (n % r) ^ 2 * (r - 1) = (r - 1) * n ^ 2 := by dsimp [X]; rw [← add_mul, Nat.sub_add_cancel h6, mul_comm]
      have : (n % r) ^ 2 * (r - 1) ≤ r ^ 2 * r := Nat.mul_le_mul h5 (by omega)
      have N : ((r - 1 : ℕ) : ℝ) * n ^ 2 ≤ 2 * r * #(SimpleGraph.turanGraph n r).edgeFinset + (r : ℝ) ^ 2 * r + 2 * r := by
        exact_mod_cast (by nlinarith : (r - 1) * n ^ 2 ≤ 2 * r * #(SimpleGraph.turanGraph n r).edgeFinset + r ^ 2 * r + 2 * r)
      rw [hr1] at N
      have hn2 : (0 : ℝ) < n ^ 2 := by positivity
      rw [le_div_iff₀ hn2, sub_mul, div_mul_cancel₀ _ hn2.ne']
      dsimp [c, r] at N ⊢; rw [div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ (by positivity)]; nlinarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hEq n k hk, div_le_iff₀ (by positivity)]
      have N : ((2 * r * #(SimpleGraph.turanGraph n r).edgeFinset : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * n ^ 2 :=
        by exact_mod_cast SimpleGraph.mul_card_edgeFinset_turanGraph_le (n := n) (r := r)
      push_cast [hr1] at N; dsimp [c, r] at N ⊢; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) / (1 - 1 / (n : ℝ))) atTop (𝓝 ((2 : ℝ) / 1)) :=
    tendsto_const_nhds.div h1 one_ne_zero
  have hp := hs.mul (by simpa using h2 : Tendsto (fun n : ℕ => (2 : ℝ) / (1 - 1 / (n : ℝ))) atTop (𝓝 2))
  rw [show c * 2 = 1 - 1 / ((k : ℝ) - 1) by have : (0 : ℝ) < r := (by positivity); dsimp [c]; rw [← hrR]; field_simp] at hp
  refine hp.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega)]
  push_cast; field_simp
