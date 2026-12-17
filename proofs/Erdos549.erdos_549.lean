import FormalConjectures.ErdosProblems.«549»

open SimpleGraph Finset

private abbrev T : SimpleGraph (Fin 4 ⊕ Fin 8) :=
  fromRel fun a b => (match a, b with | .inl i, .inr j => i == 0 || j == 0 | _, _ => false) = true

private def red : SimpleGraph (Fin 15) :=
  fromRel fun a b : Fin 15 => (a < b ∧
    ((a = 0 ∧ b ≤ 8) ∨ (1 ≤ a ∧ b ≤ 8 ∧ ¬((a ≤ 3 ∧ 4 ≤ b ∧ b ≤ 6) ∨ (a = 7 ∧ b = 8))) ∨
      9 ≤ a ∨ (1 ≤ a ∧ a ≤ 6 ∧ 9 ≤ b ∧ (b.1 - 9 = a.1 - 1 ∨ b.1 - 9 = a.1 % 6))))

private instance : DecidableRel red.Adj := by unfold red; infer_instance

private lemma exc (G : SimpleGraph (Fin 15)) [DecidableRel G.Adj]
    (hb : ∀ a b, G.Adj a b → 8 ≤ G.degree a → (G.neighborFinset a ∪ G.neighborFinset b).card < 12) :
    ¬ T.IsContained G := by
  rintro ⟨f⟩
  have h1 : ∀ j : Fin 8, G.Adj (f (.inl 0)) (f (.inr j)) := fun j => f.toHom.map_adj (by simp [T])
  have h2 : ∀ i : Fin 4, G.Adj (f (.inr 0)) (f (.inl i)) := fun i => (f.toHom.map_adj (by simp [T])).symm
  have hd : 8 ≤ G.degree (f (.inl 0)) := by
    simpa [card_neighborFinset_eq_degree] using
      card_le_card_of_injOn (s := univ) (fun j : Fin 8 => f (.inr j))
        (fun j _ => (mem_neighborFinset ..).2 (h1 j)) fun _ _ _ _ h => Sum.inr.inj (f.injective h)
  have hu : 12 ≤ (G.neighborFinset (f (.inl 0)) ∪ G.neighborFinset (f (.inr 0))).card := by
    simpa using card_le_card_of_injOn (s := univ) f (by
      rintro (i | j) _
      · exact mem_union_right _ ((mem_neighborFinset ..).2 (h2 i))
      · exact mem_union_left _ ((mem_neighborFinset ..).2 (h1 j)))
      fun _ _ _ _ h => f.injective h
  exact hu.not_gt (hb _ _ (h1 0) hd)

theorem OMA.solution : type_of% @Erdos549.erdos_549 := by
  intro h
  have ht : T.IsTree := isTree_iff_connected_and_card.2 ⟨(connected_iff_exists_forall_reachable _).2 ⟨.inl 0, by
    rintro (i | j)
    · exact (show T.Adj (.inl 0) (.inr 0) by simp [T]).reachable.trans
        (show T.Adj (.inl i) (.inr 0) by simp [T]).reachable.symm
    · exact (show T.Adj (.inl 0) (.inr j) by simp [T]).reachable⟩,
    by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]; decide +kernel⟩
  have hr : sInf {n | ∀ C : SimpleGraph (Fin n), T.IsContained C ∨ T.IsContained Cᶜ} = 15 :=
    h 4 (by decide) T ht (fun _ _ => by simp [T]) (fun _ _ => by simp [T])
  have hm := hr ▸ Nat.sInf_mem (by by_contra hS; rw [Set.not_nonempty_iff_eq_empty.1 hS, Nat.sInf_empty] at hr; omega)
  exact (hm red).elim (exc red (by decide +kernel)) (exc redᶜ (by decide +kernel))
