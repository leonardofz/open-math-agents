import FormalConjectures.ErdosProblems.«597»

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace Baum597

abbrev W := (ω₁ : Ordinal.{0}).ToType
abbrev Grid := W ×ₗ W
abbrev Tree := List W

private def G : SimpleGraph Tree where
  Adj x y := (∃ i, x = i :: y) ∨ ∃ i, y = i :: x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Nat.succ_ne_self _ (congrArg List.length h).symm⟩

private def inside (x y : Grid) : Prop :=
  (ofLex x).1 < (ofLex y).1 ∧ (ofLex y).1 < (ofLex y).2 ∧ (ofLex y).2 < (ofLex x).2

private def host : SimpleGraph Grid where
  Adj x y := inside x y ∨ inside y x
  symm.symm := fun _ _ => Or.symm
  loopless.irrefl := fun _ h => h.elim (fun p => lt_irrefl _ p.1) (fun p => lt_irrefl _ p.1)

private theorem initial_countable (a : W) : (Iic a).Countable := by
  have h : (Iio a).Countable := le_aleph0_iff_set_countable.1 <| lt_aleph_one_iff.1 <|
    by simpa [W] using mk_Iio_lt a (by simp [W])
  simpa only [Iio_insert] using h.insert a

private theorem uncountable_W : ¬ (univ : Set W).Countable := by
  rw [← le_aleph0_iff_set_countable, mk_univ, mk_toType, card_omega]
  exact not_le.2 aleph0_lt_aleph_one

private theorem two_rows (s : Set Grid) (ht : typeLT s = (ω₁ : Ordinal.{0}) * ω) :
    ∃ a r : W, a < r ∧ ¬ ({b | toLex (a, b) ∈ s} : Set W).Countable ∧
      ¬ ({b | toLex (r, b) ∈ s} : Set W).Countable := by
  classical
  obtain ⟨e⟩ := Ordinal.type_eq.1 <| show typeLT (ℕ ×ₗ W) = typeLT s by
    rw [ht]; exact (type_prod_lex (α := W) (β := ℕ) (· < ·) (· < ·)).trans
      (congrArg₂ _ (type_toType _) type_nat_lt)
  let f (n : ℕ) (x : W) : Grid := (e (toLex (n, x))).1
  have ord {i j} (lt : i < j) x y : f i x < f j y :=
    e.map_rel_iff.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inl lt))
  let R (n : ℕ) (a : W) := {b | toLex (a, b) ∈ range (f n)}
  have ex (n : ℕ) : ∃ a, ¬ (R n a).Countable := by
    by_contra! all
    obtain ⟨x₀⟩ : Nonempty W := nonempty_toType_iff.2 (omega_pos 1).ne'
    have hc : (range (f n)).Countable :=
      ((initial_countable (ofLex (f (n + 1) x₀)).1).biUnion fun a _ =>
        (all a).image fun b => toLex (a, b)).mono <| by
          rintro _ ⟨x, rfl⟩
          exact mem_iUnion₂.2 ⟨_, Prod.Lex.monotone_fst _ _ (ord (Nat.lt_succ_self n) x x₀).le, _, ⟨x, rfl⟩, rfl⟩
    exact uncountable_W (countable_of_injective_of_countable_image
      (show Function.Injective (f n) from fun _ _ h =>
        congrArg (fun p : ℕ ×ₗ W => (ofLex p).2) (e.injective (Subtype.ext h))).injOn
      (by simpa using hc))
  obtain ⟨a, ha⟩ := ex 0; obtain ⟨r, hr⟩ := ex 1
  have incl n v : R n v ⊆ {b | toLex (v, b) ∈ s} := by
    rintro b ⟨x, hx⟩; change toLex (v, b) ∈ s; rw [← hx]; exact (e (toLex (n, x))).2
  refine ⟨a, r, ?_, fun h => ha (h.mono (incl 0 a)), fun h => hr (h.mono (incl 1 r))⟩
  by_contra bad
  obtain ⟨b, y, hy⟩ : (R 1 r).Nonempty := nonempty_iff_ne_empty.2 fun h => hr (h ▸ countable_empty)
  exact ha <| (initial_countable b).mono fun c ⟨x, hx⟩ => by
    have := ord (by decide : 0 < 1) x y; rw [hx, hy] at this
    exact (Prod.Lex.toLex_lt_toLex.1 this).elim (fun h => (bad h).elim) fun h => h.2.le

private theorem ucn {x y z w : Tree} (hne : x ≠ y) (hxz : G.Adj x z)
    (hyz : G.Adj y z) (hxw : G.Adj x w) (hyw : G.Adj y w) : z = w := by
  have longer {a b c : Tree} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c) :
      a.length < b.length ∨ a.length < c.length := by
    have par {u v : Tree} (h : G.Adj u v) (hl : v.length ≤ u.length) : u.tail = v := by
      rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · simp [h]
      · rw [h, List.length_cons] at hl; omega
    by_contra! h; exact hbc ((par hab h.1).symm.trans (par hac h.2))
  by_contra hzw
  have := longer hxz hxw hzw; have := longer hyz hyw hzw
  have := longer hxz.symm hyz.symm hne; have := longer hxw.symm hyw.symm hne; omega

theorem disproof : ¬ (type_of% @Erdos597.erdos_597) := by
  classical
  intro universal
  have hcard : #Tree ≤ ℵ_ 1 := (mk_list_le_max W).trans <| by
    rw [mk_toType, card_omega, max_eq_right (aleph0_le_aleph 1)]
  have hcf : G.CliqueFree 4 := SimpleGraph.cliqueFree_iff.2 <| isEmpty_iff.2 fun f => by
    have adj (i j : Fin 4) (h : i ≠ j) := f.toHom.map_adj h
    exact (by decide : (2 : Fin 4) ≠ 3) (f.toEmbedding.injective <|
      ucn (f.toEmbedding.injective.ne (by decide : (0 : Fin 4) ≠ 1))
        (adj 0 2 (by decide)) (adj 1 2 (by decide)) (adj 0 3 (by decide)) (adj 1 3 (by decide)))
  have hrect : ¬ ∃ A B : Set Tree, Disjoint A B ∧ A.Infinite ∧ B.Infinite ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
    rintro ⟨A, B, _, ha, hb, h⟩
    obtain ⟨x, hx⟩ := ha.nonempty; obtain ⟨y, hy, hyx⟩ := ha.exists_notMem_finset {x}
    obtain ⟨z, hz⟩ := hb.nonempty; obtain ⟨w, hw, hwz⟩ := hb.exists_notMem_finset {z}
    exact hwz (Finset.mem_singleton.2 (ucn (by simpa using hyx)
      (h y hy w hw) (h x hx w hw) (h y hy z hz) (h x hx z hz)))
  obtain ⟨e⟩ := Ordinal.type_eq.1 <| show typeLT Grid = typeLT ((ω₁ ^ (2 : ℕ) : Ordinal.{0}).ToType) by
    change type (Prod.Lex (α := W) (β := W) (· < ·) (· < ·)) = _
    rw [type_prod_lex, type_toType, type_toType]; simp [pow_two]
  let blue := host.comap e.symm
  rcases universal Tree G hcard hcf hrect blueᶜ blue isCompl_compl.symm with ⟨s, hs, htype⟩ | ⟨f, hf, hmap⟩
  · let g : s → Grid := fun x => e.symm x.1
    obtain ⟨a, r, har, ha, hr⟩ := two_rows (range g)
      (((show StrictMono g from fun _ _ h => e.symm.map_rel_iff.2 h).orderIso g).toRelIsoLT.ordinalType_congr.symm.trans htype)
    have unb {X : Set W} (hX : ¬ X.Countable) u : ∃ b ∈ X, u < b := by
      by_contra! h; exact hX ((initial_countable u).mono h)
    obtain ⟨v, ⟨y, hy⟩, hrv⟩ := unb hr r; obtain ⟨b, ⟨x, hx⟩, hvb⟩ := unb ha v
    have edge : host.Adj (toLex (a, b)) (toLex (r, v)) := Or.inl ⟨har, hrv, hvb⟩
    exact ((blue.compl_adj _ _).1 (hs x.2 y.2 fun h => edge.ne (by rw [← hx, ← hy]; exact congrArg e.symm h))).2
      (by simpa [blue, g, hx, hy] using edge)
  · let g := e.symm ∘ f
    let t := Function.argmin fun t => (ofLex (g t)).1
    let b := (ofLex (g t)).2
    refine uncountable_W (((((initial_countable b).prod (initial_countable b)).image toLex).preimage
      ((e.symm.injective.comp hf).comp (fun _ _ eq => (List.cons.inj eq).1 : Function.Injective (· :: t)))).mono
      fun a _ => ?_)
    rcases hmap t (a :: t) (Or.inr ⟨a, rfl⟩) with h | h
    · exact ⟨ofLex (g (a :: t)), ⟨(h.2.1.trans h.2.2).le, h.2.2.le⟩, rfl⟩
    · exact (Function.not_lt_argmin (fun t => (ofLex (g t)).1) (a :: t) h.1).elim

end Baum597

theorem OMA.disproof : ¬ (type_of% @Erdos597.erdos_597) := Baum597.disproof
