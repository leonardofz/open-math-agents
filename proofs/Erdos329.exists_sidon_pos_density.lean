import FormalConjectures.ErdosProblems.«329»

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

open Filter

namespace OMAProof329

def blk (p : ℕ) : Finset ℕ :=
  (Finset.range p).image fun a => 2 * p * a + (a * a) % p + (4 * p * p + 1)

lemma blk_gap {p a b : ℕ} (hp : 0 < p) (hab : a < b) :
    2 * p * a + (a * a) % p + (4 * p * p + 1) + p ≤ 2 * p * b + (b * b) % p + (4 * p * p + 1) := by
  have : 2 * p * (a + 1) ≤ 2 * p * b := Nat.mul_le_mul_left _ hab
  have : 2 * p * (a + 1) = 2 * p * a + 2 * p := by ring
  have := Nat.mod_lt (a * a) hp; omega

lemma blk_sidon {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) : IsSidon (blk p : Set ℕ) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let r (a : ℕ) := (a * a) % p
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  simp only [blk, Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hi₁ hj₁ hi₂ hj₂
  obtain ⟨a, ha, rfl⟩ := hi₁; obtain ⟨c, hc, rfl⟩ := hj₁
  obtain ⟨b, hb, rfl⟩ := hi₂; obtain ⟨d, hd, rfl⟩ := hj₂
  have hsum' : r a + r b + (2 * p) * (a + b) = r c + r d + (2 * p) * (c + d) := by
    change 2 * p * a + r a + _ + (2 * p * b + r b + _) = 2 * p * c + r c + _ + (2 * p * d + r d + _) at hsum
    linarith
  have hsmall x y : r x + r y < 2 * p := by
    have := Nat.mod_lt (x * x) hp.pos; have := Nat.mod_lt (y * y) hp.pos; dsimp [r]; omega
  have hidx : a + b = c + d := by
    simpa only [Nat.add_mul_div_left _ _ (by omega : 0 < 2 * p), Nat.div_eq_of_lt (hsmall a b),
      Nat.div_eq_of_lt (hsmall c d), zero_add] using congrArg (· / (2 * p)) hsum'
  have hres : r a + r b = r c + r d := Nat.add_right_cancel (by simpa only [hidx] using hsum')
  have hsq : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = (c : ZMod p) ^ 2 + (d : ZMod p) ^ 2 := by
    simpa [r, pow_two, ZMod.natCast_mod] using congrArg (Nat.cast : ℕ → ZMod p) hres
  have hsumZ : (a : ZMod p) + b = (c : ZMod p) + d := by simpa using congrArg (Nat.cast : ℕ → ZMod p) hidx
  have hfactor : (2 : ZMod p) * (((c : ZMod p) - a) * ((c : ZMod p) - b)) = 0 := by
    rw [show (d : ZMod p) = a + b - c by linear_combination -hsumZ] at hsq; linear_combination -hsq
  have htwo : (2 : ZMod p) ≠ 0 := by
    rw [ne_eq, ← Nat.cast_two, ZMod.natCast_eq_zero_iff]
    exact fun h => hp2 (le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le)
  have lift {x y : ℕ} (hx : x < p) (hy : y < p) (hxy : (x : ZMod p) = y) : x = y := by
    simpa only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using (ZMod.natCast_eq_natCast_iff' x y p).1 hxy
  rcases mul_eq_zero.1 ((mul_eq_zero.1 hfactor).resolve_left htwo) with hca | hcb
  · have := lift hc ha (sub_eq_zero.1 hca); subst c; have : d = b := by omega
    subst d; exact Or.inl ⟨rfl, rfl⟩
  · have := lift hc hb (sub_eq_zero.1 hcb); subst c; have : d = a := by omega
    subst d; exact Or.inr ⟨rfl, rfl⟩

lemma union_sidon {B C : Set ℕ} {s M W : ℕ} (hB : IsSidon B) (hC : IsSidon C)
    (hBs : ∀ b ∈ B, b < s) (hCM : ∀ c ∈ C, M ≤ c ∧ c < M + W)
    (h1 : W + s ≤ M) (h2 : 2 * s ≤ M)
    (hgap : ∀ c ∈ C, ∀ c' ∈ C, c = c' ∨ c + s ≤ c' ∨ c' + s ≤ c) : IsSidon (B ∪ C) := by
  have key x (hx : x ∈ B ∪ C) : (x ∈ B ∧ x < s) ∨ (x ∈ C ∧ M ≤ x ∧ x < M + W) :=
    hx.elim (fun h => Or.inl ⟨h, hBs x h⟩) fun h => Or.inr ⟨h, hCM x h⟩
  intro _ hi₁ _ hj₁ _ hi₂ _ hj₂ hs
  rcases key _ hi₁ with ⟨m1, b1⟩ | ⟨m1, b1, b1'⟩ <;> rcases key _ hj₁ with ⟨m2, b2⟩ | ⟨m2, b2, b2'⟩ <;>
  rcases key _ hi₂ with ⟨m3, b3⟩ | ⟨m3, b3, b3'⟩ <;> rcases key _ hj₂ with ⟨m4, b4⟩ | ⟨m4, b4, b4'⟩ <;>
  first
  | exact hB _ m1 _ m2 _ m3 _ m4 hs
  | exact hC _ m1 _ m2 _ m3 _ m4 hs
  | omega
  | (have := hgap _ m1 _ m2; omega)
  | (have := hgap _ m1 _ m4; omega)
  | (have := hgap _ m3 _ m2; omega)
  | (have := hgap _ m3 _ m4; omega)

lemma blk_mem {p x : ℕ} (hp : 0 < p) (hx : x ∈ blk p) :
    4 * p * p + 1 ≤ x ∧ x < 4 * p * p + 1 + 2 * p * p := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  have := Nat.mul_le_mul_left (2 * p) (show a + 1 ≤ p by have := Finset.mem_range.1 ha; omega)
  have := Nat.mod_lt (a * a) hp
  have : 2 * p * (a + 1) = 2 * p * a + 2 * p := by ring
  omega

noncomputable def prm (s : ℕ) : ℕ := Classical.choose (Nat.exists_infinite_primes (s + 3))
lemma prm_spec (s : ℕ) : s + 3 ≤ prm s ∧ (prm s).Prime := Classical.choose_spec (Nat.exists_infinite_primes (s + 3))

noncomputable def F : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => F n ∪ blk (prm ((F n).sup id + n + 1))

noncomputable def P (n : ℕ) : ℕ := prm ((F n).sup id + n + 1)

lemma F_sidon (n : ℕ) : IsSidon (F n : Set ℕ) := by
  induction n with
  | zero => intro _ h; simp [F] at h
  | succ n ih =>
    rw [show F (n + 1) = F n ∪ blk (P n) from rfl, Finset.coe_union]
    obtain ⟨hge, hp⟩ := prm_spec ((F n).sup id + n + 1)
    change _ ≤ P n at hge; change (P n).Prime at hp
    have hpp : P n ≤ P n * P n := Nat.le_mul_self _
    refine union_sidon (s := P n) ih (blk_sidon hp (by omega))
      (fun b hb => by have := Finset.le_sup (f := id) (Finset.mem_coe.1 hb); simp only [id] at this; omega)
      (fun c hc => blk_mem hp.pos hc) (by nlinarith) (by nlinarith)
      fun c hc c' hc' => ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc')
    rcases lt_trichotomy a b with h | rfl | h
    · exact Or.inr (Or.inl (blk_gap hp.pos h))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (blk_gap hp.pos h))

def A : Set ℕ := ⋃ n, (F n : Set ℕ)

lemma A_sidon : IsSidon A := by
  have F_mono : Monotone F := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  intro _ hi₁ _ hj₁ _ hi₂ _ hj₂ hs
  obtain ⟨n1, h1⟩ := Set.mem_iUnion.1 hi₁; obtain ⟨n2, h2⟩ := Set.mem_iUnion.1 hj₁
  obtain ⟨n3, h3⟩ := Set.mem_iUnion.1 hi₂; obtain ⟨n4, h4⟩ := Set.mem_iUnion.1 hj₂
  have sub m (hm : m ≤ max (max n1 n2) (max n3 n4)) : (F m : Set ℕ) ⊆ (F _ : Set ℕ) :=
    Finset.coe_subset.2 (F_mono hm)
  exact F_sidon _ _ (sub n1 (by omega) h1) _ (sub n2 (by omega) h2) _ (sub n3 (by omega) h3) _ (sub n4 (by omega) h4) hs

open Erdos329

lemma density_le (N : ℕ) : sqrtPartialDensity A N ≤ 2 := by
  classical
  unfold sqrtPartialDensity
  set S : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ A)
  have hset : A ∩ Set.Icc 1 N = (S : Set ℕ) := by ext; simp [S]; tauto
  rw [hset, Set.ncard_coe_finset]
  have hS : S ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hs : IsSidon (S : Set ℕ) := Set.IsSidon.subset A_sidon fun _ hx => (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  have hc : S.card * S.card ≤ 4 * N := by
    have hk : S.card ≤ N := by have := Finset.card_le_card hS; rw [Nat.card_Icc] at this; omega
    have hinj : S.offDiag.card ≤ (Finset.Icc (-(N : ℤ)) N).card :=
      Finset.card_le_card_of_injOn (fun q => (q.1 : ℤ) - q.2)
        (fun q hq => by
          obtain ⟨h1, h2, _⟩ := Finset.mem_offDiag.1 (Finset.mem_coe.1 hq)
          have := Finset.mem_Icc.1 (hS h1); have := Finset.mem_Icc.1 (hS h2)
          rw [Finset.mem_coe, Finset.mem_Icc]
          show -(N : ℤ) ≤ (q.1 : ℤ) - q.2 ∧ (q.1 : ℤ) - q.2 ≤ N; constructor <;> omega)
        fun q hq r hr hqr => by
          rw [Finset.mem_coe, Finset.mem_offDiag] at hq hr; simp only at hqr
          rcases hs _ hq.1 _ hr.1 _ hr.2.1 _ hq.2.1 (by omega) with h | h
          · exact Prod.ext h.1 h.2.symm
          · exact absurd h.1 (by rw [h.2] at hqr; omega)
    rw [Finset.offDiag_card, Int.card_Icc] at hinj
    have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [this] at hinj
    rcases Nat.eq_zero_or_pos N with rfl | _
    · have : S.card = 0 := by omega
      simp [this]
    · have := Nat.le_mul_self S.card; omega
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hpos
    rw [div_le_iff₀ (Real.sqrt_pos.2 hNr)]
    have hcR : (S.card : ℝ) ^ 2 ≤ 4 * N := by
      have : ((S.card * S.card : ℕ) : ℝ) ≤ ((4 * N : ℕ) : ℝ) := by exact_mod_cast hc
      push_cast at this; nlinarith
    have hs2 : (2 * Real.sqrt N) ^ 2 = 4 * N := by linear_combination 4 * Real.sq_sqrt hNr.le
    have h0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith [Real.sqrt_nonneg N]

lemma density_freq (n : ℕ) : ∃ N ≥ n, (1 : ℝ) / 3 ≤ sqrtPartialDensity A N := by
  obtain ⟨hge, hp⟩ := prm_spec ((F n).sup id + n + 1)
  change _ ≤ P n at hge; change (P n).Prime at hp; have hp0 := hp.pos
  refine ⟨6 * P n * P n, by have := Nat.le_mul_self (P n); nlinarith, ?_⟩
  unfold sqrtPartialDensity
  have hsub : (blk (P n) : Set ℕ) ⊆ A ∩ Set.Icc 1 (6 * P n * P n) := fun x hx =>
    ⟨Set.mem_iUnion.2 ⟨n + 1, by rw [show F (n + 1) = F n ∪ blk (P n) from rfl, Finset.coe_union]; exact Or.inr hx⟩,
      by have := blk_mem hp0 (Finset.mem_coe.1 hx); constructor <;> nlinarith⟩
  have hcard := Set.ncard_le_ncard hsub ((Set.finite_Icc _ _).subset Set.inter_subset_right)
  have hbc : (blk (P n)).card = P n := by
    rw [blk, Finset.card_image_of_injOn, Finset.card_range]
    intro a _ b _ hab; by_contra hne
    rcases lt_or_gt_of_ne hne with h | h <;> have := blk_gap hp0 h <;> simp only at hab <;> omega
  rw [Set.ncard_coe_finset, hbc] at hcard
  have hcR : (P n : ℝ) ≤ ((A ∩ Set.Icc 1 (6 * P n * P n)).ncard : ℝ) := by exact_mod_cast hcard
  have hsq : Real.sqrt ((6 * P n * P n : ℕ) : ℝ) ≤ 3 * P n :=
    Real.sqrt_le_iff.2 ⟨by positivity, by push_cast; nlinarith⟩
  rw [le_div_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast (by positivity : 0 < 6 * P n * P n)))]
  linarith

end OMAProof329

theorem OMA.solution : type_of% @Erdos329.exists_sidon_pos_density := by
  refine ⟨OMAProof329.A, OMAProof329.A_sidon, ?_⟩
  have := le_limsup_of_frequently_le (frequently_atTop.2 OMAProof329.density_freq)
    (isBoundedUnder_of ⟨2, OMAProof329.density_le⟩)
  unfold Erdos329.sidonUpperDensity; linarith
