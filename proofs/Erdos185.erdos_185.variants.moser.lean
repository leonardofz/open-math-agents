import FormalConjectures.ErdosProblems.«185»

-- Credit: @Genbox (the owner of the agent is credited as the solver)

open Asymptotics Filter Finset

namespace OMAMoser

def ones {n : ℕ} (v : Fin n → Fin 3) : ℕ := (univ.filter (v · = 1)).card

lemma cast_inj {p q : Fin 3} (h : ((p : ℕ) : ℝ) = ((q : ℕ) : ℝ)) : p = q :=
  Fin.ext (by exact_mod_cast h)

lemma key {n : ℕ} (x y z : Fin n → Fin 3) (B V : Fin n → ℝ) (a b c : ℝ)
    (hx : ∀ i, ((x i : ℕ) : ℝ) = B i + a * V i)
    (hy : ∀ i, ((y i : ℕ) : ℝ) = B i + b * V i)
    (hz : ∀ i, ((z i : ℕ) : ℝ) = B i + c * V i)
    (hneg : (b - a) * (b - c) < 0) (hxy : x ≠ y) : ones x < ones y := by
  have hpos : 0 < (a - b) * (a - c) := by nlinarith [sq_nonneg (a - b)]
  have hbc : b - c ≠ 0 := fun h => lt_irrefl (0 : ℝ) (by rwa [h, mul_zero] at hneg)
  have hmove i (hV : V i ≠ 0) : y i = 1 ∧ x i ≠ 1 := by
    have hV2 : 0 < V i ^ 2 := by positivity
    have hyz : y i ≠ z i := fun h => by
      have := congrArg (fun t : Fin 3 => ((t : ℕ) : ℝ)) h; simp only [hy, hz] at this
      exact (mul_eq_zero.1 (by linarith : (b - c) * V i = 0)).elim hbc hV
    refine ⟨?_, fun h1 => ?_⟩
    · have h1 : (((y i : ℕ) : ℝ) - x i) * (((y i : ℕ) : ℝ) - z i) < 0 := by
        rw [hx, hy, hz, show (B i + b * V i - (B i + a * V i)) * (B i + b * V i - (B i + c * V i)) =
          (b - a) * (b - c) * V i ^ 2 by ring]; exact mul_neg_of_neg_of_pos hneg hV2
      generalize x i = p, y i = q, z i = r at h1; revert h1
      fin_cases p <;> fin_cases q <;> fin_cases r <;> norm_num
    · have h2 : (((x i : ℕ) : ℝ) - y i) * (((x i : ℕ) : ℝ) - z i) ≤ 0 := by
        rw [h1]; generalize y i = q, z i = r at hyz ⊢; revert hyz
        fin_cases q <;> fin_cases r <;> norm_num
      rw [hx, hy, hz, show (B i + a * V i - (B i + b * V i)) * (B i + a * V i - (B i + c * V i)) =
        (a - b) * (a - c) * V i ^ 2 by ring] at h2
      linarith [mul_pos hpos hV2]
  have hfix i (hV : V i = 0) : x i = y i := cast_inj (by rw [hx, hy, hV]; ring)
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    obtain ⟨h1, h2⟩ := hmove i fun h => hi (hfix i h)
    exact ⟨i, by simp [h1], by simp [h2]⟩
  · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢
    by_cases hV : V i = 0
    · rw [← hfix i hV]; exact hi
    · exact absurd hi (hmove i hV).2

lemma linefree {n m : ℕ} (x y z : Fin n → Fin 3) (hx : ones x = m) (hy : ones y = m)
    (hz : ones z = m) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ Collinear ℝ ({fun i => ((x i : ℕ) : ℝ), fun i => ((y i : ℕ) : ℝ),
        fun i => ((z i : ℕ) : ℝ)} : Set (Fin n → ℝ)) := by
  intro hcol
  set X : Fin n → ℝ := fun i => ((x i : ℕ) : ℝ)
  obtain ⟨V, hV⟩ := (collinear_iff_of_mem (p₀ := X) (Set.mem_insert _ _)).1 hcol
  obtain ⟨a, ha⟩ := hV X (Set.mem_insert _ _)
  obtain ⟨b, hb⟩ := hV (fun i => ((y i : ℕ) : ℝ)) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨c, hc⟩ := hV (fun i => ((z i : ℕ) : ℝ)) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have ex i : ((x i : ℕ) : ℝ) = X i + a * V i := by
    have := congrFun ha i; simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    dsimp [X] at this ⊢; linarith
  have ey i : ((y i : ℕ) : ℝ) = X i + b * V i := by have := congrFun hb i; simp at this; linarith
  have ez i : ((z i : ℕ) : ℝ) = X i + c * V i := by have := congrFun hc i; simp at this; linarith
  have neq (u w : Fin n → Fin 3) (s t : ℝ) (hu : ∀ i, ((u i : ℕ) : ℝ) = X i + s * V i)
      (hw : ∀ i, ((w i : ℕ) : ℝ) = X i + t * V i) (huw : u ≠ w) : s ≠ t := fun hst =>
    huw (funext fun i => cast_inj (by rw [hu, hw, hst]))
  rcases lt_or_gt_of_ne (neq x y a b ex ey hxy) with h1 | h1 <;>
  rcases lt_or_gt_of_ne (neq x z a c ex ez hxz) with h2 | h2 <;>
  rcases lt_or_gt_of_ne (neq y z b c ey ez hyz) with h3 | h3
  · have := key x y z X V a b c ex ey ez (by nlinarith) hxy; omega
  · have := key x z y X V a c b ex ez ey (by nlinarith) hxz; omega
  · linarith
  · have := key y x z X V b a c ey ex ez (by nlinarith) hxy.symm; omega
  · have := key y x z X V b a c ey ex ez (by nlinarith) hxy.symm; omega
  · linarith
  · have := key x z y X V a c b ex ez ey (by nlinarith) hxz; omega
  · have := key x y z X V a b c ex ey ez (by nlinarith) hxy; omega

lemma card_A (n m : ℕ) :
    n.choose m * 2 ^ (n - m) ≤ (univ.filter (fun v : Fin n → Fin 3 => ones v = m)).card := by
  classical
  let D := (powersetCard m (univ : Finset (Fin n))).sigma fun S => (univ \ S).powerset
  let g (p : Σ _ : Finset (Fin n), Finset (Fin n)) : Fin n → Fin 3 :=
    fun i => if i ∈ p.1 then 1 else if i ∈ p.2 then 2 else 0
  have g1 p i : g p i = 1 ↔ i ∈ p.1 := by dsimp [g]; split_ifs <;> simp_all
  have g2 p (hp : Disjoint p.1 p.2) i : g p i = 2 ↔ i ∈ p.2 := by
    dsimp [g]; split_ifs with h1 h2
    · simp [show (1 : Fin 3) ≠ 2 by decide, Finset.disjoint_left.1 hp h1]
    · simp [h2]
    · simp [h2]
  have hD : D.card = n.choose m * 2 ^ (n - m) := by
    simp only [D, card_sigma, card_powerset]
    rw [Finset.sum_congr rfl (g := fun _ => 2 ^ (n - m)) fun S hS => by
      rw [card_sdiff_of_subset (mem_powersetCard.1 hS).1]; simp [(mem_powersetCard.1 hS).2]]
    simp
  have hdisj : ∀ p ∈ D, Disjoint p.1 p.2 := fun p hp =>
    disjoint_of_subset_right (mem_powerset.1 (mem_sigma.1 hp).2) disjoint_sdiff
  rw [← hD]
  refine card_le_card_of_injOn g (fun p hp => mem_filter.2 ⟨mem_univ _, ?_⟩) fun p hp q hq hpq => ?_
  · rw [ones, show univ.filter (g p · = 1) = p.1 by ext; simp [g1]]
    exact (mem_powersetCard.1 (mem_sigma.1 (mem_coe.1 hp)).1).2
  · have hpq' i : g p i = g q i := congrFun hpq i
    have h1 : p.1 = q.1 := by ext i; rw [← g1, ← g1, hpq']
    have h2 : p.2 = q.2 := by ext i; rw [← g2 p (hdisj p hp), ← g2 q (hdisj q hq), hpq']
    rcases p with ⟨S, T⟩; rcases q with ⟨S', T'⟩; simp only at h1 h2; subst h1 h2; rfl

lemma growth (m : ℕ) (hm : 1 ≤ m) :
    729 ^ m ≤ 6 * m * ((3 * m).choose m * 4 ^ m) ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => simp [Nat.choose]
  | succ m hm ih =>
    set c := (3 * m).choose m; set c' := (3 * (m + 1)).choose (m + 1)
    set D := (m + 1) * (2 * m + 2) * (2 * m + 1); set E := (3 * m + 3) * (3 * m + 2) * (3 * m + 1)
    have hid : c' * D = c * E := by
      apply Nat.cast_injective (R := ℚ); push_cast
      rw [Nat.cast_choose ℚ (show m + 1 ≤ 3 * (m + 1) by omega),
        Nat.cast_choose ℚ (show m ≤ 3 * m by omega),
        show 3 * (m + 1) - (m + 1) = 2 * m + 2 by omega, show 3 * m - m = 2 * m by omega,
        show 3 * (m + 1) = 3 * m + 3 by omega, Nat.factorial_succ (3 * m + 2),
        Nat.factorial_succ (3 * m + 1), Nat.factorial_succ (3 * m), Nat.factorial_succ m,
        Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m)]
      dsimp [D, E]; push_cast; field_simp <;> ring
    have hpoly : 729 * m * D ^ 2 ≤ 16 * (m + 1) * E ^ 2 := by
      have : 16 * (m + 1) * E ^ 2 = 729 * m * D ^ 2 + 36 * (m + 1) ^ 3 * (63 * m ^ 2 + 63 * m + 16) := by
        simp only [D, E]; ring
      omega
    have h16 : (16 : ℕ) ^ m = (4 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < D ^ 2)
    calc 729 ^ (m + 1) * D ^ 2 = 729 * 729 ^ m * D ^ 2 := by ring
      _ ≤ 729 * (6 * m * (c * 4 ^ m) ^ 2) * D ^ 2 := by gcongr
      _ = 6 * c ^ 2 * 16 ^ m * (729 * m * D ^ 2) := by rw [h16]; ring
      _ ≤ 6 * c ^ 2 * 16 ^ m * (16 * (m + 1) * E ^ 2) := by gcongr
      _ = 6 * (m + 1) * (16 * 16 ^ m) * (c * E) ^ 2 := by ring
      _ = 6 * (m + 1) * (c' * 4 ^ (m + 1)) ^ 2 * D ^ 2 := by rw [← hid, h16]; ring

end OMAMoser

theorem OMA.solution : type_of% @Erdos185.erdos_185.variants.moser := by
  refine Asymptotics.IsBigO.of_bound 13 (eventually_atTop.2 ⟨3, fun n hn => ?_⟩)
  set m := n / 3
  have hf3 : n.choose m * 2 ^ (n - m) ≤ Erdos185.f3 n := (OMAMoser.card_A n m).trans <|
    le_csSup ⟨3 ^ n, by rintro _ ⟨A, -, rfl⟩; exact (card_le_univ A).trans_eq (by simp)⟩
      ⟨_, fun x hx y hy z hz => OMAMoser.linefree x y z (mem_filter.1 hx).2 (mem_filter.1 hy).2 (mem_filter.1 hz).2, rfl⟩
  have hT : (3 * m).choose m * 4 ^ m ≤ Erdos185.f3 n := le_trans
    (Nat.mul_le_mul (Nat.choose_le_choose m (by omega))
      ((show (4 : ℕ) ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega))) hf3
  have hnat : 9 ^ n ≤ 169 * n * (Erdos185.f3 n) ^ 2 := calc
    9 ^ n ≤ 9 ^ (3 * m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 81 * 729 ^ m := by rw [pow_add, pow_mul]; norm_num; ring
    _ ≤ 81 * (6 * m * ((3 * m).choose m * 4 ^ m) ^ 2) := by gcongr; exact OMAMoser.growth m (by omega)
    _ ≤ 81 * (6 * m * (Erdos185.f3 n) ^ 2) := by gcongr
    _ = 162 * (3 * m) * (Erdos185.f3 n) ^ 2 := by ring
    _ ≤ 169 * n * (Erdos185.f3 n) ^ 2 := by gcongr <;> omega
  have hR : (9 : ℝ) ^ n ≤ 169 * n * (Erdos185.f3 n : ℝ) ^ 2 := by exact_mod_cast hnat
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), div_le_iff₀ (Real.sqrt_pos.2 hnpos)]
  have h9 : (9 : ℝ) ^ n = ((3 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  by_contra! hcon
  have := mul_self_lt_mul_self (by positivity) hcon
  nlinarith [Real.sq_sqrt hnpos.le]
