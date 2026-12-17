import FormalConjectures.ErdosProblems.«723»
import Mathlib.Algebra.Quaternion

open Configuration
open scoped Classical Quaternion

theorem OMA.solution : type_of% @Erdos723.erdos_723.variants.bruck_ryser := by
  intro P L _ _ _ n pp hpp h₄
  have hn : 0 < n := hpp ▸ (ProjectivePlane.one_lt_order P L).le
  have hd : 4 ∣ Fintype.card (Option P) := by
    rw [Fintype.card_option, ProjectivePlane.card_points P L, hpp]
    apply Nat.modEq_zero_iff_dvd.1
    rcases h₄ with h | h <;> exact ((((h.pow 2).add h).add_right 1).add_right 1).trans (by decide)
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
  let q : ℍ[ℚ] := ⟨a, b, c, d⟩
  have hq : Quaternion.normSq q = n := by rw [Quaternion.normSq_def']; dsimp [q]; exact_mod_cast habcd
  let u := Units.mk0 q (Quaternion.normSq_ne_zero.1 (hq ▸ by positivity))
  let T : ℍ[ℚ] ≃ₗ[ℚ] (Fin 4 → ℚ) := QuaternionAlgebra.linearEquivTuple (-1) 0 (-1)
  have hnorm (z : ℍ[ℚ]) : ∑ j, (T z j) ^ 2 = Quaternion.normSq z := by rw [Fin.sum_univ_four, Quaternion.normSq_def']; rfl
  obtain ⟨k, hk⟩ := hd
  let eqP : (Fin k × Fin 4) ≃ Option P := Fintype.equivOfCardEq (by simpa [mul_comm] using hk.symm)
  let B0 := (LinearEquiv.funCongrLeft ℚ ℚ eqP).trans (LinearEquiv.curry ℚ ℚ (Fin k) (Fin 4))
  let B := B0.trans ((LinearEquiv.piCongrRight fun _ : Fin k => T.symm.trans ((u.mulLeftLinearEquiv ℚ ℍ[ℚ]).trans T)).trans B0.symm)
  have hB (y : Option P → ℚ) : ∑ i, (B y i) ^ 2 = (n : ℚ) * ∑ i, (y i) ^ 2 := by
    have hb (z : Option P → ℚ) : ∑ i, ∑ j, (B0 z i j) ^ 2 = ∑ i, (z i) ^ 2 :=
      (Fintype.sum_prod_type' fun i j => (B0 z i j) ^ 2).symm.trans (eqP.sum_comp fun i => (z i) ^ 2)
    rw [← hb, ← hb y, Finset.mul_sum]
    simp only [B, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ∑ j, (T (q * T.symm (B0 y i)) j) ^ 2 = _
    rw [hnorm, map_mul, hq, ← hnorm, T.apply_symm_apply]
  let e : P ≃ L := Fintype.equivOfCardEq (ProjectivePlane.card_points_eq_card_lines P L)
  let Y : (Option P → ℚ) →ₗ[ℚ] (P → ℚ) :=
    ⟨⟨fun x p => ∑ q : P, if q ∈ e p then x (some q) else 0, fun _ _ => by ext; simp [ite_add_zero, Finset.sum_add_distrib]⟩,
      fun _ _ => by ext; simp [Finset.mul_sum, mul_ite]⟩
  have helim : ∀ (s : Finset P) (g : (Option P → ℚ) →ₗ[ℚ] (P → ℚ)),
      ∃ z, z none = 1 ∧ ∀ i ∈ s, (g z i) ^ 2 = (z (some i)) ^ 2 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => 1, rfl, by simp⟩
    | @insert i s hi ih =>
      intro g
      let v : Option P → ℚ := Pi.single (some i) 1
      let l : (Option P → ℚ) →ₗ[ℚ] ℚ := (LinearMap.proj i).comp g
      obtain ⟨ε, hε, hd'⟩ : ∃ ε : ℚ, ε ^ 2 = 1 ∧ ε - l v ≠ 0 :=
        if h : l v = 1 then ⟨-1, by norm_num, by rw [h]; norm_num⟩ else ⟨1, by norm_num, sub_ne_zero.2 (Ne.symm h)⟩
      let C := LinearMap.id (R := ℚ) (M := Option P → ℚ) + ((ε - l v)⁻¹ • (l - ε • LinearMap.proj (some i))).smulRight v
      have hfix (x) (j) (hj : j ≠ some i) : C x j = x j := by simp [C, v, Pi.single_eq_of_ne hj]
      obtain ⟨x, hx, hs⟩ := ih (g.comp C)
      refine ⟨C x, (hfix x none (by simp)).trans hx, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · have hpiv : l (C x) = ε * C x (some j) := by
          simp only [C, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply, map_add, map_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.proj_apply,
            show v (some j) = 1 from Pi.single_eq_same .., mul_one]
          field_simp; ring
        change (l (C x)) ^ 2 = _; rw [hpiv, mul_pow, hε, one_mul]
      · rw [hfix x _ (by simpa using ne_of_mem_of_not_mem hj hi)]; exact hs j hj
  obtain ⟨z, hz, he⟩ := helim Finset.univ (Y.comp B.symm.toLinearMap)
  let x := B.symm z
  have hnorm : 1 + ∑ p, (z (some p)) ^ 2 = (n : ℚ) * ((x none) ^ 2 + ∑ p, (x (some p)) ^ 2) := by
    have := hB x; rw [show B x = z from B.apply_symm_apply z, Fintype.sum_option, Fintype.sum_option, hz] at this
    simpa [mul_add] using this
  have hinc : ∑ l : L, (∑ p : P, if p ∈ l then x (some p) else 0) ^ 2 =
      (n : ℚ) * (∑ p, (x (some p)) ^ 2) + (∑ p, x (some p)) ^ 2 := by
    have hcnt (p q : P) : (∑ l : L, if p ∈ l ∧ q ∈ l then (1 : ℚ) else 0) = if p = q then (n : ℚ) + 1 else 1 := by
      by_cases hpq : p = q
      · subst q; simp only [and_self, ↓reduceIte, Finset.sum_boole]
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; change (lineCount L p : ℚ) = _
        rw [ProjectivePlane.lineCount_eq L p, hpp, Nat.cast_add, Nat.cast_one]
      · obtain ⟨l₀, hl₀, huniq⟩ := HasLines.existsUnique_line P L p q hpq
        simp [show ∀ l : L, (p ∈ l ∧ q ∈ l) ↔ l = l₀ from fun l => ⟨huniq l, fun h => h ▸ hl₀⟩, hpq]
    calc _ = ∑ p : P, ∑ q : P, (∑ l : L, if p ∈ l ∧ q ∈ l then (1 : ℚ) else 0) * (x (some p) * x (some q)) := by
          simp_rw [pow_two, Finset.sum_mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]; simp [ite_mul, mul_ite, ← ite_and, and_comm]
      _ = _ := by
          rw [pow_two (∑ p, x (some p)), Finset.sum_mul_sum]
          simp_rw [hcnt, show ∀ p q : P, (if p = q then (n : ℚ) + 1 else 1) * (x (some p) * x (some q)) =
            (if p = q then (n : ℚ) * (x (some p) * x (some q)) else 0) + x (some p) * x (some q) by intros; split_ifs <;> ring]
          simp [Finset.sum_add_distrib, Finset.mul_sum, pow_two]
  rw [← e.sum_comp] at hinc
  change ∑ p, (Y x p) ^ 2 = _ at hinc
  simp only [show ∀ p, (Y x p) ^ 2 = (z (some p)) ^ 2 from fun p => he p (Finset.mem_univ p)] at hinc
  set s := ∑ p, x (some p); set t := x none
  have hst : 1 + s ^ 2 = (n : ℚ) * t ^ 2 := by linear_combination hnorm - hinc
  have ht : t ≠ 0 := fun h => by rw [h] at hst; nlinarith [sq_nonneg s]
  have hw : t.num.natAbs * s.den ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 ht)) s.den_ne_zero
  have hnat : n * (t.num.natAbs * s.den) ^ 2 = (s.den * t.den) ^ 2 + (s.num.natAbs * t.den) ^ 2 := by
    rw [← s.num_div_den, ← t.num_div_den] at hst; field_simp at hst; zify; simp only [mul_pow, sq_abs]; qify; linear_combination -hst
  refine Nat.eq_sq_add_sq_iff.2 fun p hp h₄' => ?_
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hv := Nat.eq_sq_add_sq_iff.1 ⟨_, _, hnat⟩ p (Nat.primeFactors_mono (dvd_mul_right n _) (mul_ne_zero hn.ne' (pow_ne_zero 2 hw)) hp) h₄'
  rw [padicValNat.mul hn.ne' (pow_ne_zero 2 hw), padicValNat.pow] at hv
  exact (Nat.even_add.1 hv).2 (even_two_mul _)
