import FormalConjectures.ErdosProblems.«388»
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Divisors

namespace OMA

def decode4 (d : ℕ) : Option ℕ :=
  let s := Nat.sqrt (d + 1)
  let z := Nat.sqrt (4 * s + 5)
  let m := (z - 5) / 2
  if s * s = d + 1 ∧ z * z = 4 * s + 5 ∧ z = 2 * m + 5 then some m else none

def grow (a q : ℕ) : ℕ → Option ℕ
  | 0 => if q = 1 then some 0 else none
  | f + 1 => if q = 1 then some 0 else
      if a ∣ q then (grow (a + 1) (q / a) f).map Nat.succ else none

def candidate (n k : ℕ) (dq : ℕ × ℕ) : Option (ℕ × ℕ × ℕ × ℕ) := do
  let m ← decode4 dq.1
  if n ≤ m then
    let t ← grow (m + 5) dq.2 (k - 5)
    some (n - k, k, m, 4 + t)
  else none

end OMA

def OMA.answer : Set (ℕ × ℕ × ℕ × ℕ) :=
  {x | ∃ n, ∃ k ∈ Finset.Icc 5 n, ∃ dq ∈ (n.descFactorial k).divisorsAntidiagonal,
    OMA.candidate n k dq = some x}

namespace OMA

lemma prod_asc (m k : ℕ) : (∏ i ∈ Finset.Icc 1 k, (m + i)) = (m + 1).ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by ext; simp; omega,
      Finset.prod_insert (by simp), ih, Nat.ascFactorial_succ]; ring

lemma split_first (a t : ℕ) : a * (a + 1).ascFactorial t = a.ascFactorial (t + 1) := by
  simpa [Nat.ascFactorial_succ, Nat.add_comm 1 t] using Nat.ascFactorial_mul_ascFactorial a 1 t

lemma four_square (m : ℕ) : (m + 1).ascFactorial 4 + 1 =
    (m * m + 5 * m + 5) * (m * m + 5 * m + 5) := by
  norm_num [Nat.ascFactorial_succ]; ring

lemma decode4_spec (d m : ℕ) : decode4 d = some m ↔ d = (m + 1).ascFactorial 4 := by
  constructor
  · intro h; simp only [decode4] at h; split_ifs at h with hh
    obtain ⟨hs, hz, hb⟩ := hh; have hm := Option.some.inj h; rw [hm] at hb
    have : Nat.sqrt (d + 1) = m * m + 5 * m + 5 := by rw [hb] at hz; nlinarith
    rw [this] at hs; linarith [four_square m]
  · rintro rfl
    have h : 4 * (m * m + 5 * m + 5) + 5 = (2 * m + 5) * (2 * m + 5) := by ring
    simp [decode4, four_square, Nat.sqrt_eq, h]

lemma shorter {m k u l : ℕ} (hk : 0 < k) (hd : m + k ≤ u)
    (he : (m + 1).ascFactorial k = (u + 1).ascFactorial l) : l < k := by
  by_contra! h
  have := Nat.ascFactorial_le_pow_add m k
  have := pow_lt_pow_left₀ (show m + k < u + 1 by omega) (by omega) hk.ne'
  have := pow_le_pow_right₀ (show 1 ≤ u + 1 by omega) h
  have := Nat.pow_succ_le_ascFactorial (u + 1) l
  omega

lemma grow_spec {a q f t : ℕ} (ha : 2 ≤ a) :
    grow a q f = some t ↔ t ≤ f ∧ q = a.ascFactorial t := by
  induction f generalizing a q t with
  | zero => cases t <;> by_cases hq : q = 1 <;> simp [grow, hq]
  | succ f ih =>
    unfold grow; split_ifs with hq hd
    · cases t with
      | zero => simp [hq]
      | succ t =>
        have : 1 < a.ascFactorial (t + 1) := by rw [← split_first]; nlinarith [Nat.ascFactorial_pos a t]
        simp [hq]; omega
    · cases t with
      | zero => simp [Option.map_eq_some_iff, hq]
      | succ t =>
        simp only [Option.map_eq_some_iff, Nat.succ.injEq, exists_eq_right]
        rw [ih (by omega), ← split_first]
        exact ⟨fun ⟨ht, h⟩ => ⟨by omega, by rw [← h, Nat.mul_div_cancel' hd]⟩,
          fun ⟨ht, h⟩ => ⟨by omega, by rw [h, Nat.mul_div_cancel_left _ (by omega)]⟩⟩
    · cases t with
      | zero => simp [hq]
      | succ t => exact ⟨by simp, fun ⟨_, h⟩ => (hd ⟨_, h.trans (split_first a t).symm⟩).elim⟩

lemma candidate_spec (n k : ℕ) (dq : ℕ × ℕ) (x : ℕ × ℕ × ℕ × ℕ) :
    candidate n k dq = some x ↔ ∃ m t, decode4 dq.1 = some m ∧ n ≤ m ∧
      grow (m + 5) dq.2 (k - 5) = some t ∧ x = (n - k, k, m, 4 + t) := by
  cases hd : decode4 dq.1 with
  | none => simp [candidate, hd]
  | some m =>
    by_cases hm : n ≤ m
    · cases hg : grow (m + 5) dq.2 (k - 5) <;> simp [candidate, hd, hm, hg, eq_comm]
    · simp [candidate, hd, hm]

end OMA

open OMA in
theorem OMA.solution : Erdos388.erdos_388.variants.classification.answer = OMA.answer → type_of% @Erdos388.erdos_388.variants.classification := by
  rintro h; rw [h]; ext ⟨a, k, b, l⟩
  change (3 < k ∧ 3 < l ∧ a + k ≤ b ∧
    (∏ i ∈ Finset.Icc 1 k, (a + i)) = (∏ j ∈ Finset.Icc 1 l, (b + j))) ↔ _
  simp only [OMA.answer, Set.mem_setOf_eq, prod_asc, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal,
    candidate_spec, Prod.exists]
  constructor
  · rintro ⟨hk, hl, hab, he⟩
    have hlt := shorter (by omega) hab he
    refine ⟨a + k, k, ⟨by omega, by omega⟩, (b + 1).ascFactorial 4, (b + 5).ascFactorial (l - 4),
      ⟨?_, by rw [Nat.add_descFactorial_eq_ascFactorial]; exact (Nat.ascFactorial_pos a k).ne'⟩,
      b, l - 4, (decode4_spec _ _).2 rfl, hab,
      (grow_spec (by omega)).2 ⟨by omega, rfl⟩, by simp; omega⟩
    rw [Nat.ascFactorial_mul_ascFactorial, show 4 + (l - 4) = l by omega, ← he,
      Nat.add_descFactorial_eq_ascFactorial]
  · rintro ⟨n, j, ⟨hj₁, hj₂⟩, d, q, ⟨hmul, _⟩, m, t, hm, hnm, hg, he⟩
    rw [(decode4_spec _ _).1 hm, ((grow_spec (by omega)).1 hg).2,
      Nat.ascFactorial_mul_ascFactorial, ← Nat.sub_add_cancel hj₂,
      Nat.add_descFactorial_eq_ascFactorial] at hmul
    cases he; exact ⟨by omega, by omega, by omega, hmul.symm⟩
