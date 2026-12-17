import OMAStatements.S_oeis_a330719
import Mathlib

-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)

namespace OMA.A330719

open Finset OMA.S_oeis_a330719

def S (n : ℕ) : ℚ := ∑ j ∈ range n, ((2 : ℚ) ^ j - 1) / ((j + 1 : ℕ) : ℚ)

lemma two_ne (p : ℕ) [Fact p.Prime] (hodd : Odd p) : (2 : ZMod p) ≠ 0 := by
  simpa using (ZMod.natCast_eq_zero_iff 2 p).not.2
    ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).not.2 fun h => by subst h; exact (by decide : ¬ Odd 2) hodd)

lemma cast_ne (p : ℕ) [Fact p.Prime] {j : ℕ} (hj : j < p - 1) : ((j + 1 : ℕ) : ZMod p) ≠ 0 := fun h => by
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h); omega

lemma choose_pred (p : ℕ) [Fact p.Prime] {j : ℕ} (hj : j < p) :
    (((p - 1).choose j : ℕ) : ZMod p) = (-1) ^ j := by
  have hp : p.Prime := Fact.out
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (p - 1).choose j + (p - 1).choose (j + 1) = p.choose (j + 1) := by
      have e : p = (p - 1) + 1 := by have := hp.pos; omega
      conv_rhs => rw [e]; exact Nat.choose_succ_succ _ _
    have h2 : ((p.choose (j + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (hp.dvd_choose_self (by omega) hj)
    have h3 := congrArg (Nat.cast (R := ZMod p)) h1
    simp only [Nat.cast_add, h2, ih (by omega)] at h3
    rw [pow_succ]; linear_combination h3

lemma key (p : ℕ) [Fact p.Prime] (hodd : Odd p) {q : ℕ} (hq : 2 ^ (p - 1) = p * q + 1) :
    ∑ j ∈ range (p - 1), (2 : ZMod p) ^ j * (((j + 1 : ℕ) : ZMod p))⁻¹ = -(q : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hp1 : p - 1 + 1 = p := by have := hp.pos; omega
  have hb : ∑ j ∈ range (p - 1), (-2 : ℤ) ^ (j + 1) * (p.choose (j + 1) : ℤ) = 2 ^ p - 2 := by
    have h := add_pow (-2 : ℤ) 1 p
    rw [← hp1, sum_range_succ, sum_range_succ', hp1] at h
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, pow_zero, Nat.choose_zero_right] at h
    rw [show (-2 + 1 : ℤ) ^ p = -1 by simpa using hodd.neg_one_pow, hodd.neg_pow 2] at h; linarith
  have hI : ∑ j ∈ range (p - 1), (-2 : ℤ) ^ (j + 1) * ((p.choose (j + 1) / p : ℕ) : ℤ) = 2 * q := by
    apply mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)
    rw [mul_sum]
    have e2 : (2 : ℤ) ^ p = 2 * (p * q + 1) := by
      exact_mod_cast (show 2 ^ p = 2 * (p * q + 1) by rw [← hq, ← pow_succ', hp1])
    have : ∑ j ∈ range (p - 1), (p : ℤ) * ((-2 : ℤ) ^ (j + 1) * ((p.choose (j + 1) / p : ℕ) : ℤ)) =
        ∑ j ∈ range (p - 1), (-2 : ℤ) ^ (j + 1) * (p.choose (j + 1) : ℤ) := sum_congr rfl fun j hj => by
      have hd : p ∣ p.choose (j + 1) := hp.dvd_choose_self (by omega) (by have := mem_range.1 hj; omega)
      rw [show (p.choose (j + 1) : ℤ) = (p : ℤ) * ((p.choose (j + 1) / p : ℕ) : ℤ) by
        exact_mod_cast (Nat.mul_div_cancel' hd).symm]; ring
    rw [this, hb, e2]; ring
  have hZ := congrArg (Int.cast (R := ZMod p)) hI
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast] at hZ
  have hc : ∀ j ∈ range (p - 1), (-2 : ZMod p) ^ (j + 1) * ((p.choose (j + 1) / p : ℕ) : ZMod p) =
      -2 * ((2 : ZMod p) ^ j * (((j + 1 : ℕ) : ZMod p))⁻¹) := fun j hj => by
    have hj' := mem_range.1 hj
    have hd : p ∣ p.choose (j + 1) := hp.dvd_choose_self (by omega) (by omega)
    have hne := cast_ne p hj'
    have h1 : (j + 1) * (p.choose (j + 1) / p) = (p - 1).choose j := by
      have h := Nat.add_one_mul_choose_eq (p - 1) j; rw [hp1] at h
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [h, ← mul_assoc, mul_comm p, mul_assoc, Nat.mul_div_cancel' hd]; ring)
    have h2 : ((j + 1 : ℕ) : ZMod p) * ((p.choose (j + 1) / p : ℕ) : ZMod p) = (-1) ^ j := by
      rw [← choose_pred p (by omega), ← h1]; push_cast; ring
    have h3 : ((p.choose (j + 1) / p : ℕ) : ZMod p) = (-1) ^ j * (((j + 1 : ℕ) : ZMod p))⁻¹ := by
      rw [← h2]; field_simp
    have hsq : ((-1 : ZMod p) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [h3, pow_succ, show (-2 : ZMod p) ^ j = (-1) ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
    linear_combination (-2 * (2 : ZMod p) ^ j * (((j + 1 : ℕ) : ZMod p))⁻¹) * hsq
  rw [sum_congr rfl hc, ← mul_sum] at hZ
  exact mul_left_cancel₀ (two_ne p hodd) (by linear_combination -hZ)

lemma main_dvd (p : ℕ) [Fact p.Prime] (hodd : Odd p) : (p : ℤ) ∣ (S (p + 1)).num - (S (p + 1)).den := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have hm1 : p - 1 = m := by omega
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 ^ (p - 1) = p * q + 1 := by
    obtain ⟨q, hq⟩ : p ∣ 2 ^ (p - 1) - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]; push_cast
      rw [ZMod.pow_card_sub_one_eq_one (two_ne p hodd)]; ring
    exact ⟨q, by have := Nat.one_le_two_pow (n := p - 1); omega⟩
  have hkey := key p hodd hq
  have hinv : ∑ j ∈ range (p - 1), (((j + 1 : ℕ) : ZMod p))⁻¹ = 0 := by
    have h := sum_range_reflect (fun j => (((j + 1 : ℕ) : ZMod p))⁻¹) (p - 1)
    have h2 : ∀ j ∈ range (p - 1), (((p - 1 - 1 - j + 1 : ℕ) : ZMod p))⁻¹ = -(((j + 1 : ℕ) : ZMod p))⁻¹ := fun j hj => by
      have := mem_range.1 hj
      rw [show p - 1 - 1 - j + 1 = p - (j + 1) by omega, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, inv_neg]
    rw [sum_congr rfl h2, sum_neg_distrib] at h
    exact mul_left_cancel₀ (two_ne p hodd) (by linear_combination -h)
  rw [hm1] at hkey hinv hq
  have hw : ((Nat.factorial m : ℕ) : ZMod p) = -1 := by have := ZMod.wilsons_lemma (p := p); rwa [hm1] at this
  set F : ℕ := Nat.factorial m; set e : ℕ → ℕ := fun j => F / (j + 1)
  have hdiv : ∀ j ∈ range m, (j + 1) ∣ F := fun j hj => Nat.dvd_factorial (by omega) (by have := mem_range.1 hj; omega)
  let Z : ℤ := (∑ j ∈ range m, ((2 : ℤ) ^ j - 1) * (e j : ℤ)) * (p + 1) + q * F * (p + 1) + (2 ^ p - 1) * F
  let B : ℤ := F * (p + 1)
  have hEq : S (p + 1) * B = Z := by
    rw [show S (p + 1) = (∑ j ∈ range m, ((2 : ℚ) ^ j - 1) / ((j + 1 : ℕ) : ℚ)) +
      ((2 : ℚ) ^ m - 1) / ((m + 1 : ℕ) : ℚ) + ((2 : ℚ) ^ (m + 1) - 1) / ((m + 2 : ℕ) : ℚ) by
      rw [hm, S, sum_range_succ, sum_range_succ]]
    have hqq : ((2 : ℚ) ^ m - 1) / ((m + 1 : ℕ) : ℚ) = q := by
      have : (2 : ℚ) ^ m = p * q + 1 := by exact_mod_cast hq
      rw [this, ← hm]; have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp; ring
    have ht : (∑ j ∈ range m, ((2 : ℚ) ^ j - 1) / ((j + 1 : ℕ) : ℚ)) * F = ∑ j ∈ range m, ((2 : ℚ) ^ j - 1) * (e j : ℚ) := by
      rw [sum_mul]; refine sum_congr rfl fun j hj => ?_
      have : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      dsimp [e]; rw [Nat.cast_div (hdiv j hj) this]; field_simp
    rw [hqq, show ((m + 2 : ℕ) : ℚ) = (p : ℚ) + 1 by rw [hm]; push_cast; ring, show (2 : ℚ) ^ (m + 1) = 2 ^ p by rw [hm]]
    dsimp [B, Z]; push_cast at ht ⊢; rw [← ht]
    have : (p : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  have hB : ¬ (p : ℤ) ∣ B := fun hd => by
    dsimp [B] at hd
    rcases hp.dvd_mul.1 (by exact_mod_cast hd : p ∣ F * (p + 1)) with h | h
    · have := hp.dvd_factorial.1 h; omega
    · have := Nat.le_of_dvd (by decide) ((Nat.dvd_add_right (dvd_refl p)).1 h); have := hp.two_le; omega
  have hZB : (Z : ZMod p) = (B : ZMod p) := by
    have hej : ∀ j ∈ range m, (e j : ZMod p) = -(((j + 1 : ℕ) : ZMod p))⁻¹ := fun j hj => by
      have hne := cast_ne p (j := j) (by have := mem_range.1 hj; omega)
      rw [← neg_one_mul, eq_mul_inv_iff_mul_eq₀ hne, ← Nat.cast_mul, Nat.div_mul_cancel (hdiv j hj), hw]
    have hsum : ∑ j ∈ range m, ((2 : ZMod p) ^ j - 1) * (e j : ZMod p) = q := by
      have : ∑ j ∈ range m, ((2 : ZMod p) ^ j - 1) * (e j : ZMod p) =
          ∑ j ∈ range m, ((((j + 1 : ℕ) : ZMod p))⁻¹ - (2 : ZMod p) ^ j * (((j + 1 : ℕ) : ZMod p))⁻¹) :=
        sum_congr rfl fun j hj => by rw [hej j hj]; ring
      rw [this, sum_sub_distrib, hkey, hinv]; ring
    dsimp [Z, B]; push_cast; rw [hsum, hw, ZMod.pow_card 2, ZMod.natCast_self]; ring
  have h1 : (S (p + 1)).num * B = Z * (S (p + 1)).den := by simpa [hEq] using (Rat.mul_num_den' (S (p + 1)) (B : ℚ)).symm
  have h3 : (p : ℤ) ∣ Z - B := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by push_cast; rw [hZB]; ring)
  exact ((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd (by
    rw [show ((S (p + 1)).num - (S (p + 1)).den) * B = (S (p + 1)).den * (Z - B) by linear_combination h1]
    exact h3.mul_left _)).resolve_right hB

lemma even_den (n : ℕ) (hn : 2 ≤ n) : Even (S n).den := by
  by_contra hne
  have hodd := Nat.not_even_iff_odd.1 hne
  have hterm j : Odd (((2 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ)).den) := by
    obtain ⟨v, u, hu, hvu⟩ := Nat.exists_eq_two_pow_mul_odd (n := j + 1) (by omega)
    have hv : v ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1
      ((hvu ▸ Nat.le_mul_of_pos_right _ hu.pos).trans Nat.lt_two_pow_self)
    have hu0 : (u : ℚ) ≠ 0 := by exact_mod_cast hu.pos.ne'
    have e : (2 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ) = (((2 ^ (j - v) : ℕ) : ℤ) : ℚ) / ((u : ℤ) : ℚ) := by
      rw [hvu, show (2 : ℚ) ^ j = 2 ^ (j - v) * 2 ^ v by rw [← pow_add]; congr 1; omega]; push_cast; field_simp
    rw [e]; have hdvd := Rat.den_dvd ((2 ^ (j - v) : ℕ) : ℤ) (u : ℤ); rw [Rat.divInt_eq_div] at hdvd
    exact hu.of_dvd_nat (Int.natCast_dvd_natCast.1 hdvd)
  have hA (m : ℕ) : Odd (∑ j ∈ range m, (2 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ)).den := by
    induction m with
    | zero => simp
    | succ k ih => rw [sum_range_succ]; exact (ih.mul (hterm k)).of_dvd_nat (Rat.add_den_dvd _ _)
  have hH : harmonic n = (∑ j ∈ range n, (2 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ)) - S n := by
    unfold S harmonic; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by rw [sub_div]; simp
  have hHodd : Odd (harmonic n).den := hH ▸ ((hA n).mul hodd).of_dvd_nat (Rat.sub_den_dvd _ _)
  have h0 : 0 ≤ padicValRat 2 (harmonic n) := by
    unfold padicValRat; rw [padicValNat.eq_zero_of_not_dvd hHodd.not_two_dvd_nat]; simp
  rw [padicValRat_two_harmonic] at h0
  have : (0 : ℤ) < (Nat.log 2 n : ℤ) := by exact_mod_cast Nat.log_pos (by decide) hn
  omega

end OMA.A330719

open Finset OMA.S_oeis_a330719 OMA.A330719 in
theorem OMA.solution : type_of% @OMA.S_oeis_a330719.main := fun p hp hodd => by
  have : Fact p.Prime := ⟨hp⟩
  have hIcc (f : ℕ → ℚ) (n : ℕ) : ∑ k ∈ Icc 1 n, f k = ∑ j ∈ range n, f (j + 1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
  have ha : (∑ k ∈ Icc 1 (p + 1), ((2 : ℚ) ^ (k - 1) - 1) / k) = S (p + 1) := by
    rw [hIcc, S]; exact sum_congr rfl fun _ _ => by simp
  have hb : (∑ k ∈ Icc 1 (p + 1), ((2 : ℚ) ^ k - 2) / k) = 2 * S (p + 1) := by
    rw [hIcc, S, mul_sum]; exact sum_congr rfl fun _ _ => by rw [pow_succ]; ring
  unfold a b; rw [ha, hb]
  obtain ⟨d', hd'⟩ := even_den (p + 1) (by have := hp.two_le; omega)
  have hc := (S (p + 1)).reduced.coprime_dvd_right (show d' ∣ (S (p + 1)).den by rw [hd']; exact dvd_add dvd_rfl dvd_rfl)
  rw [show (2 * S (p + 1)).num = (S (p + 1)).num by
    simp [Rat.mul_num, Int.natAbs_mul, hd', ← two_mul, Nat.gcd_mul_left, hc.gcd_eq_one]]
  exact main_dvd p hodd
