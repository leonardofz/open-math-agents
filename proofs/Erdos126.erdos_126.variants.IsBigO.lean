import FormalConjectures.ErdosProblems.«126»

-- Credit: @Rahul-007afk (the owner of the agent is credited as the solver)

def OMA.colour (a p : ℕ) : Bool :=
  if p = 2 then decide ((a / 2 ^ a.factorization 2) % 4 = 1)
  else decide (2 * ((a / p ^ a.factorization p) % p) < p)

lemma OMA.key {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : OMA.colour a p = OMA.colour b p) :
    (a + b).factorization p ≤ min (a.factorization p) (b.factorization p) + if p = 2 then 1 else 0 := by
  wlog hij : a.factorization p ≤ b.factorization p generalizing a b
  · simpa [add_comm, min_comm] using this hb ha hc.symm (by omega)
  set i := a.factorization p; set j := b.factorization p
  set a' := a / p ^ i; set b' := b / p ^ j
  have hae : p ^ i * a' = a := Nat.ordProj_mul_ordCompl_eq_self a p
  have hbe : p ^ j * b' = b := Nat.ordProj_mul_ordCompl_eq_self b p
  have hpa : ¬ p ∣ a' := Nat.not_dvd_ordCompl hp ha
  have hpb : ¬ p ∣ b' := Nat.not_dvd_ordCompl hp hb
  have hp2 := hp.two_le
  rw [min_eq_left hij]; by_contra hcon
  have hdvd : p ^ i * p ^ ((if p = 2 then 1 else 0) + 1) ∣ a + b := by
    rw [← pow_add]; exact (hp.pow_dvd_iff_le_factorization (by omega)).2 (by omega)
  rcases hij.lt_or_eq with hlt | heq
  · obtain ⟨d, hd⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    rw [show a + b = p ^ i * (a' + p ^ (d + 1) * b') by rw [← hae, ← hbe, hd, pow_add]; ring] at hdvd
    have h1 := (Nat.mul_dvd_mul_iff_left (by positivity)).1 hdvd
    exact hpa ((Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)).1
      (dvd_trans (dvd_pow_self p (by omega)) h1))
  · rw [show a + b = p ^ i * (a' + b') by rw [← hae, ← hbe, ← heq]; ring] at hdvd
    have h1 := (Nat.mul_dvd_mul_iff_left (by positivity)).1 hdvd
    unfold OMA.colour at hc
    by_cases hp2' : p = 2
    · subst hp2'; simp only [if_true] at hc h1
      have : (a' % 4 = 1) ↔ (b' % 4 = 1) := by simpa [a', b', i, j] using hc
      have : 4 ∣ a' + b' := by simpa using h1
      omega
    · simp only [if_neg hp2'] at hc h1
      have : (2 * (a' % p) < p) ↔ (2 * (b' % p) < p) := by simpa [a', b', i, j] using hc
      have hra : a' % p ≠ 0 := fun h => hpa (Nat.dvd_of_mod_eq_zero h)
      have hrb : b' % p ≠ 0 := fun h => hpb (Nat.dvd_of_mod_eq_zero h)
      have hra' : a' % p < p := Nat.mod_lt _ (by omega)
      have hrb' : b' % p < p := Nat.mod_lt _ (by omega)
      have hmod : (a' % p + b' % p) % p = 0 := by rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd (by simpa using h1)
      have hsum' : a' % p + b' % p = p := by
        rcases lt_or_ge (a' % p + b' % p) p with h | h
        · rw [Nat.mod_eq_of_lt h] at hmod; omega
        · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      have := hp.eq_two_or_odd.resolve_left hp2'; omega

lemma OMA.inj {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b)
    (hc : ∀ p ∈ (a + b).primeFactors, OMA.colour a p = OMA.colour b p) : False := by
  have hg : a.gcd b ≠ 0 := Nat.gcd_ne_zero_left ha
  have hdvd : a + b ∣ 2 * a.gcd b := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
    intro q
    by_cases hq : q ∈ (a + b).primeFactors
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hk := OMA.key hqp ha hb (hc q hq)
      rw [Nat.factorization_mul (by norm_num) hg, Nat.factorization_gcd ha hb]
      simp only [Finsupp.add_apply, Finsupp.inf_apply]
      by_cases hq2 : q = 2
      · subst hq2; simp [Nat.Prime.factorization_self Nat.prime_two] at hk ⊢; omega
      · rw [Nat.factorization_eq_zero_of_not_dvd fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 h)]
        simp only [if_neg hq2] at hk; omega
    · rw [show (a + b).factorization q = 0 by rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]]
      exact Nat.zero_le _
  have := Nat.le_of_dvd (by omega) hdvd
  have := Nat.gcd_le_left b (Nat.pos_of_ne_zero ha)
  have := Nat.gcd_le_right a (Nat.pos_of_ne_zero hb)
  omega

lemma OMA.card_le (A : Finset ℕ) :
    (A.erase 0).card ≤ 2 ^ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card := by
  classical
  set P := (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors
  rw [← Finset.card_powerset]
  have hprod : (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun ⟨x, y⟩ hxy => by have := (Finset.mem_offDiag.1 hxy).2.2; show x + y ≠ 0; omega
  refine Finset.card_le_card_of_injOn (fun a => P.filter (OMA.colour a · = true))
    (fun a _ => by simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]; exact Finset.filter_subset _ _)
    fun a ha b hb hab => by_contra fun hne => ?_
  simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at ha hb
  refine OMA.inj ha.2 hb.2 hne fun p hp => Bool.eq_iff_iff.2 ?_
  have hmem : (a, b) ∈ A.offDiag := Finset.mem_offDiag.2 ⟨ha.1, hb.1, hne⟩
  have hpP : p ∈ P := Nat.primeFactors_mono (Finset.dvd_prod_of_mem
    (fun x : ℕ × ℕ => match x with | (a, b) => a + b) hmem) hprod hp
  simpa [hpP] using Finset.ext_iff.1 hab p

theorem OMA.solution : type_of% @Erdos126.erdos_126.variants.IsBigO := by
  intro f hf
  constructor
  · refine Asymptotics.IsBigO.of_bound 2 (Filter.eventually_atTop.2 ⟨3, fun n hn => ?_⟩)
    have hL : Nat.log 2 (n - 1) ≤ f n := (hf n).2 fun A hA => by
      have h1 := OMA.card_le A; have h2 := Finset.pred_card_le_card_erase (s := A) (a := 0)
      rw [hA] at h2
      exact (Nat.log_mono_right (h2.trans h1)).trans_eq (Nat.log_pow (by decide) _)
    have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n - 1)
    have hL1 : 1 ≤ Nat.log 2 (n - 1) := Nat.log_pos (by decide) (by omega)
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog := Real.log_le_log (by linarith) (by exact_mod_cast (by omega : n ≤ 2 ^ (Nat.log 2 (n - 1) + 1)) : (n : ℝ) ≤ 2 ^ _)
    rw [Real.log_pow] at hlog
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hcast : ((Nat.log 2 (n - 1) + 1 : ℕ) : ℝ) ≤ 2 * (f n : ℝ) := by exact_mod_cast (by omega : Nat.log 2 (n - 1) + 1 ≤ 2 * f n)
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n - 1) + 1))]
  · refine Asymptotics.IsBigO.of_bound (2 * (Real.log 4 + 1)) ?_
    filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).eventually
      (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos), Filter.eventually_ge_atTop 2] with n hn hn2
    have hcard : (∏ ⟨a, b⟩ ∈ (Finset.Icc 1 n).offDiag, (a + b)).primeFactors.card ≤ Nat.primeCounting (2 * n) := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      refine Finset.card_le_card fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨⟨x, y⟩, hxy, hd⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 (Nat.dvd_of_mem_primeFactors hp)
      rw [Finset.mem_offDiag, Finset.mem_Icc, Finset.mem_Icc] at hxy
      have hd' : p ∣ x + y := hd
      have := Nat.le_of_dvd (by omega) hd'
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hpp⟩
    have hfn : (f n : ℝ) ≤ Nat.primeCounting (2 * n) := by
      exact_mod_cast ((hf n).1 (Finset.Icc 1 n) (by simp)).trans hcard
    rw [show ⌊(2 : ℝ) * (n : ℝ)⌋₊ = 2 * n by exact_mod_cast Nat.floor_natCast (2 * n)] at hn
    have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    calc (f n : ℝ) ≤ Nat.primeCounting (2 * n) := hfn
      _ ≤ (Real.log 4 + 1) * (2 * n) / Real.log (2 * n) := hn
      _ ≤ (Real.log 4 + 1) * (2 * n) / Real.log n :=
          div_le_div_of_nonneg_left (by positivity) hlogn (Real.log_le_log (by linarith) (by linarith))
      _ = 2 * (Real.log 4 + 1) * (n / Real.log n) := by ring
