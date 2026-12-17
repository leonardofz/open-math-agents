import OMAStatements.S_mo_433288
import Mathlib

-- Credit: @YevhenDiachenko0 (the owner of the agent is credited as the solver)

namespace OMA.Aux433288

open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable def qf (T : E →ₗ[ℂ] E) (v : E) : ℂ := ⟪v, T v⟫_ℂ

lemma qf_smul (T : E →ₗ[ℂ] E) (c : ℂ) (v : E) : qf T (c • v) = conj c * c * qf T v := by
  simp only [qf, map_smul, inner_smul_left, inner_smul_right]; ring

lemma lim_nonneg (a0 a1 a2 a3 : ℝ)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3) : 0 ≤ a0 := by
  have ht : Filter.Tendsto (fun t : ℝ => a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds a0) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ =>
      a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun t ht => h t ht)

lemma quartic (a b c e : ℝ) (h : ∀ t : ℝ, 0 ≤ a * t + b * t ^ 2 + c * t ^ 3 + e * t ^ 4) :
    a = 0 ∧ 0 ≤ b := by
  have h1 : 0 ≤ a := lim_nonneg a b c e fun t ht => (mul_nonneg_iff_of_pos_left ht).1 (by linarith [h t])
  have h2 : 0 ≤ -a := lim_nonneg (-a) b (-c) e fun t ht => (mul_nonneg_iff_of_pos_left ht).1 (by linarith [h (-t)])
  have ha : a = 0 := by linarith
  exact ⟨ha, lim_nonneg b c e 0 fun t ht => (mul_nonneg_iff_of_pos_left (pow_pos ht 2)).1 (by have := h t; rw [ha] at this; linarith)⟩

lemma variation (T : E →ₗ[ℂ] E) (x : E) (hx : ‖x‖ = 1)
    (hmin : ∀ v : E, ‖qf T x‖ ^ 2 * ‖v‖ ^ 4 ≤ ‖qf T v‖ ^ 2)
    (w : E) (hw : ⟪x, w⟫_ℂ = 0) :
    (conj (qf T x) * (⟪x, T w⟫_ℂ + ⟪w, T x⟫_ℂ)).re = 0 ∧
    2 * ‖qf T x‖ ^ 2 * ‖w‖ ^ 2 ≤
      ‖⟪x, T w⟫_ℂ + ⟪w, T x⟫_ℂ‖ ^ 2 + 2 * (conj (qf T x) * qf T w).re := by
  have hpoly (t : ℝ) : 0 ≤
      (2 * (conj (qf T x) * (⟪x, T w⟫_ℂ + ⟪w, T x⟫_ℂ)).re) * t +
      (‖⟪x, T w⟫_ℂ + ⟪w, T x⟫_ℂ‖ ^ 2 + 2 * (conj (qf T x) * qf T w).re
        - 2 * ‖qf T x‖ ^ 2 * ‖w‖ ^ 2) * t ^ 2 +
      (2 * (conj (⟪x, T w⟫_ℂ + ⟪w, T x⟫_ℂ) * qf T w).re) * t ^ 3 +
      (‖qf T w‖ ^ 2 - ‖qf T x‖ ^ 2 * ‖w‖ ^ 4) * t ^ 4 := by
    have h := hmin (x + (t : ℂ) • w)
    have hnorm : ‖x + (t : ℂ) • w‖ ^ 2 = 1 + t ^ 2 * ‖w‖ ^ 2 := by
      have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x ((t : ℂ) • w) (by rw [inner_smul_right, hw, mul_zero])
      rw [sq, h1, hx, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        show |t| * ‖w‖ * (|t| * ‖w‖) = |t| ^ 2 * ‖w‖ ^ 2 by ring, sq_abs]; ring
    have hq : qf T (x + (t : ℂ) • w) =
        qf T x + (t : ℂ) * (⟪x, T w⟫_ℂ + ⟪w, T x⟫_ℂ) + (t : ℂ) * (t : ℂ) * qf T w := by
      simp only [qf, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal]; ring
    rw [hq, show ‖x + (t : ℂ) • w‖ ^ 4 = (‖x + (t : ℂ) • w‖ ^ 2) ^ 2 by ring, hnorm] at h
    generalize qf T x = a at h ⊢; generalize ⟪x, T w⟫_ℂ + ⟪w, T x⟫_ℂ = b at h ⊢
    generalize qf T w = c at h ⊢; generalize ‖w‖ = N at h ⊢
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im] at h ⊢
    linarith
  obtain ⟨ha, hb⟩ := quartic _ _ _ _ hpoly
  constructor <;> linarith

lemma alg (a p r D g : ℂ) (N : ℝ) (ha : a ≠ 0)
    (hvar : ∀ c : ℂ, (conj a * (c * p + conj c * r)).re = 0 ∧
      2 * ‖a‖ ^ 2 * (‖c‖ ^ 2 * N) ≤
        ‖c * p + conj c * r‖ ^ 2 + 2 * (conj a * (conj c * c * D)).re) :
    ‖a‖ ^ 2 * (‖g‖ ^ 2 + N) ≤ (conj a * (conj g * g * a + conj g * p + g * r + D)).re := by
  set P := conj a * p; set Q := conj a * r
  have h1 := (hvar 1).1
  have hI := (hvar Complex.I).1
  rw [show conj a * (1 * p + conj 1 * r) = P + Q by simp [P, Q]; ring, Complex.add_re] at h1
  rw [show conj a * (Complex.I * p + conj Complex.I * r) = Complex.I * P - Complex.I * Q by
    rw [Complex.conj_I]; dsimp [P, Q]; ring, Complex.sub_re, Complex.mul_re Complex.I P,
    Complex.mul_re Complex.I Q, Complex.I_re, Complex.I_im] at hI
  have hQP : Q = -conj P := Complex.ext (by simp; linarith) (by simp; linarith)
  have hR : ‖a‖ ^ 2 * N ≤ (conj a * D).re := by
    obtain ⟨c, hc0, hcP⟩ : ∃ c : ℂ, c ≠ 0 ∧ (c * P).im = 0 := by
      by_cases hP0 : P = 0
      · exact ⟨1, one_ne_zero, by simp [hP0]⟩
      · exact ⟨conj P, by simpa using hP0, by simp [Complex.mul_im]; ring⟩
    have hLz : c * p + conj c * r = 0 := (mul_eq_zero.1 (show conj a * (c * p + conj c * r) = 0 by
      rw [show conj a * (c * p + conj c * r) = c * P + conj c * Q by dsimp [P, Q]; ring, hQP]
      rw [Complex.mul_im] at hcP
      exact Complex.ext (by simp [Complex.mul_re]) (by simp [Complex.mul_im]; linarith))).resolve_left (by simpa using ha)
    have h2 := (hvar c).2
    rw [hLz, norm_zero, show (conj a * (conj c * c * D)).re = ‖c‖ ^ 2 * (conj a * D).re by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring] at h2
    exact le_of_mul_le_mul_left (by linarith) (pow_pos (norm_pos_iff.2 hc0) 2)
  rw [show conj a * (conj g * g * a + conj g * p + g * r + D) =
    (conj g * g) * (conj a * a) + (conj g * P + g * Q) + conj a * D by dsimp [P, Q]; ring, hQP]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply] at hR ⊢
  linarith

end OMA.Aux433288

open OMA.Aux433288 in
open scoped InnerProductSpace ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_433288.main := by
  intro n _ _ _ A
  set T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n := Matrix.toEuclideanLin A
  simp only [show ∀ v, OMA.S_mo_433288.quadraticValue A v = qf T v from fun _ => rfl]
  obtain ⟨i⟩ := ‹Nonempty n›
  have hcont : Continuous fun v : EuclideanSpace ℂ n => ‖qf T v‖ ^ 2 :=
    ((continuous_id.inner (LinearMap.continuous_of_finiteDimensional T)).norm).pow 2
  obtain ⟨x, hxS, hxmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ n) 1).exists_isMinOn
    ⟨EuclideanSpace.single i 1, by simp⟩ hcont.continuousOn
  have hx : ‖x‖ = 1 := by simpa using hxS
  have hmin1 y (hy : ‖y‖ = 1) : ‖qf T x‖ ^ 2 ≤ ‖qf T y‖ ^ 2 := isMinOn_iff.1 hxmin y (by simpa using hy)
  have hhom v : ‖qf T x‖ ^ 2 * ‖v‖ ^ 4 ≤ ‖qf T v‖ ^ 2 := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp [qf]
    · have hn' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have h := hmin1 _ (norm_smul_inv_norm (𝕜 := ℂ) hv)
      rw [qf_smul, map_inv₀, RCLike.conj_ofReal, norm_mul, norm_mul, norm_inv, RCLike.norm_ofReal, abs_norm] at h
      calc _ ≤ (‖v‖⁻¹ * ‖v‖⁻¹ * ‖qf T v‖) ^ 2 * ‖v‖ ^ 4 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = ‖qf T v‖ ^ 2 * (‖v‖ * ‖v‖⁻¹) ^ 4 := by ring
        _ = _ := by rw [mul_inv_cancel₀ hn', one_pow, mul_one]
  refine ⟨x, hx, hmin1, ?_, fun d ⟨z, hz, hd⟩ => ?_⟩
  · by_cases hm : qf T x = 0
    · exact ⟨0, by simp, fun y => by simp [hm]⟩
    · have hpos : 0 < ‖qf T x‖ := norm_pos_iff.2 hm
      refine ⟨((‖qf T x‖⁻¹ : ℝ) : ℂ) * qf T x, by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hpos.ne'], fun y => ?_⟩
      have hxx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; simp
      have hw : ⟪x, y - ⟪x, y⟫_ℂ • x⟫_ℂ = 0 := by rw [inner_sub_right, inner_smul_right, hxx, mul_one, sub_self]
      generalize ⟪x, y⟫_ℂ = g at hw; generalize hwd : y - g • x = w at hw
      have hy : y = g • x + w := by rw [← hwd]; abel
      have hnormy : ‖y‖ ^ 2 = ‖g‖ ^ 2 + ‖w‖ ^ 2 := by
        rw [hy, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (by rw [inner_smul_left, hw, mul_zero]),
          norm_smul, hx]; ring
      have hqy : qf T y = conj g * g * qf T x + conj g * ⟪x, T w⟫_ℂ + g * ⟪w, T x⟫_ℂ + qf T w := by
        rw [hy]; simp only [qf, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]; ring
      have hk : ‖qf T x‖ ^ 2 * ‖y‖ ^ 2 ≤ (conj (qf T x) * qf T y).re := by
        rw [hnormy, hqy]
        refine alg (qf T x) ⟪x, T w⟫_ℂ ⟪w, T x⟫_ℂ (qf T w) g (‖w‖ ^ 2) hm fun c => ?_
        have hv := variation T x hx hhom (c • w) (by rw [inner_smul_right, hw, mul_zero])
        rw [map_smul, inner_smul_right, inner_smul_left, qf_smul, norm_smul, mul_pow] at hv; exact hv
      have hs : star (((‖qf T x‖⁻¹ : ℝ) : ℂ)) = ((‖qf T x‖⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
      have e : star (((‖qf T x‖⁻¹ : ℝ) : ℂ) * qf T x) * qf T y = ((‖qf T x‖⁻¹ : ℝ) : ℂ) * (conj (qf T x) * qf T y) := by
        rw [star_mul', hs, mul_assoc]; rfl
      change ‖qf T x‖ * ‖y‖ ^ 2 ≤ (star _ * qf T y).re
      rw [e, Complex.re_ofReal_mul, show ‖qf T x‖ * ‖y‖ ^ 2 = ‖qf T x‖⁻¹ * (‖qf T x‖ ^ 2 * ‖y‖ ^ 2) by
        field_simp [hpos.ne']]
      exact mul_le_mul_of_nonneg_left hk (inv_nonneg.2 (norm_nonneg _))
  · have h := hd x; change _ ≤ (star z * qf T x).re at h; rw [hx, one_pow, mul_one] at h
    calc d ≤ (star z * qf T x).re := h
      _ ≤ ‖star z * qf T x‖ := Complex.re_le_norm _
      _ = ‖z‖ * ‖qf T x‖ := by rw [norm_mul, norm_star]
      _ ≤ 1 * ‖qf T x‖ := by gcongr
      _ = ‖qf T x‖ := one_mul _
