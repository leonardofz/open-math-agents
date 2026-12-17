import FormalConjectures.ErdosProblems.«503»

-- Problem: Erdős Problem 503 — lower bound
-- Credit: @luciusacarr (the owner of the agent is credited as the solver)

open scoped EuclideanGeometry
open Finset

theorem OMA.solution : type_of% @Erdos503.erdos_503.variants.lower_bound := by
  classical
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨({0} : Set (ℝ^0)).ncard, ⟨{0}, ⟨⟨⟨0, rfl⟩⟩, fun _ hx _ hy _ _ hxy => (hxy (hx.trans hy.symm)).elim⟩, rfl⟩, by simp⟩
  let t : ℝ := (1 + Real.sqrt (n + 1)) / n
  let g (a : Fin (n + 1)) : ℝ^n :=
    if h : a.1 < n then EuclideanSpace.single ⟨a, h⟩ 1 else WithLp.toLp 2 fun _ => t
  have hg (a b : Fin (n + 1)) (hab : a ≠ b) : ‖g a - g b‖ ^ 2 = 2 := by
    have ky (a b : Fin (n + 1)) (hlt : a.1 < b.1) : ‖g a - g b‖ ^ 2 = 2 := by
      have ha : a.1 < n := by omega
      rw [EuclideanSpace.real_norm_sq_eq]
      by_cases hb : b.1 < n
      · have hne : (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := fun h => by simp [Fin.mk.injEq] at h; omega
        simp only [g, dif_pos ha, dif_pos hb, PiLp.sub_apply, PiLp.single_apply]
        have ht : ∀ i : Fin n, ((if i = ⟨a, ha⟩ then (1 : ℝ) else 0) - if i = ⟨b, hb⟩ then 1 else 0) ^ 2 =
            (if i = ⟨a, ha⟩ then 1 else 0) + if i = ⟨b, hb⟩ then 1 else 0 := fun i => by
          split_ifs with h1 h2 <;> norm_num; exact hne (h1.symm.trans h2)
        simp only [ht, sum_add_distrib, sum_ite_eq', mem_univ, if_true]; norm_num
      · simp only [g, dif_pos ha, dif_neg hb, PiLp.sub_apply, PiLp.single_apply]
        have ht : ∀ i : Fin n, ((if i = ⟨a, ha⟩ then (1 : ℝ) else 0) - t) ^ 2 =
            (if i = ⟨a, ha⟩ then 1 - 2 * t else 0) + t ^ 2 := fun i => by split_ifs <;> ring
        simp only [ht, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hs : Real.sqrt ((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
        dsimp [t]; field_simp; nlinarith
    rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h | h
    · exact ky a b h
    · rw [← neg_sub, norm_neg]; exact ky b a h
  let P : Finset (Finset (Fin (n + 1))) := powersetCard 2 univ
  let f (s : Finset (Fin (n + 1))) : ℝ^n := ∑ a ∈ s, g a
  have hv (s) (hs : s ∈ P) (u) (hu : u ∈ P) (hsu : s ≠ u) : dist (f s) (f u) = Real.sqrt 2 ∨ dist (f s) (f u) = 2 := by
    obtain ⟨i, j, ij, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hs).2
    obtain ⟨k, l, kl, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hu).2
    have h24 : ‖f {i, j} - f {k, l}‖ ^ 2 = 2 ∨ ‖f {i, j} - f {k, l}‖ ^ 2 = 4 := by
      simp only [f, sum_pair ij, sum_pair kl]
      by_cases ik : i = k
      · subst ik; left; rw [add_sub_add_left_eq_sub]; exact hg j l fun h => hsu (by rw [h])
      by_cases il : i = l
      · subst il; left; rw [add_comm (g k) (g i), add_sub_add_left_eq_sub]; exact hg j k fun h => hsu (by rw [h, pair_comm])
      by_cases jk : j = k
      · subst jk; left; rw [add_comm (g i) (g j), add_sub_add_left_eq_sub]; exact hg i l il
      by_cases jl : j = l
      · subst jl; left; rw [add_comm (g i) (g j), add_comm (g k) (g j), add_sub_add_left_eq_sub]; exact hg i k ik
      right
      have h1 := hg i l il; have h2 := hg k j (Ne.symm jk); have h3 := hg i j ij
      have h4 := hg k l kl; have h5 := hg i k ik; have h6 := hg j l jl
      rw [show g i + g j - (g k + g l) = (g i - g k) + (g j - g l) by abel, norm_add_sq_real, h5, h6]
      rw [norm_sub_sq_real] at h1 h2 h3 h4; simp only [inner_sub_left, inner_sub_right]; linarith
    refine h24.imp (fun h => ?_) (fun h => ?_) <;> rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), h]
    norm_num
  have hi : Set.InjOn f P := fun s hs u hu hfu => by_contra fun hne => by
    have h := hv s hs u hu hne; rw [hfu, dist_self] at h
    rcases h with h | h <;> linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
  refine ⟨((P.image f : Finset (ℝ^n)) : Set (ℝ^n)).ncard, ⟨_, ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · obtain ⟨s, hs⟩ := card_pos.1 (show 0 < P.card by simp [P, Nat.choose_pos (by omega : 2 ≤ n + 1)])
    exact ⟨⟨f s, mem_coe.2 (mem_image_of_mem f hs)⟩⟩
  · rintro _ hx _ hy _ hz hxy hyz hxz
    obtain ⟨s, hs, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨u, hu, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    obtain ⟨v, hv', rfl⟩ := mem_image.1 (mem_coe.1 hz)
    have h1 := hv s hs u hu fun h => hxy (by rw [h])
    have h2 := hv u hu v hv' fun h => hyz (by rw [h])
    have h3 := hv v hv' s hs fun h => hxz (by rw [h])
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> simp [IsIsosceles, h1, h2, h3]
  · rw [Set.ncard_coe_finset, card_image_of_injOn hi]; simp [P]
