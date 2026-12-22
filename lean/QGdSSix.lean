import QGdSTrace
import Mathlib.Tactic.LinearCombination

/-! # Theorem 3: no solution with `d ≥ 6` and `Λ > 0`, for any orthogonal source sets -/

namespace QGdS
open Finset

namespace Config.Core

variable {n : ℕ}

theorem iib_le3 {D : Config n} (hD : D.Core) (hn : n ≤ 3) (hB : ∀ q, Even q → D.F q = 0) :
    ¬ 0 < D.Λ := by
  intro hL
  have h : ∀ I : Finset (Fin n), (Iᶜ).card ≠ 2 → D.t I = 0 := fun I hI => by
    have := card_le I
    exact hD.iib_t (by omega) hB I hI (by omega) (by omega)
  have h1 := hD.L1; have h2 := hD.L2
  rw [weight_sum h] at h2
  unfold Config.F2 at *
  simp only [sum_range_succ, sum_range_zero, hB 0 (by decide), hB 2 (by decide), hB 4 (by decide),
    hB 6 (by decide), nsq_zero] at *
  push_cast at *
  linarith [nsq_nonneg D.H, nsq_nonneg (D.F 3), nsq_nonneg (D.F 5)]

theorem iib_4 {D : Config 4} (hD : D.Core) (hB : ∀ q, Even q → D.F q = 0) : ¬ 0 < D.Λ := by
  intro hL
  have h : ∀ I : Finset (Fin 4), I ≠ ∅ → (Iᶜ).card ≠ 2 → D.t I = 0 := fun I hI hI' => by
    have := card_le I
    refine hD.iib_t (by omega) hB I hI' (fun h4 => hI ?_) (by omega)
    rw [card_compl, Fintype.card_fin] at h4
    exact card_eq_zero.1 (by have := card_le_univ I; simp at this; omega)
  have h1 := hD.L1; have h2 := hD.L2
  rw [← add_sum_erase univ _ (mem_univ (∅ : Finset (Fin 4)))] at h1 h2
  have h3 : ∑ I ∈ univ.erase (∅ : Finset (Fin 4)), (6 - ((Iᶜ).card : ℝ)) * D.t I
      = 4 * ∑ I ∈ univ.erase (∅ : Finset (Fin 4)), D.t I := by
    rw [mul_sum]; refine sum_congr rfl fun I hI => ?_
    by_cases h2 : (Iᶜ).card = 2
    · rw [h2]; norm_num
    · rw [h I (mem_erase.1 hI).1 h2]; simp
  rw [h3] at h2
  have c4 : ((∅ : Finset (Fin 4))ᶜ).card = 4 := by decide
  rw [c4] at h2
  unfold Config.F2 at *
  simp only [sum_range_succ, sum_range_zero, hB 0 (by decide), hB 2 (by decide), hB 4 (by decide),
    hB 6 (by decide), nsq_zero] at *
  push_cast at *
  have p1 := nsq_nonneg D.H; have p2 := nsq_nonneg (D.F 3); have p3 := nsq_nonneg (D.F 5)
  have ht : 0 < D.t ∅ := by linarith
  have hO : D.O ∅ := by by_contra h; linarith [hD.dbrane _ h]
  have hl : ∀ {q} (v : Fin q → Fin 4), legs ∅ v = q := fun v => by simp [legs]
  have hf : D.f = fun _ _ _ => 0 := by
    funext a b c; exact hD.projf ∅ hO a b c (by rw [hl]; decide)
  have hF3 : D.F 3 = 0 := by
    funext v; exact hD.parF hO c4 3 0 0 2 (by norm_num) (by norm_num) v (by rw [hl]; decide)
  have hs : ∑ I ∈ univ.erase (∅ : Finset (Fin 4)), D.t I = 0 := by
    refine sum_eq_zero fun I hI => ?_
    by_cases h2 : (Iᶜ).card = 2
    · exact hD.t_zero h2 (by rw [← hD.bi1, hf, dext_f0]; rfl)
    · exact h I (mem_erase.1 hI).1 h2
  have b := hD.t_sq c4
  rw [← hD.bi3, hF3, dext_zero, Pi.zero_apply, zero_sub, neg_sq] at b
  have := wedge_sq_le D.H (D.F 1) (v := (∅ᶜ : Finset (Fin 4)).orderEmbOfFin c4)
    (((∅ᶜ : Finset (Fin 4)).orderEmbOfFin c4).injective)
  rw [hs] at h1 h2
  rw [hF3, nsq_zero] at h1 h2
  have e1 : D.t ∅ = 8 * D.Λ + nsq D.H + 2 * nsq (D.F 5) := by linarith
  have e2 : nsq (D.F 1) = 4 * D.Λ + nsq D.H + nsq (D.F 5) := by linarith
  have := b.trans_le this
  rw [e1, e2] at this
  nlinarith [mul_pos hL hL, mul_nonneg hL.le p1, mul_nonneg hL.le p3, mul_nonneg p1 p3,
    mul_nonneg p3 p3]

/-- In type IIA with `n ≤ 4` some O6 set contributes. -/
theorem iia_o6 {D : Config n} (hD : D.Core) (hn : n ≤ 4) (hA : ∀ q, Odd q → D.F q = 0)
    (hL : 0 < D.Λ) : ∃ I, (Iᶜ).card = 3 ∧ D.O I := by
  have h : ∀ I : Finset (Fin n), (Iᶜ).card ≠ 3 → D.t I = 0 := fun I hI => by
    have := card_le I
    exact hD.iia_t (by omega) hA I hI (by omega)
  have h1 := (hD.p6 hA h).1
  have h2 : 0 < ∑ I, D.t I := by
    linarith [nsq_nonneg D.H, nsq_nonneg (D.F 2), nsq_nonneg (D.F 4), nsq_nonneg (D.F 6)]
  obtain ⟨I, _, hI⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ)) (by simpa using h2)
  refine ⟨I, ?_, ?_⟩
  · by_contra h'; rw [h I h'] at hI; exact lt_irrefl _ hI
  · by_contra h'; exact absurd (hD.dbrane I h') (not_le.2 hI)

theorem iia_3 {D : Config 3} (hD : D.Core) (hA : ∀ q, Odd q → D.F q = 0) : ¬ 0 < D.Λ := by
  intro hL
  obtain ⟨I, hI, hO⟩ := hD.iia_o6 (by omega) hA hL
  have e : ∀ J : Finset (Fin 3), (Jᶜ).card = 3 → J = ∅ := by decide
  obtain rfl := e I hI
  have h : ∀ J : Finset (Fin 3), (Jᶜ).card ≠ 3 → D.t J = 0 := fun J hJ => by
    have := card_le J
    exact hD.iia_t (by omega) hA J hJ (by omega)
  obtain ⟨h1, h2, -⟩ := hD.p6 hA h
  rw [sum_eq_single ∅ (fun J _ hJ => h J fun c => hJ (e J c)) (by simp)] at h1
  have hF2 : D.F 2 = 0 := by
    funext v
    exact hD.parF hO hI 2 1 0 1 (by norm_num) (by norm_num) v (by simp [legs]; decide)
  have b := hD.t_sq hI
  rw [← hD.bi2, hF2, dext_zero, Pi.zero_apply, zero_sub, neg_sq] at b
  have := b.trans_le (wedge_sq_le D.H (D.F 0) (v := (∅ᶜ : Finset (Fin 3)).orderEmbOfFin hI)
    (((∅ᶜ : Finset (Fin 3)).orderEmbOfFin hI).injective))
  have p1 := nsq_nonneg D.H; have p2 := nsq_nonneg (D.F 4); have p3 := nsq_nonneg (D.F 6)
  rw [hF2, nsq_zero] at h1
  rw [h1, h2] at this
  nlinarith [mul_pos hL hL, mul_nonneg hL.le p1, mul_nonneg hL.le p2, mul_nonneg hL.le p3,
    mul_nonneg p1 p2, mul_nonneg p1 p3, mul_nonneg p2 p3, sq_nonneg (nsq (D.F 4)),
    sq_nonneg (nsq (D.F 6))]

/-- The end of the proof for `d = 6`, type IIA, in components: `a`, `N` and `φ = F₂(·, e_4)`. -/
theorem core6 {L : ℝ} (hL : 0 < L) (a1 b2 a3 n11 n12 n13 n21 n22 n23 n31 n32 n33 u1 u2 u3 : ℝ)
    (J1 : n11 * a1 - n12 * b2 + n13 * a3 = 0) (J2 : n21 * a1 - n22 * b2 + n23 * a3 = 0)
    (J3 : n31 * a1 - n32 * b2 + n33 * a3 = 0)
    (e11 : (a3 * n21 + b2 * n31) - 1 / 2 * (a3 ^ 2 + b2 ^ 2 + n11 ^ 2 + n21 ^ 2 + n31 ^ 2)
      + 1 / 2 * (n11 ^ 2 + n12 ^ 2 + n13 ^ 2)
      = -(4 * L + 1 / 2 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2)) + 1 / 2 * u1 ^ 2)
    (e22 : (-a3 * n12 + a1 * n32) - 1 / 2 * (a3 ^ 2 + a1 ^ 2 + n12 ^ 2 + n22 ^ 2 + n32 ^ 2)
      + 1 / 2 * (n21 ^ 2 + n22 ^ 2 + n23 ^ 2)
      = -(4 * L + 1 / 2 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2)) + 1 / 2 * u2 ^ 2)
    (e33 : (-b2 * n13 - a1 * n23) - 1 / 2 * (b2 ^ 2 + a1 ^ 2 + n13 ^ 2 + n23 ^ 2 + n33 ^ 2)
      + 1 / 2 * (n31 ^ 2 + n32 ^ 2 + n33 ^ 2)
      = -(4 * L + 1 / 2 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2)) + 1 / 2 * u3 ^ 2)
    (e12 : 1 / 2 * (a3 * n22 + b2 * n32 - a3 * n11 + a1 * n31)
      - 1 / 2 * (b2 * a1 + n11 * n12 + n21 * n22 + n31 * n32)
      + 1 / 2 * (n11 * n21 + n12 * n22 + n13 * n23) = 1 / 2 * (u1 * u2))
    (e13 : 1 / 2 * (a3 * n23 + b2 * n33 - b2 * n11 - a1 * n21)
      - 1 / 2 * (-a3 * a1 + n11 * n13 + n21 * n23 + n31 * n33)
      + 1 / 2 * (n11 * n31 + n12 * n32 + n13 * n33) = 1 / 2 * (u1 * u3))
    (e23 : 1 / 2 * (-a3 * n13 + a1 * n33 - b2 * n12 - a1 * n22)
      - 1 / 2 * (a3 * b2 + n12 * n13 + n22 * n23 + n32 * n33)
      + 1 / 2 * (n21 * n31 + n22 * n32 + n23 * n33) = 1 / 2 * (u2 * u3)) : False := by
  have key : 4 * L * (a1 ^ 2 + b2 ^ 2 + a3 ^ 2) + 1 / 2 * ((n11 * a1 - n21 * b2 + n31 * a3) ^ 2
      + (n12 * a1 - n22 * b2 + n32 * a3) ^ 2 + (n13 * a1 - n23 * b2 + n33 * a3) ^ 2)
      + 1 / 2 * ((u1 * b2 + u2 * a1) ^ 2 + (u1 * a3 - u3 * a1) ^ 2 + (u2 * a3 + u3 * b2) ^ 2)
      = 0 := by
    linear_combination a1 ^ 2 * e11 + b2 ^ 2 * e22 + a3 ^ 2 * e33 - 2 * a1 * b2 * e12
      + 2 * a1 * a3 * e13 - 2 * b2 * a3 * e23
      + 1 / 2 * (n11 * a1 - n12 * b2 + n13 * a3) * J1 + 1 / 2 * (n21 * a1 - n22 * b2 + n23 * a3) * J2
      + 1 / 2 * (n31 * a1 - n32 * b2 + n33 * a3) * J3
  have hs : a1 ^ 2 + b2 ^ 2 + a3 ^ 2 ≤ 0 := by
    have : 4 * L * (a1 ^ 2 + b2 ^ 2 + a3 ^ 2) ≤ 0 := by
      have : 0 ≤ 1 / 2 * ((n11 * a1 - n21 * b2 + n31 * a3) ^ 2
        + (n12 * a1 - n22 * b2 + n32 * a3) ^ 2 + (n13 * a1 - n23 * b2 + n33 * a3) ^ 2)
        + 1 / 2 * ((u1 * b2 + u2 * a1) ^ 2 + (u1 * a3 - u3 * a1) ^ 2 + (u2 * a3 + u3 * b2) ^ 2) := by
        positivity
      linarith
    by_contra h; push Not at h; exact absurd this (not_le.2 (by positivity))
  have z1 : a1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1
    (le_antisymm (by linarith [sq_nonneg b2, sq_nonneg a3]) (sq_nonneg a1))
  have z2 : b2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1
    (le_antisymm (by linarith [sq_nonneg a1, sq_nonneg a3]) (sq_nonneg b2))
  have z3 : a3 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1
    (le_antisymm (by linarith [sq_nonneg a1, sq_nonneg b2]) (sq_nonneg a3))
  subst z1 z2 z3
  linarith [sq_nonneg u1, sq_nonneg u2, sq_nonneg u3]

/-- `d = 6`, type IIA. -/
theorem iia_4 {D : Config 4} (hD : D.Core) (hA : ∀ q, Odd q → D.F q = 0) : ¬ 0 < D.Λ := by
  intro hL
  obtain ⟨I, hI, hO⟩ := hD.iia_o6 le_rfl hA hL
  have h : ∀ J : Finset (Fin 4), (Jᶜ).card ≠ 3 → D.t J = 0 := fun J hJ => by
    have := card_le J
    exact hD.iia_t (by omega) hA J hJ (by omega)
  have pH := hD.parH hO
  have pF0 := hD.parF hO hI 0 0 1 2 (by norm_num) (by norm_num)
  have pF2 := hD.parF hO hI 2 1 0 1 (by norm_num) (by norm_num)
  have pF4 := hD.parF hO hI 4 0 (-1) 1 (by norm_num) (by norm_num)
  have pf := hD.projf I hO
  -- no other set contributes
  have e2 : ∀ I J : Finset (Fin 4), (Iᶜ).card = 3 → (Jᶜ).card = 3 → J ≠ I →
    (Jᶜ ∩ Iᶜ).card = 2 := by decide
  have h' : ∀ J, J ≠ I → D.t J = 0 := by
    intro J hJ
    by_cases hc : (Jᶜ).card = 3
    · refine hD.t_zero hc ?_
      have hl := (legs_enum I J hc).trans (e2 I J hI hc hJ)
      rw [← hD.bi2, dext_par pf pF2 _ (by rw [hl]; decide),
        wedge_par pH pF0 _ (by rw [hl]; decide), sub_zero]
    · exact h J hc
  obtain ⟨h1, h2, h3⟩ := hD.p6 hA h
  have e1 : ∀ I : Finset (Fin 4), (Iᶜ).card = 3 → ∃ k, I = {k} := by decide
  obtain ⟨k, rfl⟩ := e1 I hI
  -- the frame: `k` along the plane, `i, j, l` transverse
  obtain ⟨i, j, l, hik, hjk, hlk, hij, hil, hjl⟩ : ∃ i j l : Fin 4,
      i ≠ k ∧ j ≠ k ∧ l ≠ k ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l := by clear * -; revert k; decide
  have hu : (univ : Finset (Fin 4)) = {k, i, j, l} := by
    clear * - hik hjk hlk hij hil hjl; revert k i j l; decide
  have sum4 : ∀ g : Fin 4 → ℝ, ∑ x, g x = g k + g i + g j + g l := by
    intro g
    rw [hu, sum_insert (by simp [hik.symm, hjk.symm, hlk.symm]), sum_insert (by simp [hij, hil]),
      sum_insert (by simp [hjl]), sum_singleton]; ring
  have tr0 : ∀ {q} (v : Fin q → Fin 4), legs {k} v = ∑ i, if v i = k then 0 else 1 := by
    intro q v; simp [legs]
  -- structure constants
  have an := hD.anti
  have f1 : ∀ x y z, x ≠ k → y ≠ k → z ≠ k → D.f x y z = 0 := by
    intro x y z hx hy hz; apply pf; rw [tr0, Fin.sum_univ_three]; simp [hx, hy, hz]; decide
  have f2 : ∀ x, D.f x k k = 0 := fun x => by linarith [an x k k]
  have f3 : ∀ x, D.f k k x = 0 := by
    intro x; by_cases hx : x = k
    · rw [hx, f2]
    · apply pf; rw [tr0, Fin.sum_univ_three]; simp [hx]
  have f4 : ∀ x, D.f k x k = 0 := fun x => by rw [an, f3, neg_zero]
  have f5 : ∀ x y, y ≠ k → D.f x y k = -D.f x k y := fun x y _ => an x y k
  have f6 : ∀ x, D.f k x x = 0 := fun x => by linarith [an k x x]
  have f7 := an k j i; have f8 := an k l i; have f9 := an k l j
  -- H
  have aH := fun a b c => hD.altH.three a b c
  have H1 : ∀ x y, D.H ![k, x, y] = 0 := by
    intro x y
    by_cases hx : x = k
    · exact hD.altH.eq_zero (i := 0) (j := 1) (by decide) (by simp [hx])
    by_cases hy : y = k
    · exact hD.altH.eq_zero (i := 0) (j := 2) (by decide) (by simp [hy])
    apply pH; rw [tr0, Fin.sum_univ_three]; simp [hx, hy]; decide
  have H2 : ∀ x y, D.H ![x, k, y] = 0 := fun x y => by rw [(aH x k y).1, H1, neg_zero]
  have H3 : ∀ x y, D.H ![x, y, k] = 0 := fun x y => by rw [(aH x y k).2, H2, neg_zero]
  have H4 : ∀ x y, D.H ![x, x, y] = 0 := fun x y => by linarith [(aH x x y).1]
  have H5 : ∀ x y, D.H ![y, x, x] = 0 := fun x y => by linarith [(aH y x x).2]
  have H6 : ∀ x y, D.H ![x, y, x] = 0 := fun x y => by rw [(aH x y x).2, H4, neg_zero]
  have o1 : D.H ![i, l, j] = -D.H ![i, j, l] := (aH i l j).2
  have o2 : D.H ![j, i, l] = -D.H ![i, j, l] := (aH j i l).1
  have o3 : D.H ![j, l, i] = D.H ![i, j, l] := by rw [(aH j l i).2, o2, neg_neg]
  have o4 : D.H ![l, i, j] = D.H ![i, j, l] := by rw [(aH l i j).1, o1, neg_neg]
  have o5 : D.H ![l, j, i] = -D.H ![i, j, l] := by rw [(aH l j i).2, o4]
  -- F₂, F₄, F₆
  have aF := (hD.altF 2).two
  have G1 : ∀ x y, x ≠ k → y ≠ k → D.F 2 ![x, y] = 0 := by
    intro x y hx hy; apply pF2; rw [tr0, Fin.sum_univ_two]; simp [hx, hy]; decide
  have G2 : D.F 2 ![k, k] = 0 := by linarith [aF k k]
  have G3 : ∀ x, x ≠ k → D.F 2 ![k, x] = -D.F 2 ![x, k] := fun x _ => aF k x
  have F4 : D.F 4 = 0 := by
    funext v
    by_cases hv : Function.Injective v
    · apply pF4
      have hb := hv.bijective_of_finite
      rw [tr0, hb.sum_comp (fun x => if x = k then 0 else 1)]
      clear * -; revert k; decide
    · simp only [Function.Injective, not_forall] at hv
      obtain ⟨a, b, h, hab⟩ := hv
      exact (hD.altF 4).eq_zero hab h
  have F6 : D.F 6 = 0 := (hD.altF 6).eq_zero_of_lt (by omega)
  -- the Einstein equation on the transverse directions, equation (6E)
  have nH : nsq D.H = D.H ![i, j, l] ^ 2 := by
    rw [nsq3]; simp only [sum4, H1, H2, H3, H4, H5, H6, o1, o2, o3, o4, o5]; ring
  have nF : nsq (D.F 2) = D.F 2 ![i, k] ^ 2 + D.F 2 ![j, k] ^ 2 + D.F 2 ![l, k] ^ 2 := by
    rw [nsq2]; simp only [sum4, G2, G1, G3, hik, hjk, hlk, ne_eq, not_false_eq_true]; ring
  have so : ∀ x, x ≠ k → ∑ J, (if x ∈ J then D.t J else 0) = 0 := by
    intro x hx; refine sum_eq_zero fun J _ => ?_
    by_cases hJ : J = {k}
    · rw [hJ, if_neg (by simpa using hx)]
    · rw [h' J hJ, ite_self]
  have E : ∀ x y, x ≠ k → y ≠ k → ric D.f x y = 1 / 2 * cip D.H D.H x y
      + 1 / 2 * (D.F 2 ![x, k] * D.F 2 ![y, k]) + if x = y then
        -(4 * D.Λ + 1 / 2 * nsq D.H + 1 / 2 * nsq (D.F 2)) else 0 := by
    intro x y hx hy
    rw [hD.ein x y, so x hx, h3, h1, h2]
    simp only [sum_range_succ, sum_range_zero, hA 1 (by decide), hA 3 (by decide),
      hA 5 (by decide), F4, F6, nsq_zero, cip_zero, zero_add, Nat.reduceAdd]
    rw [cip2 (D.F 2), sum4, G1 x i hx hik, G1 x j hx hjk, G1 x l hx hlk]
    split_ifs <;> ring
  have e11 := E i i hik hik; have e22 := E j j hjk hjk; have e33 := E l l hlk hlk
  have e12 := E i j hik hjk; have e13 := E i l hik hlk; have e23 := E j l hjk hlk
  rw [nH, nF] at e11 e22 e33
  simp only [ric, cip3, sum4, H1, H2, H3, H4, H5, H6, o1, o2, o3, o4, o5, f2, f3, f4, f6, f7, f8,
    f9, f1, f5, hik, hjk, hlk, hij, hil, hjl, ne_eq, not_false_eq_true, if_true, if_false]
    at e11 e22 e33 e12 e13 e23
  have J := fun e => hD.jac e i j l
  have J1 := J i; have J2 := J j; have J3 := J l
  have U := hD.unim k
  simp only [sum4, f2, f3, f4, f6, f7, f8, f9, f1, f5, hik, hjk, hlk, ne_eq, not_false_eq_true]
    at J1 J2 J3 U
  exact core6 hL (D.f k j l) (D.f k i l) (D.f k i j) (D.f i k i) (D.f i k j) (D.f i k l)
    (D.f j k i) (D.f j k j) (D.f j k l) (D.f l k i) (D.f l k j) (D.f l k l)
    (D.F 2 ![i, k]) (D.F 2 ![j, k]) (D.F 2 ![l, k])
    (by linear_combination J1) (by linear_combination J2) (by linear_combination J3)
    (by linear_combination e11) (by linear_combination e22) (by linear_combination e33)
    (by linear_combination e12) (by linear_combination e13) (by linear_combination e23)

end Config.Core

/-- **Theorem 3.** Type II supergravity on a group manifold of dimension `n = 10 - d` with constant
fluxes and smeared sources: for `d ≥ 6` there is no solution with `Λ > 0`, for any orthogonal
source sets. The flux equations and `dH = 0` are not used. -/
theorem no_deSitter_d_ge_six {d n : ℕ} (h : d + n = 10) (hd : 6 ≤ d) (D : Config n)
    (hD : D.Core) : ¬ 0 < D.Λ := by
  rcases hD.type with hA | hB
  · intro hL
    have h3 : 3 ≤ n := by
      obtain ⟨I, hI, -⟩ := hD.iia_o6 (by omega) hA hL
      have := Config.Core.card_le I; omega
    obtain rfl | rfl : n = 3 ∨ n = 4 := by omega
    · exact hD.iia_3 hA hL
    · exact hD.iia_4 hA hL
  · by_cases h4 : n = 4
    · subst h4; exact hD.iib_4 hB
    · exact hD.iib_le3 (by omega) hB

theorem no_solution_d_ge_six {d n : ℕ} (h : d + n = 10) (hd : 6 ≤ d) (D : Config n)
    (hD : D.IsSolution) : ¬ 0 < D.Λ := no_deSitter_d_ge_six h hd D hD.toCore

end QGdS
#print axioms QGdS.no_deSitter_d_ge_six
#print axioms QGdS.no_solution_d_ge_six
