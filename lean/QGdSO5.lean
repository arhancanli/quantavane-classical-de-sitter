import QGdSO5B
import QGdSTorus

/-! # Theorem 1 for `p = 5`: no solution with `d = 4`, `Λ > 0` and one set of O5-planes/D5-branes -/

namespace QGdS
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

variable {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F : (q : ℕ) → Ten 6 q}
  {J : (q : ℕ) → Ten 6 q} {Λ t : ℝ}

theorem six : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide

namespace Fr

/-- `A^Y ≠ 0`, for `Y = e_4` and `Y = e_5`, by components. -/
theorem A5 (fr : Fr f H F J Λ t) (h1 : f 5 0 1 = 0) (h2 : f 5 0 2 = 0) (h3 : f 5 0 3 = 0) (h4 : f 5 1 2 = 0)
    (h5 : f 5 1 3 = 0) (h6 : f 5 2 3 = 0) : False := by
  refine fr.s.noA fr.hL (j := 5) (by decide) (fr.p 5 (by decide)) fun a b => ?_
  have an := fr.s.E.anti 5
  rcases six a with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases six b with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact fr.an0 _ _
    | assumption
    | (rw [an, neg_eq_zero]; assumption)
    | exact fr.z3 _ _ _ (by decide) (by decide) (by decide)
    | exact fr.zab _ _ _ (by decide) (by decide) (by decide)
    | (rw [an, neg_eq_zero]; exact fr.z3 _ _ _ (by decide) (by decide) (by decide))

theorem A4 (fr : Fr f H F J Λ t) (h1 : f 4 0 1 = 0) (h2 : f 4 0 2 = 0) (h3 : f 4 0 3 = 0) (h4 : f 4 1 2 = 0)
    (h5 : f 4 1 3 = 0) (h6 : f 4 2 3 = 0) : False := by
  refine fr.s.noA fr.hL (j := 4) (by decide) (fr.p 4 (by decide)) fun a b => ?_
  have an := fr.s.E.anti 4
  rcases six a with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases six b with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact fr.an0 _ _
    | assumption
    | (rw [an, neg_eq_zero]; assumption)
    | exact fr.z3 _ _ _ (by decide) (by decide) (by decide)
    | exact fr.zab _ _ _ (by decide) (by decide) (by decide)
    | (rw [an, neg_eq_zero]; exact fr.z3 _ _ _ (by decide) (by decide) (by decide))

/-! ## Case 1: `[P, P] = 0` -/

theorem C1a (fr : Fr f H F J Λ t) (a1 : f 4 1 2 = 0) (a2 : f 4 1 3 = 0) (a3 : f 4 2 3 = 0) (a4 : f 5 1 2 = 0)
    (a5 : f 5 1 3 = 0) (a6 : f 5 2 3 = 0) (b2 : f 4 0 2 = 0) (b3 : f 4 0 3 = 0) (b3' : f 5 0 3 = 0) : False := by
  have b1 : f 4 0 1 ≠ 0 := fun b1 => fr.A4 b1 b2 b3 a1 a2 a3
  by_cases b2' : f 5 0 2 = 0
  · -- `b⁵ ∥ b⁴`: a combination `Y` has `A^Y = 0`
    obtain ⟨c, z, h1, h2⟩ := ang' (f 4 0 1) (f 5 0 1)
    have e : (4 : Fin 6) ≠ 5 := by decide
    have fr' := fr.giv e (by decide) (by decide) (by decide) h1
    refine fr'.A5 ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [rotf_giv e] <;> simp only [mix] <;> norm_num
    · linarith
    · rw [b2, b2']; ring
    · rw [b3, b3']; ring
    · rw [a1, a4]; ring
    · rw [a2, a5]; ring
    · rw [a3, a6]; ring
  · have q : ∀ a : Fin 6, a = 4 ∨ a = 5 → f 1 1 a = 0 ∧ f 1 2 a = 0 ∧ f 1 3 a = 0 ∧ f 2 1 a = 0 ∧ f 2 2 a = 0 ∧
        f 2 3 a = 0 := by
      intro a ha
      have k : ∀ j : Fin 6, j = 1 ∨ j = 2 ∨ j = 3 → f 1 j a = 0 ∧ f 2 j a = 0 := by
        intro j hj
        have q4 := fr.s.E.jac 4 a 0 j; have q5 := fr.s.E.jac 5 a 0 j
        have r1 : f 1 j a * f 4 0 1 = 0 := by
          rcases ha with rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
          · simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0,
              mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg,
              a1, a2, a3, a4, a5, a6, b2, b3, b3'] at q4
            linarith
        have r1' := (mul_eq_zero.1 r1).resolve_right b1
        have r2 : f 2 j a * f 5 0 2 = 0 := by
          rcases ha with rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
          · simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0,
              mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg,
              a1, a2, a3, a4, a5, a6, b2, b3, b3', r1'] at q5
            linarith
        exact ⟨r1', (mul_eq_zero.1 r2).resolve_right b2'⟩
      exact ⟨(k 1 (by decide)).1, (k 2 (by decide)).1, (k 3 (by decide)).1, (k 1 (by decide)).2,
        (k 2 (by decide)).2, (k 3 (by decide)).2⟩
    have t4 := fr.tr 4 (by decide); have t5 := fr.tr 5 (by decide)
    obtain ⟨u1, _, u3, _, u5, u6⟩ := q 4 (by decide)
    obtain ⟨v1, _, v3, _, v5, v6⟩ := q 5 (by decide)
    have u7 : f 3 3 4 = 0 := by linarith
    have v7 : f 3 3 5 = 0 := by linarith
    refine fr.s.noP fr.hL (j := 3) (by decide) (fr.p 3 (by decide)) fun a b => ?_
    have an := fr.s.E.anti
    have f04 := fr.f0 3 4; have f05 := fr.f0 3 5
    rcases six a with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases six b with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact fr.an0 _ _
      | assumption
      | (rw [an, neg_eq_zero]; assumption)
      | exact fr.z1 _ _ _ (by decide) (by decide) (by decide)
      | exact fr.z3 _ _ _ (by decide) (by decide) (by decide)

/-- Rotations of `P` keep `[P, P] = 0`. -/
theorem C1 (fr : Fr f H F J Λ t) (a1 : f 4 1 2 = 0) (a2 : f 4 1 3 = 0) (a3 : f 4 2 3 = 0) (a4 : f 5 1 2 = 0)
    (a5 : f 5 1 3 = 0) (a6 : f 5 2 3 = 0) : False := by
  have an := fr.s.E.anti
  -- first rotation: `f 4 0 3 = 0`
  obtain ⟨c, z, h1, h2⟩ := ang' (f 4 0 2) (f 4 0 3)
  have e : (2 : Fin 6) ≠ 3 := by decide
  have fr1 := fr.giv e (by decide) (by decide) (by decide) h1
  have key : ∀ {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F J : (q : ℕ) → Ten 6 q}, Fr f H F J Λ t →
      f 4 1 2 = 0 → f 4 1 3 = 0 → f 4 2 3 = 0 → f 5 1 2 = 0 → f 5 1 3 = 0 → f 5 2 3 = 0 → f 4 0 3 = 0 → False := by
    clear * -
    intro f H F J fr a1 a2 a3 a4 a5 a6 b3
    have an := fr.s.E.anti
    obtain ⟨c, z, h1, h2⟩ := ang' (f 4 0 1) (f 4 0 2)
    have e : (1 : Fin 6) ≠ 2 := by decide
    have fr1 := fr.giv e (by decide) (by decide) (by decide) h1
    have key2 : ∀ {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F J : (q : ℕ) → Ten 6 q}, Fr f H F J Λ t →
        f 4 1 2 = 0 → f 4 1 3 = 0 → f 4 2 3 = 0 → f 5 1 2 = 0 → f 5 1 3 = 0 → f 5 2 3 = 0 → f 4 0 3 = 0 →
        f 4 0 2 = 0 → False := by
      clear * -
      intro f H F J fr a1 a2 a3 a4 a5 a6 b3 b2
      have an := fr.s.E.anti
      obtain ⟨c, z, h1, h2⟩ := ang' (f 5 0 2) (f 5 0 3)
      have e : (2 : Fin 6) ≠ 3 := by decide
      have fr1 := fr.giv e (by decide) (by decide) (by decide) h1
      have a3' : f 4 3 2 = 0 := by rw [an, a3, neg_zero]
      have a6' : f 5 3 2 = 0 := by rw [an, a6, neg_zero]
      refine fr1.C1a ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [rotf_giv e] <;>
        simp [mix, a1, a2, a3, a4, a5, a6, a3', a6', b2, b3, fr.an0]
      linarith
    have a1' : f 4 2 1 = 0 := by rw [an, a1, neg_zero]
    have a4' : f 5 2 1 = 0 := by rw [an, a4, neg_zero]
    refine key2 fr1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [rotf_giv e] <;>
      simp [mix, a1, a2, a3, a4, a5, a6, a1', a4', b3, fr.an0]
    linarith
  have a3' : f 4 3 2 = 0 := by rw [an, a3, neg_zero]
  have a6' : f 5 3 2 = 0 := by rw [an, a6, neg_zero]
  refine key fr1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [rotf_giv e] <;>
    simp [mix, a1, a2, a3, a4, a5, a6, a3', a6', fr.an0]
  linarith

/-! ## The other cases: `a⁴ ∥ e_1` -/

/-- Case 3 with `b⁵ · e_1 = 0`, `b⁴ · e_1 ≠ 0`. -/
theorem C3 (fr : Fr f H F J Λ t) (a14 : ∀ i, f i 1 4 = 0) (a15 : ∀ i, f i 1 5 = 0) (a1 : f 4 1 2 = 0)
    (a2 : f 4 1 3 = 0) (a4 : f 5 1 2 = 0) (a5 : f 5 1 3 = 0) (a : f 4 2 3 ≠ 0 ∨ f 5 2 3 ≠ 0)
    (b1 : f 4 0 1 ≠ 0) (b1' : f 5 0 1 = 0) : False := by
  have an := fr.s.E.anti
  have q : ∀ i : Fin 6, i = 1 ∨ i = 2 ∨ i = 3 → f i 2 4 = 0 ∧ f i 3 4 = 0 := by
    intro i hi
    have q2 := fr.s.E.jac i 0 2 1; have q3 := fr.s.E.jac i 0 3 1
    constructor
    · refine (mul_eq_zero.1 (?_ : f i 2 4 * f 4 0 1 = 0)).resolve_right b1
      rcases hi with rfl | rfl | rfl <;>
      · simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg,
          a14, a15, a1, a2, a4, a5, b1'] at q2
        linarith
    · refine (mul_eq_zero.1 (?_ : f i 3 4 * f 4 0 1 = 0)).resolve_right b1
      rcases hi with rfl | rfl | rfl <;>
      · simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg,
          a14, a15, a1, a2, a4, a5, b1'] at q3
        linarith
  have a24 : ∀ i, f i 2 4 = 0 := by
    intro i
    rcases six i with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [fr.f0 _ _, (q 1 (by decide)).1, (q 2 (by decide)).1, (q 3 (by decide)).1,
      fr.z3 _ _ _ (by decide) (by decide) (by decide), fr.z3 _ _ _ (by decide) (by decide) (by decide)]
  have a34 : ∀ i, f i 3 4 = 0 := by
    intro i
    rcases six i with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [fr.f0 _ _, (q 1 (by decide)).2, (q 2 (by decide)).2, (q 3 (by decide)).2,
      fr.z3 _ _ _ (by decide) (by decide) (by decide), fr.z3 _ _ _ (by decide) (by decide) (by decide)]
  have k1 := fr.s.E.jac 4 4 0 2; have k2 := fr.s.E.jac 4 4 0 3
  have k3 := fr.s.E.jac 5 4 0 2; have k4 := fr.s.E.jac 5 4 0 3
  simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg,
    a14, a15, a1, a2, a4, a5, b1', a24, a34] at k1 k2 k3 k4
  have c2 : f 2 0 4 = 0 := by
    rcases a with a | a
    · exact (mul_eq_zero.1 (by linarith : f 2 0 4 * f 4 2 3 = 0)).resolve_right a
    · exact (mul_eq_zero.1 (by linarith : f 2 0 4 * f 5 2 3 = 0)).resolve_right a
  have c3 : f 3 0 4 = 0 := by
    rcases a with a | a
    · exact (mul_eq_zero.1 (by linarith : f 3 0 4 * f 4 2 3 = 0)).resolve_right a
    · exact (mul_eq_zero.1 (by linarith : f 3 0 4 * f 5 2 3 = 0)).resolve_right a
  -- `κ · e_1 = 0`
  have K1 : H ![1, 4, 5] = 0 := by
    by_contra K1
    have q1 := fr.s.E.dH ![0, 1, 2, 4]; have q2 := fr.s.E.dH ![0, 1, 3, 4]
    have q3 := fr.s.E.dH ![1, 2, 3, 4]
    rw [dext_three an fr.s.E.altH] at q1 q2 q3
    simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0,
      fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg,
      a14, a15, a1, a2, a4, a5, b1', a24, a34, c2, c3] at q1 q2 q3
    exact fr.A5 b1' ((mul_eq_zero.1 (by linarith : f 5 0 2 * H ![1, 4, 5] = 0)).resolve_right K1)
      ((mul_eq_zero.1 (by linarith : f 5 0 3 * H ![1, 4, 5] = 0)).resolve_right K1) a4 a5
      ((mul_eq_zero.1 (by linarith : f 5 2 3 * H ![1, 4, 5] = 0)).resolve_right K1)
  have q1 := fr.s.b3 1 2 4 5; have q2 := fr.s.b3 1 3 4 5; have q3 := fr.s.b3 2 3 4 5
  rw [fr.s.J4 _ ⟨2, by decide⟩] at q1 q2 q3
  simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0,
    fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg,
    a14, a15, a1, a2, a4, a5, b1', a24, a34, c2, c3, K1,
    fr.p 1 (by decide), fr.p 2 (by decide), fr.p 3 (by decide), fr.p 4 (by decide), fr.p 5 (by decide)]
    at q1 q2 q3
  have T := fr.tr 5 (by decide)
  rw [a15, zero_add] at T
  by_cases h0 : -F 3 ![1, 3, 4] ≠ 0 ∨ F 3 ![1, 2, 4] ≠ 0
  · -- `n_5` has a kernel vector in `⟨e_2, e_3⟩`: Lemma 8
    obtain ⟨c, z, h1, h2, h3⟩ := ang (-F 3 ![1, 3, 4]) (F 3 ![1, 2, 4]) h0
    set p := F 3 ![1, 2, 4]
    set q := F 3 ![1, 3, 4]
    have h2' : z * q + c * p = 0 := by linarith
    have m1 : c * f 1 2 5 + z * f 1 3 5 = 0 := by
      refine (mul_eq_zero.1 (?_ : (c * f 1 2 5 + z * f 1 3 5) * (c * -q + z * p) = 0)).resolve_right h3
      have q3' : p * f 1 3 5 = q * f 1 2 5 := by linear_combination q3 + F 3 ![2, 3, 4] * T
      linear_combination (z * f 1 2 5 - c * f 1 3 5) * h2' + (c ^ 2 + z ^ 2) * q3'
    have q1' : p * f 2 2 5 + q * f 3 2 5 = 0 := by linarith
    have q2' : p * f 2 3 5 + q * f 3 3 5 = 0 := by linarith
    have m2 : c * f 2 2 5 + z * f 2 3 5 = 0 := by
      refine (mul_eq_zero.1 (?_ : (c * f 2 2 5 + z * f 2 3 5) * (c * -q + z * p) = 0)).resolve_right h3
      linear_combination (z * f 2 2 5 - c * f 2 3 5) * h2' + (c ^ 2 + z ^ 2) * (q2' - q * T)
    have m3 : c * f 3 2 5 + z * f 3 3 5 = 0 := by
      refine (mul_eq_zero.1 (?_ : (c * f 3 2 5 + z * f 3 3 5) * (c * -q + z * p) = 0)).resolve_right h3
      linear_combination (z * f 3 2 5 - c * f 3 3 5) * h2' + (c ^ 2 + z ^ 2) * (p * T - q1')
    have e : (2 : Fin 6) ≠ 3 := by decide
    have fr' := fr.giv e (by decide) (by decide) (by decide) h1
    have w : W12 (rotf (QGdS.giv 2 3 c z) f) := by
      refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩ <;> rw [rotf_giv e]
      · simp [mix, a14]
      · simp [mix, a15]
      · simp [mix, a24, a34]
      · rcases six i with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [mix, fr.f0]
        · simp [mix, m1]
        · simp [mix, m2, m3]
        · simp [mix, m2, m3]
        · simp (disch := decide) [mix, fr.z3]
        · simp (disch := decide) [mix, fr.z3]
      · simp [mix, a1, a2]
      · simp [mix, a4, a5]
    refine fr'.L4 (fr'.w' w ?_)
    have g : ∀ x : Fin 6, x ≠ 2 → x ≠ 3 → rotf (QGdS.giv 2 3 c z) f x 2 3 = f x 2 3 := by
      intro x hx hx'
      rw [rotf_giv e]
      have k : ∀ g : Fin 6 → ℝ, mix 2 3 c z g x = g x := fun g => by
        unfold mix; rw [if_neg hx, if_neg hx']
      rw [k]
      show c * (-z * f x 2 2 + c * f x 2 3) + z * (-z * f x 3 2 + c * f x 3 3) = f x 2 3
      rw [fr.an0, fr.an0, an x 3 2]
      linear_combination f x 2 3 * h1
    rcases a with a | a
    · right; left; rw [g 4 (by decide) (by decide)]; exact a
    · right; right; right; rw [g 5 (by decide) (by decide)]; exact a
  · push Not at h0
    exact fr.L3 a14 a15 a24 a34 c2 c3 b1' a1 a2 a4 a5 K1 h0.2 (by linarith [h0.1])

/-- `a⁴ ∥ e_1`, `a⁴ ≠ 0`. -/
theorem C2 (fr : Fr f H F J Λ t) (a1 : f 4 1 2 = 0) (a2 : f 4 1 3 = 0) (a3 : f 4 2 3 ≠ 0) : False := by
  have an := fr.s.E.anti
  -- `n_a e_1 = 0`
  have q : ∀ a : Fin 6, a = 4 ∨ a = 5 → f 1 1 a = 0 ∧ f 2 1 a = 0 ∧ f 3 1 a = 0 := by
    intro a ha
    have T := fr.tr a (by rcases ha with rfl | rfl <;> decide)
    have q1 := fr.s.E.jac 4 a 1 2; have q2 := fr.s.E.jac 4 a 1 3; have q3 := fr.s.E.jac 4 a 2 3
    have r1 : f 3 1 a * f 4 2 3 = 0 := by
      rcases ha with rfl | rfl <;>
      · simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg, a1, a2] at q1
        linarith
    have r2 : f 2 1 a * f 4 2 3 = 0 := by
      rcases ha with rfl | rfl <;>
      · simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg, a1, a2] at q2
        linarith
    have r3 : (f 2 2 a + f 3 3 a) * f 4 2 3 = 0 := by
      rcases ha with rfl | rfl <;>
      · simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg, a1, a2] at q3
        linarith
    exact ⟨by linarith [(mul_eq_zero.1 r3).resolve_right a3], (mul_eq_zero.1 r2).resolve_right a3,
      (mul_eq_zero.1 r1).resolve_right a3⟩
  have col : ∀ a : Fin 6, a = 4 ∨ a = 5 → ∀ i, f i 1 a = 0 := by
    intro a ha i
    obtain ⟨u1, u2, u3⟩ := q a ha
    have ha' : (4 : Fin 6) ≤ a := by rcases ha with rfl | rfl <;> decide
    rcases six i with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [fr.f0 _ _, u1, u2, u3, fr.z3 _ _ _ (by decide) (by decide) ha',
      fr.z3 _ _ _ (by decide) (by decide) ha']
  have a14 := col 4 (by decide); have a15 := col 5 (by decide)
  by_cases h : f 5 1 3 ≠ 0 ∨ -f 5 1 2 ≠ 0
  · -- `a⁴, a⁵` independent
    obtain ⟨c, z, h1, h2, h3⟩ := ang _ _ h
    have e : (2 : Fin 6) ≠ 3 := by decide
    have fr' := fr.giv e (by decide) (by decide) (by decide) h1
    have key : ∀ {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F J : (q : ℕ) → Ten 6 q}, Fr f H F J Λ t →
        f 4 1 2 = 0 → f 4 1 3 = 0 → (∀ i, f i 1 4 = 0) → (∀ i, f i 1 5 = 0) → f 5 1 2 = 0 → f 5 1 3 ≠ 0 →
        False := by
      clear * -
      intro f H F J fr a1 a2 a14 a15 a4 a5
      have q : ∀ a : Fin 6, a = 4 ∨ a = 5 → ∀ i, f i 2 a = 0 := by
        intro a ha
        have T := fr.tr a (by rcases ha with rfl | rfl <;> decide)
        have q1 := fr.s.E.jac 5 a 1 2; have q2 := fr.s.E.jac 5 a 1 3; have q3 := fr.s.E.jac 5 a 2 3
        have r0 : f 1 1 a = 0 := by rcases ha with rfl | rfl; exacts [a14 1, a15 1]
        rw [r0, zero_add] at T
        have r1 : f 3 2 a * f 5 1 3 = 0 := by
          rcases ha with rfl | rfl <;>
          · simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0,
              mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg,
              a1, a2, a4, a14, a15] at q1
            linarith
        have r2 : f 3 3 a * f 5 1 3 = 0 := by
          rcases ha with rfl | rfl <;>
          · simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0,
              mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg,
              a1, a2, a4, a14, a15] at q2
            linarith
        have r2' := (mul_eq_zero.1 r2).resolve_right a5
        have r3' : f 2 2 a = 0 := by linarith
        have r3 : f 1 2 a * f 5 1 3 = 0 := by
          rcases ha with rfl | rfl <;>
          · simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0,
              mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg,
              a1, a2, a4, a14, a15, r2', r3'] at q3
            linarith
        have ha' : (4 : Fin 6) ≤ a := by rcases ha with rfl | rfl <;> decide
        intro i
        rcases six i with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [fr.f0 _ _, (mul_eq_zero.1 r3).resolve_right a5, r3', (mul_eq_zero.1 r1).resolve_right a5,
          fr.z3 _ _ _ (by decide) (by decide) ha', fr.z3 _ _ _ (by decide) (by decide) ha']
      exact fr.L4 (fr.w' ⟨a14, a15, q 4 (by decide), q 5 (by decide), a1, a4⟩ (Or.inr (Or.inr (Or.inl a5))))
    refine key fr' ?_ ?_ (fun i => ?_) (fun i => ?_) ?_ ?_ <;> rw [rotf_giv e]
    · simp [mix, a1, a2]
    · simp [mix, a1, a2]
    · simp [mix, a14]
    · simp [mix, a15]
    · simp only [mix]; norm_num; linarith
    · simp only [mix]; norm_num
      intro h0; exact h3 (by linarith)
  · push Not at h
    have a5 := h.1
    have a4 : f 5 1 2 = 0 := by linarith [h.2]
    by_cases hb : f 4 0 1 ≠ 0 ∨ f 5 0 1 ≠ 0
    · obtain ⟨c, z, h1, h2, h3⟩ := ang _ _ hb
      have e : (4 : Fin 6) ≠ 5 := by decide
      have fr' := fr.giv e (by decide) (by decide) (by decide) h1
      refine fr'.C3 (fun i => ?_) (fun i => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [rotf_giv e]; simp [mix, a14, a15]
      · rw [rotf_giv e]; simp [mix, a14, a15]
      · rw [rotf_giv e]; simp [mix, a1, a4]
      · rw [rotf_giv e]; simp [mix, a2, a5]
      · rw [rotf_giv e]; simp [mix, a1, a4]
      · rw [rotf_giv e]; simp [mix, a2, a5]
      · by_contra hn
        push Not at hn
        obtain ⟨n1, n2⟩ := hn
        rw [rotf_giv e] at n1 n2
        have n1' : c * f 4 2 3 + z * f 5 2 3 = 0 := n1
        have n2' : -z * f 4 2 3 + c * f 5 2 3 = 0 := n2
        apply a3
        linear_combination c * n1' - z * n2' - f 4 2 3 * h1
      · rw [rotf_giv e]; simp only [mix]; norm_num
        intro h0; exact h3 (by linarith)
      · rw [rotf_giv e]; simp only [mix]; norm_num; linarith
    · -- `e_1` is central
      push Not at hb
      obtain ⟨b1, b2⟩ := hb
      refine fr.s.noP fr.hL (j := 1) (by decide) (fr.p 1 (by decide)) fun a b => ?_
      rcases six b with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases six a with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact fr.z1 _ _ _ (by decide) (by decide) (by decide)
          | (rw [an, neg_eq_zero]; assumption)
      · exact fr.an0 _ _
      · rcases six a with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact fr.z1 _ _ _ (by decide) (by decide) (by decide)
          | assumption
      · rcases six a with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact fr.z1 _ _ _ (by decide) (by decide) (by decide)
          | assumption
      · exact a14 a
      · exact a15 a

/-- `a⁴ ≠ 0`: rotate `a⁴` to `e_1`. -/
theorem C2' (fr : Fr f H F J Λ t) (h : f 4 1 2 ≠ 0 ∨ f 4 1 3 ≠ 0 ∨ f 4 2 3 ≠ 0) : False := by
  have an := fr.s.E.anti
  have key : ∀ {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F J : (q : ℕ) → Ten 6 q}, Fr f H F J Λ t →
      f 4 1 3 = 0 → (f 4 2 3 ≠ 0 ∨ f 4 1 2 ≠ 0) → False := by
    clear * -
    intro f H F J fr a2 h
    have an := fr.s.E.anti
    obtain ⟨c, z, h1, h2, h3⟩ := ang _ _ h
    have e : (1 : Fin 6) ≠ 3 := by decide
    have fr' := fr.giv e (by decide) (by decide) (by decide) h1
    refine fr'.C2 ?_ ?_ ?_ <;> rw [rotf_giv e] <;> simp only [mix] <;> norm_num
    · rw [an 4 3 2]; linarith
    · rw [an 4 3 1, a2, fr.an0, fr.an0]; ring
    · rw [an 4 2 1]
      intro h0; exact h3 (by linarith)
  obtain ⟨c, z, h1, h2⟩ := ang' (f 4 1 2) (f 4 1 3)
  have e : (2 : Fin 6) ≠ 3 := by decide
  have fr' := fr.giv e (by decide) (by decide) (by decide) h1
  refine key fr' ?_ ?_
  · rw [rotf_giv e]; simp only [mix]; norm_num; linarith
  · by_contra hn
    push Not at hn
    obtain ⟨n1, n2⟩ := hn
    rw [rotf_giv e] at n1 n2
    have n1' : c * (-z * f 4 2 2 + c * f 4 2 3) + z * (-z * f 4 3 2 + c * f 4 3 3) = 0 := n1
    have n2 : c * f 4 1 2 + z * f 4 1 3 = 0 := n2
    rw [an 4 3 2, fr.an0, fr.an0] at n1'
    have g3 : f 4 2 3 = 0 := by linear_combination n1' - f 4 2 3 * h1
    have g1 : f 4 1 2 = 0 := by linear_combination c * n2 - z * h2 - f 4 1 2 * h1
    have g2 : f 4 1 3 = 0 := by linear_combination z * n2 + c * h2 - f 4 1 3 * h1
    rcases h with h | h | h
    exacts [h g1, h g2, h g3]

theorem false (fr : Fr f H F J Λ t) : False := by
  by_cases h : f 4 1 2 ≠ 0 ∨ f 4 1 3 ≠ 0 ∨ f 4 2 3 ≠ 0
  · exact fr.C2' h
  by_cases h' : f 5 1 2 ≠ 0 ∨ f 5 1 3 ≠ 0 ∨ f 5 2 3 ≠ 0
  · have e : (4 : Fin 6) ≠ 5 := by decide
    have fr' := fr.giv (c := 0) (z := 1) e (by decide) (by decide) (by decide) (by norm_num)
    refine fr'.C2' ?_
    have g : ∀ x y : Fin 6, x < 4 → y < 4 → rotf (QGdS.giv 4 5 0 1) f 4 x y = f 5 x y := by
      intro x y hx hy
      have x4 : x ≠ 4 := hx.ne
      have y4 : y ≠ 4 := hy.ne
      have x5 : x ≠ 5 := (hx.trans (by decide)).ne
      have y5 : y ≠ 5 := (hy.trans (by decide)).ne
      rw [rotf_giv e]; unfold mix
      simp [x4, y4, x5, y5]
    rw [g 1 2 (by decide) (by decide), g 1 3 (by decide) (by decide), g 2 3 (by decide) (by decide)]
    exact h'
  · push Not at h h'
    exact fr.C1 h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2

end Fr

/-- No solution of the O5 system with `Λ > 0`. -/
theorem Sys5.false (s : Sys5 {4, 5} f H F J Λ t) (hL : 0 < Λ) : False := by
  have k4 : ∀ {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F J : (q : ℕ) → Ten 6 q},
      Sys5 {4, 5} f H F J Λ t → F 1 ![4] = 0 ∧ F 1 ![5] = 0 := fun s =>
    ⟨s.p1 _ (by decide), s.p1 _ (by decide)⟩
  have step3 : ∀ {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F J : (q : ℕ) → Ten 6 q},
      Sys5 {4, 5} f H F J Λ t → F 1 ![2] = 0 → F 1 ![3] = 0 → False := by
    intro f H F J s h2 h3
    obtain ⟨c, z, h, h'⟩ := ang' (F 1 ![0]) (F 1 ![1])
    have e : (0 : Fin 6) ≠ 1 := by decide
    have s' := s.giv e (by decide) h
    refine Fr.false ⟨s', hL, fun j hj => ?_⟩
    show rot (QGdS.giv 0 1 c z) (F 1) ![j] = 0
    rw [rot1_giv e]
    rcases six j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hj
    · simp only [mix]; norm_num; linarith
    · simp [mix, h2]
    · simp [mix, h3]
    · simp [mix, (k4 s).1]
    · simp [mix, (k4 s).2]
  have step2 : ∀ {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F J : (q : ℕ) → Ten 6 q},
      Sys5 {4, 5} f H F J Λ t → F 1 ![3] = 0 → False := by
    intro f H F J s h3
    obtain ⟨c, z, h, h'⟩ := ang' (F 1 ![0]) (F 1 ![2])
    have e : (0 : Fin 6) ≠ 2 := by decide
    refine step3 (s.giv e (by decide) h) ?_ ?_
    · show rot (QGdS.giv 0 2 c z) (F 1) ![2] = 0
      rw [rot1_giv e]; simp only [mix]; norm_num; linarith
    · show rot (QGdS.giv 0 2 c z) (F 1) ![3] = 0
      rw [rot1_giv e]; simp [mix, h3]
  obtain ⟨c, z, h, h'⟩ := ang' (F 1 ![0]) (F 1 ![3])
  have e : (0 : Fin 6) ≠ 3 := by decide
  refine step2 (s.giv e (by decide) h) ?_
  show rot (QGdS.giv 0 3 c z) (F 1) ![3] = 0
  rw [rot1_giv e]; simp only [mix]; norm_num; linarith

/-! ## From a solution to the O5 system -/

theorem perpVol_leg (I : Finset (Fin 6)) (k : ℕ) {v : Fin k → Fin 6} (h : ∃ i, v i ∈ I) : perpVol I k v = 0 := by
  obtain ⟨j, hj⟩ := h
  unfold perpVol
  split_ifs with hc
  · refine Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_
    rw [Matrix.of_apply, if_neg]
    intro he
    have := (Iᶜ).orderEmbOfFin_mem hc i
    rw [he] at this
    exact (mem_compl.1 this) hj
  · rfl

/-- **Theorem 1, `p = 5`.** Type II supergravity on a six-dimensional group manifold with constant
fluxes and smeared sources that form one set of O5-planes and D5-branes (along the two internal
directions in `I`): there is no solution with `d = 4` and `Λ > 0`. -/
theorem no_deSitter_O5 {D : Config 6} (hD : D.IsSolution) {I : Finset (Fin 6)} (hI : I.card = 2)
    (h : ∀ J, J ≠ I → D.t J = 0) : ¬ 0 < D.Λ := by
  intro hL
  have hc : (Iᶜ).card = 4 := by rw [card_compl, hI]; simp
  have T : ∑ K, D.t K = D.t I := sum_eq_single _ (fun K _ hK => h K hK) (by simp)
  have hF : 0 ≤ D.F2 := sum_nonneg fun q _ => nsq_nonneg _
  have h1 := hD.L1
  rw [T] at h1
  have ht : 0 < D.t I := by linarith
  have hO : D.O I := by by_contra h'; linarith [hD.dbrane _ h']
  have hB : ∀ q, Even q → D.F q = 0 := by
    rcases hD.type with hA | hB
    · have := hD.toCore.iia_t (by norm_num) hA I (by omega) (by omega)
      linarith
    · exact hB
  have sr : ∀ (k : ℕ) (v : Fin k → Fin 6), D.src k v = D.ε I * D.t I * perpVol I k v := by
    intro k v
    show ∑ K, D.ε K * D.t K * perpVol K k v = _
    exact sum_eq_single I (fun K _ hK => by rw [h K hK]; ring) (by simp)
  have s : Sys5 I D.f D.H D.F D.src D.Λ (D.t I) := by
    refine ⟨?_, ?_, ?_, ?_, hD.projf _ hO, hD.toCore.parH hO,
      hD.toCore.parF hO hc 1 1 1 2 (by norm_num) (by norm_num),
      hD.toCore.parF hO hc 3 0 0 2 (by norm_num) (by norm_num),
      hD.toCore.parF hO hc 5 1 (-1) 1 (by norm_num) (by norm_num), hB⟩
    · have e := hD.eqs
      have U : ∑ K, (6 - ((Kᶜ).card : ℝ)) * D.t K = 2 * D.t I := by
        rw [sum_eq_single I (fun K _ hK => by rw [h K hK, mul_zero]) (by simp), hc]; norm_num
      rw [T, U] at e
      convert e using 1
      funext x y
      have S : ∑ K, (if x ∈ K then D.t K else 0) = if x ∈ I then D.t I else 0 :=
        sum_eq_single I (fun K _ hK => by rw [h K hK, ite_self]) (by simp)
      rw [S]
    · intro v; rw [sr]; unfold perpVol; rw [dif_neg (by omega), mul_zero]
    · intro v hv; rw [sr, perpVol_leg I 4 hv, mul_zero]
    · have e0 : D.src 4 = fun v => (D.ε I * D.t I) * perpVol I 4 v := funext fun v => sr 4 v
      have e1 : nsq (D.src 4) = (D.ε I * D.t I) * ((D.ε I * D.t I) * nsq (perpVol I 4)) := by
        rw [e0]; unfold nsq; rw [ip_smul_l, ip_smul_r]
      rw [e1, Torus.nsq_pv hc]
      linear_combination D.t I ^ 2 * hD.sign I
  -- a frame with the planes along `e_4, e_5`
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hI
  obtain ⟨R, hR, hk⟩ := exists_orth ({4, 5} : Finset (Fin 6))
    (fun a b => if a = 4 then (if b = i then (1 : ℝ) else 0) else (if b = j then 1 else 0))
    (by
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hij, hij.symm])
  have r4 : ∀ b, R 4 b = if b = i then 1 else 0 := fun b => by rw [hk 4 (by simp)]; simp
  have r5 : ∀ b, R 5 b = if b = j then 1 else 0 := fun b => by rw [hk 5 (by simp)]; simp
  refine Sys5.false (s.rotate hR (I' := {4, 5}) fun a b => ?_) hL
  by_cases a4 : a = 4
  · rw [a4, r4]
    by_cases hb : b = i
    · left; simp [hb]
    · right; rw [if_neg hb]
  by_cases a5 : a = 5
  · rw [a5, r5]
    by_cases hb : b = j
    · left; simp [hb]
    · right; rw [if_neg hb]
  by_cases bi : b = i
  · right
    have := hR.row a 4
    rw [if_neg a4] at this
    simp only [r4, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at this
    rw [bi]; exact this
  by_cases bj : b = j
  · right
    have := hR.row a 5
    rw [if_neg a5] at this
    simp only [r5, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at this
    rw [bj]; exact this
  left; simp [a4, a5, bi, bj]

end QGdS
#print axioms QGdS.no_deSitter_O5
