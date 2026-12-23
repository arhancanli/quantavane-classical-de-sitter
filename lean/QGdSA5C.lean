import QGdSA5B

/-! # Type IIA, `d = 5`, one set of O6-planes: no solution (Section 8, case (i)) -/

namespace QGdS
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

variable {ι : Type*} [Fintype ι] {f : Fin 5 → Fin 5 → Fin 5 → ℝ} {H : Ten 5 3} {F : (q : ℕ) → Ten 5 q}
  {J : (q : ℕ) → Ten 5 q} {Λ tO : ℝ} {t : ι → ℝ} {v : ι → Ten 5 3} {w : Ten 5 3}

namespace SysA
variable (s : SysA {3, 4} f H F J Λ tO t v w)
include s

/-- The normal form of the algebra: `[e_3, e_4] = q e_3`, `a⁴ = β e_2`, `a³ = -α e_1 + γ e_2`. -/
theorem alg (h1 : f 3 1 2 = 0) (h2 : f 4 0 2 = 0) (h3 : f 4 1 2 = 0) (h4 : f 4 3 4 = 0)
    (hb : f 4 0 1 ≠ 0) (ha : f 3 0 2 ≠ 0) :
    (f 0 0 3 = 0 ∧ f 1 1 3 = 0 ∧ f 2 2 3 = 0 ∧ f 0 1 3 = 0 ∧ f 0 1 4 = 0 ∧ f 0 2 3 = 0 ∧ f 0 2 4 = 0 ∧
      f 1 2 3 = 0 ∧ f 1 2 4 = 0) ∧ f 0 0 4 = 2 * f 3 3 4 ∧ f 1 1 4 = -2 * f 3 3 4 ∧ f 2 2 4 = -f 3 3 4 ∧
      f 2 1 3 * f 3 0 2 = -(f 3 3 4 * f 4 0 1) ∧ f 2 1 4 * f 3 0 2 = f 3 0 1 * f 3 3 4 ∧
      f 1 0 3 * f 3 3 4 = 0 := by
  have J := s.B.E.jac
  have j1 := J 4 0 2 3; have j2 := J 4 0 2 4; have j3 := J 4 1 2 3; have j4 := J 4 1 2 4
  have j5 := J 4 0 1 3; have j6 := J 4 0 1 4; have u3 := s.B.E.unim 3; have u4 := s.B.E.unim 4
  simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3, h1, h2, h3, h4,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]
    at j1 j2 j3 j4 j5 j6 u3 u4
  have a1 : f 1 2 3 = 0 := (mul_eq_zero.1 (by linarith : f 1 2 3 * f 4 0 1 = 0)).resolve_right hb
  have a2 : f 1 2 4 = 0 := (mul_eq_zero.1 (by linarith : f 1 2 4 * f 4 0 1 = 0)).resolve_right hb
  have a3 : f 0 2 3 = 0 := (mul_eq_zero.1 (by linarith : f 0 2 3 * f 4 0 1 = 0)).resolve_right hb
  have a4 : f 0 2 4 = 0 := (mul_eq_zero.1 (by linarith : f 0 2 4 * f 4 0 1 = 0)).resolve_right hb
  have a5 : f 0 0 3 + f 1 1 3 = 0 :=
    (mul_eq_zero.1 (by linarith : (f 0 0 3 + f 1 1 3) * f 4 0 1 = 0)).resolve_right hb
  have a6 : f 0 0 4 + f 1 1 4 = 0 :=
    (mul_eq_zero.1 (by linarith : (f 0 0 4 + f 1 1 4) * f 4 0 1 = 0)).resolve_right hb
  have a7 : f 2 2 3 = 0 := by linarith
  have a8 : f 2 2 4 = -f 3 3 4 := by linarith
  have j7 := J 3 1 2 3; have j8 := J 3 1 2 4; have j9 := J 1 0 1 2; have j10 := J 3 0 2 4
  simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3, h1, h2, h3, h4,
    a1, a2, a3, a4, a7, a8,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg] at j7 j8 j9 j10
  have b1 : f 0 1 3 = 0 := (mul_eq_zero.1 (by linarith : f 0 1 3 * f 3 0 2 = 0)).resolve_right ha
  have b2 : f 0 1 4 = 0 := (mul_eq_zero.1 (by linarith : f 0 1 4 * f 3 0 2 = 0)).resolve_right ha
  have b3 : f 1 1 3 = 0 := (mul_eq_zero.1 (by linarith : f 1 1 3 * f 3 0 2 = 0)).resolve_right ha
  have b4 : f 0 0 3 = 0 := by linarith
  have b5 : f 0 0 4 = 2 * f 3 3 4 := by
    have := (mul_eq_zero.1 (by linarith : (f 0 0 4 - 2 * f 3 3 4) * f 3 0 2 = 0)).resolve_right ha
    linarith
  have b6 : f 1 1 4 = -2 * f 3 3 4 := by linarith
  have j11 := J 3 0 1 3; have j12 := J 3 0 1 4; have j13 := J 1 0 3 4
  simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3, h1, h2, h3, h4,
    a1, a2, a3, a4, a7, a8, b1, b2, b3, b4, b5, b6,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg] at j11 j12 j13
  exact ⟨⟨b4, b3, a7, b1, b2, a3, a4, a1, a2⟩, b5, b6, a8, by linarith, by linarith, by linarith⟩

theorem fin (hL : 0 < Λ) (h1 : f 3 1 2 = 0) (h2 : f 4 0 2 = 0) (h3 : f 4 1 2 = 0) (h4 : f 4 3 4 = 0)
    (hb : f 4 0 1 ≠ 0) (ha : f 3 0 2 ≠ 0) : False := by
  have an := s.B.E.anti
  obtain ⟨⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩, n10, n11, n12, m1, m2, m3⟩ := s.alg h1 h2 h3 h4 hb ha
  have ws1 : ∀ a b c, b < a → w ![a, b, c] = -w ![b, a, c] := fun a b c _ => s.aw.s3a a b c
  have ws2 : ∀ a b c, c < b → w ![a, b, c] = -w ![a, c, b] := fun a b c _ => s.aw.s3b a b c
  have ws3 : ∀ a c, w ![a, a, c] = 0 := fun a c => s.aw.eq_zero (i := 0) (j := 1) (by decide) rfl
  have ws4 : ∀ a c, w ![a, c, c] = 0 := fun a c => s.aw.eq_zero (i := 1) (j := 2) (by decide) rfl
  -- the other currents: `d_α ⊥ e_2`
  have D2 : ∀ α, t α ≠ 0 → v α ![2, 3, 4] = 0 := by
    intro α h
    obtain ⟨r, hr⟩ := s.C α
    have q := hr ![0, 1, 2, 3]
    rw [dext_three an (s.av α), dext_three an s.aw] at q
    simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3, h1, h2, h3, h4,
      s.vs1 (α := α), s.vs2 (α := α), s.vz1 (α := α), s.vz2 (α := α), s.vz3 h, ws1, ws2, ws3, ws4, s.wz, n1, n2, n3,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg] at q
    exact (mul_eq_zero.1 (by linarith : (t α * f 4 0 1) * v α ![2, 3, 4] = 0)).resolve_left
      (mul_ne_zero h hb)
  have E2 : ∀ α, t α * cip (v α) (v α) 2 2 = 0 := by
    intro α
    by_cases h : t α = 0
    · rw [h, zero_mul]
    · rw [s.v22 h, D2 α h]; ring
  have d1 := s.B.E.dH ![0, 1, 2, 3]
  rw [dext_three an s.B.E.altH] at d1
  simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3, h1, h2, h3, h4,
    s.Hs1, s.Hs2, s.Hz1, s.Hz2, s.Hz3, n1, n2, n3,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg] at d1
  have k2 : H ![2, 3, 4] = 0 :=
    (mul_eq_zero.1 (by linarith : H ![2, 3, 4] * f 4 0 1 = 0)).resolve_right hb
  obtain ⟨t1, t2⟩ := s.B.traces
  rw [nsq0 (F 0) ![]] at t1 t2
  obtain ⟨nH, c0, c2, c3⟩ := s.Hc
  obtain ⟨nP, p2, p3⟩ := s.Pc
  have e2 := s.einP (x := 2) (by decide) E2
  have e3 := s.einI (y := 3) (by decide)
  by_cases hq : f 3 3 4 = 0
  · -- `q = 0`: the trace over the abelian ideal
    have g1 : f 2 1 3 = 0 := (mul_eq_zero.1 (by rw [m1, hq]; ring : f 2 1 3 * f 3 0 2 = 0)).resolve_right ha
    have g2 : f 2 1 4 = 0 := (mul_eq_zero.1 (by rw [m2, hq]; ring : f 2 1 4 * f 3 0 2 = 0)).resolve_right ha
    rw [hq] at n10 n11 n12
    have g3 : f 0 0 4 = 0 := by linarith
    have g4 : f 1 1 4 = 0 := by linarith
    have g5 : f 2 2 4 = 0 := by linarith
    have E1 : ∀ α, t α * cip (v α) (v α) 1 1 = 0 := by
      intro α
      by_cases h : t α = 0
      · rw [h, zero_mul]
      obtain ⟨r, hr⟩ := s.C α
      have q := hr ![0, 1, 2, 4]
      rw [dext_three an (s.av α), dext_three an s.aw] at q
      simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3, h1, h2, h3, h4, hq,
        s.vs1 (α := α), s.vs2 (α := α), s.vz1 (α := α), s.vz2 (α := α), s.vz3 h, ws1, ws2, ws3, ws4, s.wz, g3, g4, g5,
        D2 α h,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg] at q
      have : v α ![1, 3, 4] = 0 :=
        (mul_eq_zero.1 (by linarith : (t α * f 3 0 2) * v α ![1, 3, 4] = 0)).resolve_left (mul_ne_zero h ha)
      rw [s.v11 h, this]; ring
    have d2 := s.B.E.dH ![0, 1, 2, 4]
    rw [dext_three an s.B.E.altH] at d2
    simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3, h1, h2, h3, h4,
      s.Hs1, s.Hs2, s.Hz1, s.Hz2, s.Hz3, g3, g4, g5, hq, k2,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg] at d2
    have k1 : H ![1, 3, 4] = 0 :=
      (mul_eq_zero.1 (by linarith : H ![1, 3, 4] * f 3 0 2 = 0)).resolve_right ha
    have e1 := s.einP (x := 1) (by decide) E1
    have e4 := s.einI (y := 4) (by decide)
    have tr : ric f 1 1 + ric f 2 2 + ric f 3 3 + ric f 4 4 = 0 := by
      unfold ric
      simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3, h1, h2, h3, h4, hq,
        n1, n2, n3, n4, n5, n6, n7, n8, n9, g1, g2, g3, g4, g5,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]
      ring
    have a1 := sum_cip H; have a2 := sum_cip (F 2); have a3 := sum_cip (F 4)
    rw [Fin.sum_univ_five] at a1 a2 a3
    push_cast at a1 a2 a3
    have b2 := cip_self_nonneg (F 2) 0; have b3 := cip_self_nonneg (F 4) 0
    have b4 := s.G33 (y := 3) (by decide); have b5 := s.G33 (y := 4) (by decide)
    rw [k1, k2] at nH
    linarith
  · -- `q ≠ 0`: the pair `e_2, e_3`
    have g1 : f 1 0 3 = 0 := (mul_eq_zero.1 m3).resolve_right hq
    have r2 : ric f 2 2 = 1 / 2 * (f 2 0 3 ^ 2 + f 2 0 4 ^ 2 + f 2 1 3 ^ 2 + f 2 1 4 ^ 2 - f 3 0 2 ^ 2) := by
      unfold ric
      simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3, h1, h2, h3, h4,
        n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, g1,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]
      ring
    have r3 : ric f 3 3 = 1 / 2 * (f 3 0 1 ^ 2 + f 3 0 2 ^ 2 - f 2 0 3 ^ 2 - f 2 1 3 ^ 2) := by
      unfold ric
      simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3, h1, h2, h3, h4,
        n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, g1,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]
      ring
    obtain ⟨P, aP, nG, P1, P2, P3⟩ := s.Psi
    have Q1 : ∀ a b, b < a → P ![a, b] = -P ![b, a] := fun a b _ => aP.two a b
    have Q2 : ∀ a, P ![a, a] = 0 := fun a => aP.eq_zero (i := 0) (j := 1) (by decide) rfl
    have i1 : ip (F 2) (i2 (F 4) 2 3) = F 2 ![0, 4] * P ![0, 2] + F 2 ![1, 4] * P ![1, 2] := by
      have g : ∀ a b, i2 (F 4) 2 3 ![a, b] = F 4 ![2, 3, a, b] := fun _ _ => rfl
      rw [ip2]
      simp only [g]
      simp (disch := decide) only [Fin.sum_univ_five, s.Ps, s.Pz1, s.Pz2, P1, P2, P3, Q1, Q2,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]
      ring
    have K := s.B.KB 2 3
    rw [i2_swap (s.B.E.altF 4) 3 2, ip_smul_r, i1] at K
    simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3, h1, h2, h3, h4,
      s.Hs1, s.Hs2, s.Hz1, s.Hz2, s.Hz3, s.Ps, k2, n1, n2, n3, n4, n5, n6, n7, n8, n9, g1,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg] at K
    have cG := cip_le (s.B.E.altF 4) 2
    have cP : P ![0, 2] ^ 2 + P ![1, 2] ^ 2 ≤ nsq (F 4) := by
      rw [nG]
      refine le_trans ?_ (cip_le aP 2)
      rw [cip2, Fin.sum_univ_five, Q1 2 0 (by decide), Q1 2 1 (by decide)]
      nlinarith [mul_self_nonneg (P ![2, 2]), mul_self_nonneg (P ![2, 3]), mul_self_nonneg (P ![2, 4])]
    rw [r2, c2, p2] at e2; rw [r3, c3, p3] at e3
    rw [k2] at nH e2 e3
    have hU : 6 * Λ + (0 + f 3 0 1 ^ 2 + f 2 0 4 ^ 2 + f 2 1 4 ^ 2 + F 2 ![0, 4] ^ 2 + F 2 ![1, 4] ^ 2)
        ≤ F 2 ![2, 3] ^ 2 := by linarith
    have hW : 6 * Λ + (0 + (-H ![0, 1, 2]) ^ 2 + (-H ![0, 3, 4]) ^ 2 + (-H ![1, 3, 4]) ^ 2 + (-P ![0, 2]) ^ 2
        + (-P ![1, 2]) ^ 2) ≤ F 0 ![] ^ 2 := by linarith
    have hUW : F 2 ![2, 3] * F 0 ![] = 0 + f 3 0 1 * -H ![0, 1, 2] + f 2 0 4 * -H ![0, 3, 4]
        + f 2 1 4 * -H ![1, 3, 4] + F 2 ![0, 4] * -P ![0, 2] + F 2 ![1, 4] * -P ![1, 2] := by linarith
    have cs := cs1 (x := F 2 ![1, 4]) (y := -P ![1, 2]) (by positivity) (by positivity)
      (cs1 (x := F 2 ![0, 4]) (y := -P ![0, 2]) (by positivity) (by positivity)
      (cs1 (x := f 2 1 4) (y := -H ![1, 3, 4]) (by positivity) (by positivity)
      (cs1 (x := f 2 0 4) (y := -H ![0, 3, 4]) (by positivity) (by positivity)
      (cs1 (x := f 3 0 1) (y := -H ![0, 1, 2]) (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
        (show (0 : ℝ) ^ 2 ≤ 0 * 0 by norm_num)))))
    rw [← hUW] at cs
    exact cs_end hL (by positivity) (by positivity) hU hW cs

/-! ## Rotations to the normal form -/

theorem N3 (hL : 0 < Λ) (h4 : f 4 3 4 = 0) (h2 : f 4 0 2 = 0) (h3 : f 4 1 2 = 0) : False := by
  have an := s.B.E.anti
  have hb : f 4 0 1 ≠ 0 := fun hb => s.noA4 hL hb h2 h3
  by_cases h : f 3 0 2 ≠ 0 ∨ f 3 1 2 ≠ 0
  · obtain ⟨c, z, h0, h', h''⟩ := ang _ _ h
    have e : (0 : Fin 5) ≠ 1 := by decide
    refine (s.gv e (by decide) h0).fin hL ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [rotf_gv e]
    · exact h'
    · show c * f 4 0 2 + z * f 4 1 2 = 0
      rw [h2, h3]; ring
    · show -z * f 4 0 2 + c * f 4 1 2 = 0
      rw [h2, h3]; ring
    · exact h4
    · show c * (-z * f 4 0 0 + c * f 4 0 1) + z * (-z * f 4 1 0 + c * f 4 1 1) ≠ 0
      rw [s.an0, s.an0, an 4 1 0]
      intro h; apply hb; linear_combination h - f 4 0 1 * h0
    · exact h''
  · push Not at h
    obtain ⟨g1, g2⟩ := h
    obtain ⟨c, z, h0, h'⟩ := ang' (f 3 0 1) (f 4 0 1)
    have e : (3 : Fin 5) ≠ 4 := by decide
    refine (s.gv e (by decide) h0).noA4 hL ?_ ?_ ?_ <;> rw [rotf_gv e]
    · exact h'
    · show -z * f 3 0 2 + c * f 4 0 2 = 0
      rw [h2, g1]; ring
    · show -z * f 3 1 2 + c * f 4 1 2 = 0
      rw [h3, g2]; ring

theorem N2 (hL : 0 < Λ) (h4 : f 4 3 4 = 0) (h2 : f 4 0 2 = 0) : False := by
  have an := s.B.E.anti
  obtain ⟨c, z, h0, h'⟩ := ang' (f 4 0 1) (-f 4 1 2)
  have e : (0 : Fin 5) ≠ 2 := by decide
  refine (s.gv e (by decide) h0).N3 hL ?_ ?_ ?_ <;> rw [rotf_gv e]
  · exact h4
  · show c * (-z * f 4 0 0 + c * f 4 0 2) + z * (-z * f 4 2 0 + c * f 4 2 2) = 0
    rw [s.an0, s.an0, an 4 2 0, h2]; ring
  · show -z * f 4 1 0 + c * f 4 1 2 = 0
    rw [an 4 1 0]; linarith

theorem N1 (hL : 0 < Λ) (h4 : f 4 3 4 = 0) : False := by
  obtain ⟨c, z, h0, h'⟩ := ang' (f 4 0 1) (f 4 0 2)
  have e : (1 : Fin 5) ≠ 2 := by decide
  refine (s.gv e (by decide) h0).N2 hL ?_ ?_ <;> rw [rotf_gv e]
  · exact h4
  · exact h'

/-- **Case (i)**: no solution with `Λ > 0`. -/
theorem false (hL : 0 < Λ) : False := by
  have an := s.B.E.anti
  obtain ⟨c, z, h0, h'⟩ := ang' (f 3 3 4) (f 4 3 4)
  have e : (3 : Fin 5) ≠ 4 := by decide
  refine (s.gv e (by decide) h0).N1 hL ?_
  rw [rotf_gv e]
  show -z * (c * (-z * f 3 3 3 + c * f 3 3 4) + z * (-z * f 3 4 3 + c * f 3 4 4))
    + c * (c * (-z * f 4 3 3 + c * f 4 3 4) + z * (-z * f 4 4 3 + c * f 4 4 4)) = 0
  rw [s.an0, s.an0, s.an0, s.an0, an 3 4 3, an 4 4 3]
  linear_combination (c ^ 2 + z ^ 2) * h'

end SysA
end QGdS
#print axioms QGdS.SysA.false
