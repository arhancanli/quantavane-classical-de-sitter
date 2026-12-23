import QGdSO5A
import QGdSDualE

/-! # One set of O5-planes in the frame `e_0 = φ/|φ|`, planes along `e_4, e_5`: components, Lemmas 7 and 8 -/

namespace QGdS
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The O5 system in a frame in which `F₁` has only the component along `e_0`. -/
structure Fr (f : Fin 6 → Fin 6 → Fin 6 → ℝ) (H : Ten 6 3) (F : (q : ℕ) → Ten 6 q)
    (J : (q : ℕ) → Ten 6 q) (Λ t : ℝ) : Prop where
  s : Sys5 {4, 5} f H F J Λ t
  hL : 0 < Λ
  p : ∀ j, j ≠ 0 → F 1 ![j] = 0

variable {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F : (q : ℕ) → Ten 6 q}
  {J : (q : ℕ) → Ten 6 q} {Λ t : ℝ}

theorem cs1 {a P Q x y : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : a ^ 2 ≤ P * Q) :
    (a + x * y) ^ 2 ≤ (P + x ^ 2) * (Q + y ^ 2) := by
  have h1 : (2 * (a * (x * y))) ^ 2 ≤ (P * y ^ 2 + Q * x ^ 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h (sq_nonneg (x * y))
    nlinarith [sq_nonneg (P * y ^ 2 - Q * x ^ 2)]
  have h2 := (abs_le.1 (abs_le_of_sq_le_sq h1 (by positivity))).2
  nlinarith

/-- `W'` = span of `e_1, e_2` is killed by `N_a` and is isotropic for `A^a`. -/
structure W12 (f : Fin 6 → Fin 6 → Fin 6 → ℝ) : Prop where
  a14 : ∀ i, f i 1 4 = 0
  a15 : ∀ i, f i 1 5 = 0
  a24 : ∀ i, f i 2 4 = 0
  a25 : ∀ i, f i 2 5 = 0
  a4 : f 4 1 2 = 0
  a5 : f 5 1 2 = 0

/-- The hypotheses of Lemma 8, `n = e_3`. -/
structure W12' (f : Fin 6 → Fin 6 → Fin 6 → ℝ) : Prop extends W12 f where
  b34 : f 3 3 4 = 0
  b35 : f 3 3 5 = 0
  b04 : f 3 0 4 = 0
  b05 : f 3 0 5 = 0

theorem Sys5.F5nc4 (s : Sys5 {4, 5} f H F J Λ t) (v) (h : ∀ i, v i ≠ 4) : F 5 v = 0 := by
  by_contra h0
  have hi := (s.E.altF 5).inj h0
  refine h0 (s.p5 v ?_)
  have hs : univ.image v ⊆ ({4} : Finset (Fin 6))ᶜ := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.1 hy
    simpa using h i
  have he : univ.image v = ({4} : Finset (Fin 6))ᶜ := by
    refine eq_of_subset_of_card_le hs ?_
    rw [card_image_of_injective _ hi, card_compl, card_univ, Fintype.card_fin, Fintype.card_fin]; simp
  have hl : legs {4, 5} v = ∑ y ∈ univ.image v, if y ∈ ({4, 5} : Finset (Fin 6)) then 0 else 1 := by
    rw [sum_image (fun a _ b _ hab => hi hab)]; rfl
  rw [hl, he]; decide

namespace Fr
variable (fr : Fr f H F J Λ t)
include fr

theorem ht : 0 < t := by
  have := fr.s.traces.1; have := fr.hL
  linarith [nsq_nonneg H, nsq_nonneg (F 3), nsq_nonneg (F 5)]

/-! ## Zero components -/
theorem an0 (a b) : f a b b = 0 := by linarith [fr.s.E.anti a b b]
theorem ans (a b c) (_ : c < b) : f a b c = -f a c b := fr.s.E.anti a b c
theorem z1 (a b c) (ha : a < 4) (hb : b < 4) (hc : c < 4) : f a b c = 0 :=
  fr.s.pf a b c (by revert ha hb hc; clear * -; revert a b c; decide)
theorem z2 (a b c) (ha : a < 4) (hb : 4 ≤ b) (hc : 4 ≤ c) : f a b c = 0 :=
  fr.s.pf a b c (by revert ha hb hc; clear * -; revert a b c; decide)
theorem z3 (a b c) (ha : 4 ≤ a) (hb : b < 4) (hc : 4 ≤ c) : f a b c = 0 :=
  fr.s.pf a b c (by revert ha hb hc; clear * -; revert a b c; decide)
theorem zab (a b c) (ha : 4 ≤ a) (hb : 4 ≤ b) (hc : 4 ≤ c) : f a b c = 0 := by
  obtain ⟨h4, h5⟩ := fr.s.ab45 fr.ht.ne'
  have e : ∀ x : Fin 6, 4 ≤ x → x = 4 ∨ x = 5 := by decide
  rcases e a ha with rfl | rfl <;> rcases e b hb with rfl | rfl <;> rcases e c hc with rfl | rfl <;>
    first | exact fr.an0 _ _ | assumption | (rw [fr.s.E.anti]; simp [h4, h5])
theorem f1sq : F 1 ![0] ^ 2 = 4 * Λ + nsq H + nsq (F 5) := by
  rw [← fr.s.traces.2, nsq1, Fin.sum_univ_six, fr.p 1 (by decide), fr.p 2 (by decide), fr.p 3 (by decide),
    fr.p 4 (by decide), fr.p 5 (by decide)]; ring
theorem f10 : F 1 ![0] ≠ 0 := by
  intro h; have := fr.f1sq; rw [h] at this
  linarith [nsq_nonneg H, nsq_nonneg (F 5), fr.hL]
theorem f0 (j a) : f 0 j a = 0 := by
  have h := fr.s.d1 j a
  rw [Fin.sum_univ_six, fr.p 1 (by decide), fr.p 2 (by decide), fr.p 3 (by decide),
    fr.p 4 (by decide), fr.p 5 (by decide)] at h
  exact (mul_eq_zero.1 (by linarith : f 0 j a * F 1 ![0] = 0)).resolve_right fr.f10
theorem Hs1 (a b c) (_ : b < a) : H ![a, b, c] = -H ![b, a, c] := fr.s.E.altH.s3a a b c
theorem Hs2 (a b c) (_ : c < b) : H ![a, b, c] = -H ![a, c, b] := fr.s.E.altH.s3b a b c
theorem Hz1 (a c) : H ![a, a, c] = 0 := fr.s.E.altH.eq_zero (i := 0) (j := 1) (by decide) rfl
theorem Hz2 (a c) : H ![a, c, c] = 0 := fr.s.E.altH.eq_zero (i := 1) (j := 2) (by decide) rfl
theorem Hz3 (a b c) (ha : a < 4) (hb : b < 4) (hc : 4 ≤ c) : H ![a, b, c] = 0 :=
  fr.s.pH _ (by revert ha hb hc; clear * -; revert a b c; decide)
theorem Ws1 (a b c) (_ : b < a) : F 3 ![a, b, c] = -F 3 ![b, a, c] := (fr.s.E.altF 3).s3a a b c
theorem Ws2 (a b c) (_ : c < b) : F 3 ![a, b, c] = -F 3 ![a, c, b] := (fr.s.E.altF 3).s3b a b c
theorem Wz1 (a c) : F 3 ![a, a, c] = 0 := (fr.s.E.altF 3).eq_zero (i := 0) (j := 1) (by decide) rfl
theorem Wz2 (a c) : F 3 ![a, c, c] = 0 := (fr.s.E.altF 3).eq_zero (i := 1) (j := 2) (by decide) rfl
theorem Wz3 (a b c) (ha : a < 4) (hb : b < 4) (hc : c < 4) : F 3 ![a, b, c] = 0 :=
  fr.s.p3 _ (by revert ha hb hc; clear * -; revert a b c; decide)
theorem Wz4 (a b c) (ha : a < 4) (hb : 4 ≤ b) (hc : 4 ≤ c) : F 3 ![a, b, c] = 0 :=
  fr.s.p3 _ (by revert ha hb hc; clear * -; revert a b c; decide)
theorem tr (x : Fin 6) (hx : x ∈ ({4, 5} : Finset (Fin 6))) : f 1 1 x + f 2 2 x + f 3 3 x = 0 := by
  have := fr.s.tr4 fr.ht.ne' hx; rw [fr.f0] at this; linarith

/-! ## Norms in components -/
theorem Hc : nsq H = H ![0, 1, 2] ^ 2 + H ![0, 1, 3] ^ 2 + H ![0, 2, 3] ^ 2 + H ![1, 2, 3] ^ 2
      + H ![0, 4, 5] ^ 2 + H ![1, 4, 5] ^ 2 + H ![2, 4, 5] ^ 2 + H ![3, 4, 5] ^ 2 ∧
    cip H H 1 1 = H ![0, 1, 2] ^ 2 + H ![0, 1, 3] ^ 2 + H ![1, 2, 3] ^ 2 + H ![1, 4, 5] ^ 2 ∧
    cip H H 2 2 = H ![0, 1, 2] ^ 2 + H ![0, 2, 3] ^ 2 + H ![1, 2, 3] ^ 2 + H ![2, 4, 5] ^ 2 ∧
    cip H H 4 4 = H ![0, 4, 5] ^ 2 + H ![1, 4, 5] ^ 2 + H ![2, 4, 5] ^ 2 + H ![3, 4, 5] ^ 2 ∧
    cip H H 5 5 = H ![0, 4, 5] ^ 2 + H ![1, 4, 5] ^ 2 + H ![2, 4, 5] ^ 2 + H ![3, 4, 5] ^ 2 := by
  have c0 : cip H H 0 0 = H ![0, 1, 2] ^ 2 + H ![0, 1, 3] ^ 2 + H ![0, 2, 3] ^ 2 + H ![0, 4, 5] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  have c1 : cip H H 1 1 = H ![0, 1, 2] ^ 2 + H ![0, 1, 3] ^ 2 + H ![1, 2, 3] ^ 2 + H ![1, 4, 5] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  have c2 : cip H H 2 2 = H ![0, 1, 2] ^ 2 + H ![0, 2, 3] ^ 2 + H ![1, 2, 3] ^ 2 + H ![2, 4, 5] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  have c3 : cip H H 3 3 = H ![0, 1, 3] ^ 2 + H ![0, 2, 3] ^ 2 + H ![1, 2, 3] ^ 2 + H ![3, 4, 5] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  have c4 : cip H H 4 4 = H ![0, 4, 5] ^ 2 + H ![1, 4, 5] ^ 2 + H ![2, 4, 5] ^ 2 + H ![3, 4, 5] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  have c5 : cip H H 5 5 = H ![0, 4, 5] ^ 2 + H ![1, 4, 5] ^ 2 + H ![2, 4, 5] ^ 2 + H ![3, 4, 5] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  refine ⟨?_, c1, c2, c4, c5⟩
  have := sum_cip H
  rw [Fin.sum_univ_six, c0, c1, c2, c3, c4, c5] at this
  push_cast at this; linarith

theorem Wc : nsq (F 3) = F 3 ![0, 1, 4] ^ 2 + F 3 ![0, 2, 4] ^ 2 + F 3 ![0, 3, 4] ^ 2 + F 3 ![1, 2, 4] ^ 2
      + F 3 ![1, 3, 4] ^ 2 + F 3 ![2, 3, 4] ^ 2 + F 3 ![0, 1, 5] ^ 2 + F 3 ![0, 2, 5] ^ 2 + F 3 ![0, 3, 5] ^ 2
      + F 3 ![1, 2, 5] ^ 2 + F 3 ![1, 3, 5] ^ 2 + F 3 ![2, 3, 5] ^ 2 ∧
    cip (F 3) (F 3) 1 1 = F 3 ![0, 1, 4] ^ 2 + F 3 ![1, 2, 4] ^ 2 + F 3 ![1, 3, 4] ^ 2
      + F 3 ![0, 1, 5] ^ 2 + F 3 ![1, 2, 5] ^ 2 + F 3 ![1, 3, 5] ^ 2 ∧
    cip (F 3) (F 3) 2 2 = F 3 ![0, 2, 4] ^ 2 + F 3 ![1, 2, 4] ^ 2 + F 3 ![2, 3, 4] ^ 2
      + F 3 ![0, 2, 5] ^ 2 + F 3 ![1, 2, 5] ^ 2 + F 3 ![2, 3, 5] ^ 2 ∧
    cip (F 3) (F 3) 4 4 = F 3 ![0, 1, 4] ^ 2 + F 3 ![0, 2, 4] ^ 2 + F 3 ![0, 3, 4] ^ 2 + F 3 ![1, 2, 4] ^ 2
      + F 3 ![1, 3, 4] ^ 2 + F 3 ![2, 3, 4] ^ 2 ∧
    cip (F 3) (F 3) 5 5 = F 3 ![0, 1, 5] ^ 2 + F 3 ![0, 2, 5] ^ 2 + F 3 ![0, 3, 5] ^ 2 + F 3 ![1, 2, 5] ^ 2
      + F 3 ![1, 3, 5] ^ 2 + F 3 ![2, 3, 5] ^ 2 := by
  have c0 : cip (F 3) (F 3) 0 0 = F 3 ![0, 1, 4] ^ 2 + F 3 ![0, 2, 4] ^ 2 + F 3 ![0, 3, 4] ^ 2
      + F 3 ![0, 1, 5] ^ 2 + F 3 ![0, 2, 5] ^ 2 + F 3 ![0, 3, 5] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  have c1 : cip (F 3) (F 3) 1 1 = F 3 ![0, 1, 4] ^ 2 + F 3 ![1, 2, 4] ^ 2 + F 3 ![1, 3, 4] ^ 2
      + F 3 ![0, 1, 5] ^ 2 + F 3 ![1, 2, 5] ^ 2 + F 3 ![1, 3, 5] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  have c2 : cip (F 3) (F 3) 2 2 = F 3 ![0, 2, 4] ^ 2 + F 3 ![1, 2, 4] ^ 2 + F 3 ![2, 3, 4] ^ 2
      + F 3 ![0, 2, 5] ^ 2 + F 3 ![1, 2, 5] ^ 2 + F 3 ![2, 3, 5] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  have c3 : cip (F 3) (F 3) 3 3 = F 3 ![0, 3, 4] ^ 2 + F 3 ![1, 3, 4] ^ 2 + F 3 ![2, 3, 4] ^ 2
      + F 3 ![0, 3, 5] ^ 2 + F 3 ![1, 3, 5] ^ 2 + F 3 ![2, 3, 5] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  have c4 : cip (F 3) (F 3) 4 4 = F 3 ![0, 1, 4] ^ 2 + F 3 ![0, 2, 4] ^ 2 + F 3 ![0, 3, 4] ^ 2
      + F 3 ![1, 2, 4] ^ 2 + F 3 ![1, 3, 4] ^ 2 + F 3 ![2, 3, 4] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  have c5 : cip (F 3) (F 3) 5 5 = F 3 ![0, 1, 5] ^ 2 + F 3 ![0, 2, 5] ^ 2 + F 3 ![0, 3, 5] ^ 2
      + F 3 ![1, 2, 5] ^ 2 + F 3 ![1, 3, 5] ^ 2 + F 3 ![2, 3, 5] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  refine ⟨?_, c1, c2, c4, c5⟩
  have := sum_cip (F 3)
  rw [Fin.sum_univ_six, c0, c1, c2, c3, c4, c5] at this
  push_cast at this; linarith

theorem P44 : cip (F 5) (F 5) 4 4 = nsq (F 5) := (nsq_eq_cip (fr.s.E.altF 5) 4 fr.s.F5nc4).symm
theorem P55 : cip (F 5) (F 5) 5 5 = nsq (F 5) := (nsq_eq_cip (fr.s.E.altF 5) 5 fr.s.F5nc).symm

/-- `F₅ = Ψ ∧ e⁴⁵`. -/
theorem Psi : ∃ P : Ten 6 3, Alt P ∧ (∀ a b c, 4 ≤ c → P ![a, b, c] = 0) ∧ nsq (F 5) = nsq P ∧
    ∀ a b, F 5 ![1, 4, 5, a, b] = P ![1, a, b] := by
  have aP := alt_i2 (fr.s.E.altF 5) 4 5
  refine ⟨i2 (F 5) 4 5, aP, fun a b c hc => ?_, ?_, fun a b => ?_⟩
  · have e : ∀ x : Fin 6, 4 ≤ x → x = 4 ∨ x = 5 := by decide
    rcases e c hc with rfl | rfl
    · exact (fr.s.E.altF 5).eq_zero (v := ![4, 5, a, b, 4]) (i := 0) (j := 4) (by decide) rfl
    · exact (fr.s.E.altF 5).eq_zero (v := ![4, 5, a, b, 5]) (i := 1) (j := 4) (by decide) rfl
  · have k : nsq (F 5) = nsq (fun u : Fin 4 → Fin 6 => F 5 (Fin.cons 4 u)) := fr.P44.symm
    rw [k]
    exact nsq_eq_cip ((fr.s.E.altF 5).contract 4) 5 (fun v hv => fr.s.F5nc _ (ncc (by decide) hv))
  · exact (mv3 (fr.s.E.altF 5) 4 5 1 ![a, b]).symm

/-! ## Changes of frame -/
theorem giv {i j : Fin 6} (hij : i ≠ j) (hI : i ∈ ({4, 5} : Finset (Fin 6)) ↔ j ∈ ({4, 5} : Finset (Fin 6)))
    (hi : i ≠ 0) (hj : j ≠ 0) {c z : ℝ} (h : c ^ 2 + z ^ 2 = 1) :
    Fr (rotf (giv i j c z) f) (rot (QGdS.giv i j c z) H) (fun q => rot (QGdS.giv i j c z) (F q))
      (fun q => rot (QGdS.giv i j c z) (J q)) Λ t := by
  refine ⟨fr.s.giv hij hI h, fr.hL, fun a ha => ?_⟩
  show rot (QGdS.giv i j c z) (F 1) ![a] = 0
  rw [rot1_giv hij]; simp [mix, fr.p i hi, fr.p j hj, fr.p a ha]

/-! ## Lemma 8 -/

theorem w' (w : W12 f) (h : f 4 1 3 ≠ 0 ∨ f 4 2 3 ≠ 0 ∨ f 5 1 3 ≠ 0 ∨ f 5 2 3 ≠ 0) : W12' f := by
  have h4 := fr.tr 4 (by decide); have h5 := fr.tr 5 (by decide)
  rw [w.a14, w.a24] at h4; rw [w.a15, w.a25] at h5
  have b34 : f 3 3 4 = 0 := by linarith
  have b35 : f 3 3 5 = 0 := by linarith
  have q1 := fr.s.E.jac 4 4 0 1; have q2 := fr.s.E.jac 4 4 0 2
  have q3 := fr.s.E.jac 4 5 0 1; have q4 := fr.s.E.jac 4 5 0 2
  have q5 := fr.s.E.jac 5 4 0 1; have q6 := fr.s.E.jac 5 4 0 2
  have q7 := fr.s.E.jac 5 5 0 1; have q8 := fr.s.E.jac 5 5 0 2
  simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg, w.a14, w.a15, w.a24, w.a25, w.a4, w.a5, b34, b35]
    at q1 q2 q3 q4 q5 q6 q7 q8
  refine ⟨w, b34, b35, ?_, ?_⟩
  · rcases h with h | h | h | h
    · exact (mul_eq_zero.1 (by linarith : f 3 0 4 * f 4 1 3 = 0)).resolve_right h
    · exact (mul_eq_zero.1 (by linarith : f 3 0 4 * f 4 2 3 = 0)).resolve_right h
    · exact (mul_eq_zero.1 (by linarith : f 3 0 4 * f 5 1 3 = 0)).resolve_right h
    · exact (mul_eq_zero.1 (by linarith : f 3 0 4 * f 5 2 3 = 0)).resolve_right h
  · rcases h with h | h | h | h
    · exact (mul_eq_zero.1 (by linarith : f 3 0 5 * f 4 1 3 = 0)).resolve_right h
    · exact (mul_eq_zero.1 (by linarith : f 3 0 5 * f 4 2 3 = 0)).resolve_right h
    · exact (mul_eq_zero.1 (by linarith : f 3 0 5 * f 5 1 3 = 0)).resolve_right h
    · exact (mul_eq_zero.1 (by linarith : f 3 0 5 * f 5 2 3 = 0)).resolve_right h

/-- Lemma 8 when `κ ⊥ W'` and `σ₅ = 0`: `e_5` is central, against Lemma 6. -/
theorem L4c (w : W12' f) (k1 : H ![1, 4, 5] = 0) (k2 : H ![2, 4, 5] = 0) (s5 : F 3 ![1, 2, 5] = 0) : False := by
  obtain ⟨t1, t2⟩ := fr.s.traces
  obtain ⟨nH, h1, h2, h4, h5⟩ := fr.Hc
  obtain ⟨nW, w1, w2, w4, w5⟩ := fr.Wc
  have e1 := fr.s.ein 1 1; have e2 := fr.s.ein 2 2; have e4 := fr.s.ein 4 4; have e5 := fr.s.ein 5 5
  rw [if_pos rfl, if_neg (by decide), cip1, fr.p 1 (by decide), h1, w1] at e1
  rw [if_pos rfl, if_neg (by decide), cip1, fr.p 2 (by decide), h2, w2] at e2
  rw [if_pos rfl, if_pos (by decide), cip1, fr.p 4 (by decide), h4, w4, fr.P44] at e4
  rw [if_pos rfl, if_pos (by decide), cip1, fr.p 5 (by decide), h5, w5, fr.P55] at e5
  have r1 : ric f 1 1 = -(1 / 2) * (f 4 0 1 ^ 2 + f 4 1 3 ^ 2 + f 5 0 1 ^ 2 + f 5 1 3 ^ 2)
      + 1 / 2 * (f 1 0 4 ^ 2 + f 1 3 4 ^ 2 + f 1 0 5 ^ 2 + f 1 3 5 ^ 2) := by
    unfold ric
    simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg, w.a14, w.a15, w.a24, w.a25, w.a4, w.a5, w.b34, w.b35, w.b04, w.b05]; ring
  have r2 : ric f 2 2 = -(1 / 2) * (f 4 0 2 ^ 2 + f 4 2 3 ^ 2 + f 5 0 2 ^ 2 + f 5 2 3 ^ 2)
      + 1 / 2 * (f 2 0 4 ^ 2 + f 2 3 4 ^ 2 + f 2 0 5 ^ 2 + f 2 3 5 ^ 2) := by
    unfold ric
    simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg, w.a14, w.a15, w.a24, w.a25, w.a4, w.a5, w.b34, w.b35, w.b04, w.b05]; ring
  have r4 : ric f 4 4 = -(1 / 2) * (f 1 0 4 ^ 2 + f 1 3 4 ^ 2 + f 2 0 4 ^ 2 + f 2 3 4 ^ 2)
      + 1 / 2 * (f 4 0 1 ^ 2 + f 4 0 2 ^ 2 + f 4 0 3 ^ 2 + f 4 1 3 ^ 2 + f 4 2 3 ^ 2) := by
    unfold ric
    simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg, w.a14, w.a15, w.a24, w.a25, w.a4, w.a5, w.b34, w.b35, w.b04, w.b05]; ring
  have r5 : ric f 5 5 = -(1 / 2) * (f 1 0 5 ^ 2 + f 1 3 5 ^ 2 + f 2 0 5 ^ 2 + f 2 3 5 ^ 2)
      + 1 / 2 * (f 5 0 1 ^ 2 + f 5 0 2 ^ 2 + f 5 0 3 ^ 2 + f 5 1 3 ^ 2 + f 5 2 3 ^ 2) := by
    unfold ric
    simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg, w.a14, w.a15, w.a24, w.a25, w.a4, w.a5, w.b34, w.b35, w.b04, w.b05]; ring
  rw [r1] at e1; rw [r2] at e2; rw [r4] at e4; rw [r5] at e5
  have s4 : F 3 ![1, 2, 4] ≠ 0 := by
    intro s4
    simp only [k1, k2] at nH e1 e2 e4 e5; simp only [s4, s5] at nW e1 e2 e4 e5
    have c1 := cip_le (fr.s.E.altF 5) 1; have c2 := cip_le (fr.s.E.altF 5) 2
    linarith [fr.hL, sq_nonneg (H ![0, 1, 3]), sq_nonneg (H ![0, 2, 3]), sq_nonneg (F 3 ![0, 3, 4]),
      sq_nonneg (F 3 ![0, 3, 5]), sq_nonneg (f 4 0 3), sq_nonneg (f 5 0 3)]
  have q1 := fr.s.b3 0 1 4 5; have q2 := fr.s.b3 0 2 4 5
  have q3 := fr.s.b3 1 3 4 5; have q4 := fr.s.b3 2 3 4 5
  rw [fr.s.J4 _ ⟨2, by decide⟩] at q1 q2 q3 q4
  simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg, w.a14, w.a15, w.a24, w.a25, w.a4, w.a5, w.b34, w.b35, w.b04, w.b05, k1, k2, s5,
    fr.p 1 (by decide), fr.p 2 (by decide), fr.p 3 (by decide), fr.p 4 (by decide), fr.p 5 (by decide)]
    at q1 q2 q3 q4
  have g1 : f 2 0 5 = 0 := (mul_eq_zero.1 (by linarith : f 2 0 5 * F 3 ![1, 2, 4] = 0)).resolve_right s4
  have g2 : f 1 0 5 = 0 := (mul_eq_zero.1 (by linarith : f 1 0 5 * F 3 ![1, 2, 4] = 0)).resolve_right s4
  have g3 : f 2 3 5 = 0 := (mul_eq_zero.1 (by linarith : f 2 3 5 * F 3 ![1, 2, 4] = 0)).resolve_right s4
  have g4 : f 1 3 5 = 0 := (mul_eq_zero.1 (by linarith : f 1 3 5 * F 3 ![1, 2, 4] = 0)).resolve_right s4
  refine fr.s.no_central5 (fun a b => ?_) fr.hL
  rw [fr.s.E.anti, neg_eq_zero]
  have u : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide
  rcases u b with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases u a with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [fr.f0 _ _, g2, g1, w.b05, fr.z3 _ _ _ (by decide) (by decide) (by decide),
      fr.z3 _ _ _ (by decide) (by decide) (by decide)]
  · exact w.a15 a
  · exact w.a25 a
  · rcases u a with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [fr.f0 _ _, g4, g3, w.b35, fr.z3 _ _ _ (by decide) (by decide) (by decide),
      fr.z3 _ _ _ (by decide) (by decide) (by decide)]
  · rcases u a with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [fr.f0 _ _, fr.z2 _ _ _ (by decide) (by decide) (by decide),
      fr.z2 _ _ _ (by decide) (by decide) (by decide), fr.z2 _ _ _ (by decide) (by decide) (by decide),
      fr.zab _ _ _ (by decide) (by decide) (by decide), fr.zab _ _ _ (by decide) (by decide) (by decide)]
  · exact fr.an0 _ _

theorem L4b (w : W12' f) (k1 : H ![1, 4, 5] = 0) (k2 : H ![2, 4, 5] = 0) : False := by
  obtain ⟨c, z, h1, h2⟩ := ang' (F 3 ![1, 2, 4]) (F 3 ![1, 2, 5])
  have e : (4 : Fin 6) ≠ 5 := by decide
  have fr' := fr.giv e (by decide) (by decide) (by decide) h1
  have k1' : H ![1, 5, 4] = 0 := by rw [fr.s.E.altH.s3b, k1, neg_zero]
  have k2' : H ![2, 5, 4] = 0 := by rw [fr.s.E.altH.s3b, k2, neg_zero]
  refine fr'.L4c ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_
  all_goals first | rw [rotf_giv e] | (show rot (QGdS.giv 4 5 c z) (F 3) _ = 0; rw [rot3_giv e]) | rw [rot3_giv e]
  · simp [mix, w.a14, w.a15]
  · simp [mix, w.a14, w.a15]
  · simp [mix, w.a24, w.a25]
  · simp [mix, w.a24, w.a25]
  · simp [mix, w.a4, w.a5]
  · simp [mix, w.a4, w.a5]
  · simp [mix, w.b34, w.b35]
  · simp [mix, w.b34, w.b35]
  · simp [mix, w.b04, w.b05]
  · simp [mix, w.b04, w.b05]
  · simp [mix, k1, k1', fr.Hz2]
  · simp [mix, k2, k2', fr.Hz2]
  · simp only [mix]
    norm_num
    linarith

theorem L4a (w : W12' f) (k2 : H ![2, 4, 5] = 0) : False := by
  by_cases k1 : H ![1, 4, 5] = 0
  · exact fr.L4b w k1 k2
  have q1 := fr.s.E.dH ![0, 1, 2, 4]; have q2 := fr.s.E.dH ![1, 2, 3, 4]
  have q3 := fr.s.E.dH ![0, 1, 2, 5]; have q4 := fr.s.E.dH ![1, 2, 3, 5]
  rw [dext_three fr.s.E.anti fr.s.E.altH] at q1 q2 q3 q4
  simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg, w.a14, w.a15, w.a24, w.a25, w.a4, w.a5, w.b34, w.b35, w.b04, w.b05, k2]
    at q1 q2 q3 q4
  have g1 : f 5 0 2 = 0 := (mul_eq_zero.1 (by linarith : f 5 0 2 * H ![1, 4, 5] = 0)).resolve_right k1
  have g2 : f 5 2 3 = 0 := (mul_eq_zero.1 (by linarith : f 5 2 3 * H ![1, 4, 5] = 0)).resolve_right k1
  have g3 : f 4 0 2 = 0 := (mul_eq_zero.1 (by linarith : f 4 0 2 * H ![1, 4, 5] = 0)).resolve_right k1
  have g4 : f 4 2 3 = 0 := (mul_eq_zero.1 (by linarith : f 4 2 3 * H ![1, 4, 5] = 0)).resolve_right k1
  refine fr.s.noP fr.hL (j := 2) (by decide) (fr.p 2 (by decide)) fun a b => ?_
  have u : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide
  by_cases ha : a < 4
  · rcases u b with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fr.z1 _ _ _ ha (by decide) (by decide)
    · exact fr.z1 _ _ _ ha (by decide) (by decide)
    · exact fr.z1 _ _ _ ha (by decide) (by decide)
    · exact fr.z1 _ _ _ ha (by decide) (by decide)
    · exact w.a24 a
    · exact w.a25 a
  · have ha' : a = 4 ∨ a = 5 := by revert ha; clear * -; revert a; decide
    rcases ha' with rfl | rfl <;> rcases u b with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [fr.s.E.anti, g3, neg_zero]
    · rw [fr.s.E.anti, w.a4, neg_zero]
    · exact fr.an0 _ _
    · exact g4
    · exact w.a24 _
    · exact w.a25 _
    · rw [fr.s.E.anti, g1, neg_zero]
    · rw [fr.s.E.anti, w.a5, neg_zero]
    · exact fr.an0 _ _
    · exact g2
    · exact w.a24 _
    · exact w.a25 _

/-- **Lemma 8** with `n = e_3`, `W' = ⟨e_1, e_2⟩`. -/
theorem L4 (w : W12' f) : False := by
  obtain ⟨c, z, h1, h2⟩ := ang' (H ![1, 4, 5]) (H ![2, 4, 5])
  have e : (1 : Fin 6) ≠ 2 := by decide
  have fr' := fr.giv e (by decide) (by decide) (by decide) h1
  have a4' : f 4 2 1 = 0 := by rw [fr.s.E.anti, w.a4, neg_zero]
  have a5' : f 5 2 1 = 0 := by rw [fr.s.E.anti, w.a5, neg_zero]
  refine fr'.L4a ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ ?_
  all_goals first | rw [rotf_giv e] | rw [rot3_giv e]
  · simp [mix, w.a14, w.a24]
  · simp [mix, w.a15, w.a25]
  · simp [mix, w.a14, w.a24]
  · simp [mix, w.a15, w.a25]
  · simp [mix, w.a4, a4', fr.an0]
  · simp [mix, w.a5, a5', fr.an0]
  · simp [mix, w.b34]
  · simp [mix, w.b35]
  · simp [mix, w.b04]
  · simp [mix, w.b05]
  · simp only [mix]
    norm_num
    linarith

/-! ## Lemma 7 (pair lemma) with `V = e_1`, `Y = e_4` -/

theorem L3 (a14 : ∀ i, f i 1 4 = 0) (a15 : ∀ i, f i 1 5 = 0) (a24 : ∀ i, f i 2 4 = 0) (a34 : ∀ i, f i 3 4 = 0)
    (c2 : f 2 0 4 = 0) (c3 : f 3 0 4 = 0) (b1 : f 5 0 1 = 0) (p2 : f 4 1 2 = 0) (p3 : f 4 1 3 = 0)
    (q2 : f 5 1 2 = 0) (q3 : f 5 1 3 = 0) (k1 : H ![1, 4, 5] = 0) (w2' : F 3 ![1, 2, 4] = 0)
    (w3' : F 3 ![1, 3, 4] = 0) : False := by
  obtain ⟨t1, t2⟩ := fr.s.traces
  obtain ⟨nH, h1, h2, h4, h5⟩ := fr.Hc
  obtain ⟨nW, w1, w2, w4, w5⟩ := fr.Wc
  obtain ⟨P, aP, Pz, nP, P1⟩ := fr.Psi
  have Ps1 : ∀ a b c, b < a → P ![a, b, c] = -P ![b, a, c] := fun a b c _ => aP.s3a a b c
  have Ps2 : ∀ a b c, c < b → P ![a, b, c] = -P ![a, c, b] := fun a b c _ => aP.s3b a b c
  have Pz1 : ∀ a c, P ![a, a, c] = 0 := fun a c => aP.eq_zero (i := 0) (j := 1) (by decide) rfl
  have Pz2 : ∀ a c, P ![a, c, c] = 0 := fun a c => aP.eq_zero (i := 1) (j := 2) (by decide) rfl
  have nP' : P ![0, 1, 2] ^ 2 + P ![0, 1, 3] ^ 2 + P ![1, 2, 3] ^ 2 ≤ nsq (F 5) := by
    rw [nP]
    refine le_trans (le_of_eq ?_) (cip_le aP 1)
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg, Ps1, Ps2, Pz1, Pz2, Pz]; ring
  have e1 := fr.s.ein 1 1; have e4 := fr.s.ein 4 4
  rw [if_pos rfl, if_neg (by decide), cip1, fr.p 1 (by decide), h1, w1] at e1
  rw [if_pos rfl, if_pos (by decide), cip1, fr.p 4 (by decide), h4, w4, fr.P44] at e4
  have r1 : ric f 1 1 = -(1 / 2) * f 4 0 1 ^ 2
      + 1 / 2 * (f 1 0 4 ^ 2 + f 1 0 5 ^ 2 + f 1 2 5 ^ 2 + f 1 3 5 ^ 2) := by
    unfold ric
    simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg, a14, a15, a24, a34, c2, c3, b1, p2, p3, q2, q3]; ring
  have r4 : ric f 4 4 = -(1 / 2) * f 1 0 4 ^ 2
      + 1 / 2 * (f 4 0 1 ^ 2 + f 4 0 2 ^ 2 + f 4 0 3 ^ 2 + f 4 2 3 ^ 2) := by
    unfold ric
    simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg, a14, a15, a24, a34, c2, c3, b1, p2, p3, q2, q3]; ring
  rw [r1] at e1; rw [r4] at e4
  have c1 := cip_le (fr.s.E.altF 5) 1
  have K := fr.s.KB 1 4
  have i1 : ip (F 3) (i2 (F 5) 1 4) = P ![0, 1, 2] * -F 3 ![0, 2, 5] + P ![0, 1, 3] * -F 3 ![0, 3, 5]
      + P ![1, 2, 3] * F 3 ![2, 3, 5] := by
    rw [ip_cut (fr.s.E.altF 3) (alt_i2 (fr.s.E.altF 5) 1 4) 5 (fun v hv => by
      show _ * F 5 (Fin.cons 1 (Fin.cons 4 v)) = 0
      rw [fr.s.F5nc _ (ncc (by decide) (ncc (by decide) hv)), mul_zero]), cip3']
    have g : ∀ a b, i2 (F 5) 1 4 ![5, a, b] = P ![1, a, b] := fun a b => P1 a b
    simp only [g]
    simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg, Ps1, Ps2, Pz1, Pz2, Pz]; ring
  rw [i2_swap (fr.s.E.altF 5) 4 1, ip_smul_r, i1] at K
  simp (disch := decide) only [Fin.sum_univ_six, fr.an0, fr.ans, fr.z1, fr.z2, fr.z3, fr.zab, fr.f0, fr.Hs1, fr.Hs2, fr.Hz1, fr.Hz2, fr.Hz3, fr.Ws1, fr.Ws2, fr.Wz1, fr.Wz2, fr.Wz3, fr.Wz4, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg, a14, a15, a24, a34, c2, c3, b1, p2, p3, q2, q3, k1, w2', w3',
    fr.p 1 (by decide), fr.p 2 (by decide), fr.p 3 (by decide), fr.p 4 (by decide), fr.p 5 (by decide)] at K
  have f1 := fr.f1sq
  simp only [k1] at nH e1 e4; simp only [w2', w3'] at nW e1 e4
  have L := fr.hL
  -- `ρ² ≥ 4Λ + |U|²`, `φ² ≥ 4Λ + |W|²`, `φ ρ = U · W`
  have hU : 4 * Λ + (0 + f 4 0 2 ^ 2 + f 4 0 3 ^ 2 + f 1 0 5 ^ 2 + f 4 2 3 ^ 2 + f 1 2 5 ^ 2 + f 1 3 5 ^ 2
      + F 3 ![0, 2, 5] ^ 2 + F 3 ![0, 3, 5] ^ 2 + F 3 ![2, 3, 5] ^ 2) ≤ F 3 ![0, 1, 4] ^ 2 := by
    linarith [sq_nonneg (H ![0, 2, 3])]
  have hW : 4 * Λ + (0 + H ![0, 1, 2] ^ 2 + H ![0, 1, 3] ^ 2 + (-H ![0, 4, 5]) ^ 2 + (-H ![1, 2, 3]) ^ 2
      + (-H ![2, 4, 5]) ^ 2 + (-H ![3, 4, 5]) ^ 2 + P ![0, 1, 2] ^ 2 + P ![0, 1, 3] ^ 2
      + (-P ![1, 2, 3]) ^ 2) ≤ F 1 ![0] ^ 2 := by
    rw [f1]; linarith [sq_nonneg (H ![0, 2, 3])]
  have hUW : F 3 ![0, 1, 4] * F 1 ![0] = 0 + f 4 0 2 * H ![0, 1, 2] + f 4 0 3 * H ![0, 1, 3]
      + f 1 0 5 * -H ![0, 4, 5] + f 4 2 3 * -H ![1, 2, 3] + f 1 2 5 * -H ![2, 4, 5] + f 1 3 5 * -H ![3, 4, 5]
      + F 3 ![0, 2, 5] * P ![0, 1, 2] + F 3 ![0, 3, 5] * P ![0, 1, 3] + F 3 ![2, 3, 5] * -P ![1, 2, 3] := by
    linarith
  have cs := cs1 (x := F 3 ![2, 3, 5]) (y := -P ![1, 2, 3]) (by positivity) (by positivity)
    (cs1 (x := F 3 ![0, 3, 5]) (y := P ![0, 1, 3]) (by positivity) (by positivity)
    (cs1 (x := F 3 ![0, 2, 5]) (y := P ![0, 1, 2]) (by positivity) (by positivity)
    (cs1 (x := f 1 3 5) (y := -H ![3, 4, 5]) (by positivity) (by positivity)
    (cs1 (x := f 1 2 5) (y := -H ![2, 4, 5]) (by positivity) (by positivity)
    (cs1 (x := f 4 2 3) (y := -H ![1, 2, 3]) (by positivity) (by positivity)
    (cs1 (x := f 1 0 5) (y := -H ![0, 4, 5]) (by positivity) (by positivity)
    (cs1 (x := f 4 0 3) (y := H ![0, 1, 3]) (by positivity) (by positivity)
    (cs1 (x := f 4 0 2) (y := H ![0, 1, 2]) (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
      (show (0 : ℝ) ^ 2 ≤ 0 * 0 by norm_num)))))))))
  rw [← hUW] at cs
  set X := 0 + f 4 0 2 ^ 2 + f 4 0 3 ^ 2 + f 1 0 5 ^ 2 + f 4 2 3 ^ 2 + f 1 2 5 ^ 2 + f 1 3 5 ^ 2
      + F 3 ![0, 2, 5] ^ 2 + F 3 ![0, 3, 5] ^ 2 + F 3 ![2, 3, 5] ^ 2 with hX
  set Y := 0 + H ![0, 1, 2] ^ 2 + H ![0, 1, 3] ^ 2 + (-H ![0, 4, 5]) ^ 2 + (-H ![1, 2, 3]) ^ 2
      + (-H ![2, 4, 5]) ^ 2 + (-H ![3, 4, 5]) ^ 2 + P ![0, 1, 2] ^ 2 + P ![0, 1, 3] ^ 2
      + (-P ![1, 2, 3]) ^ 2 with hY
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  have m := mul_le_mul hU hW (by linarith) (sq_nonneg (F 3 ![0, 1, 4]))
  rw [mul_pow] at cs
  nlinarith [mul_nonneg X0 L.le, mul_nonneg Y0 L.le, mul_pos L L]

end Fr
end QGdS
#print axioms QGdS.Fr.L4
#print axioms QGdS.Fr.L3
