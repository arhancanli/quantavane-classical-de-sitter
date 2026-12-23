import QGdSA5B

/-! # Type IIA, `d = 5`, two sets of O6-planes (Section 8, case (ii)) -/

namespace QGdS
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- Two sets of O6-planes along `I` and along `K`, both projections used. -/
structure SysC (I K : Finset (Fin 5)) (f : Fin 5 → Fin 5 → Fin 5 → ℝ) (H : Ten 5 3) (F : (q : ℕ) → Ten 5 q)
    (J : (q : ℕ) → Ten 5 q) (Λ tO tK : ℝ) : Prop where
  B : E6 f H F (fun x y => if x = y then (if x ∈ I then tO else 0) + (if x ∈ K then tK else 0) else 0) J Λ
    (tO + tK)
  pf : ∀ a b c, Odd (legs I ![a, b, c]) → f a b c = 0
  pH : ∀ u, Odd (legs I u + 1) → H u = 0
  p2 : ∀ u, Odd (legs I u + 1) → F 2 u = 0
  p4 : ∀ u, Odd (legs I u + 0) → F 4 u = 0
  qf : ∀ a b c, Odd (legs K ![a, b, c]) → f a b c = 0
  qH : ∀ u, Odd (legs K u + 1) → H u = 0
  q2 : ∀ u, Odd (legs K u + 1) → F 2 u = 0
  q4 : ∀ u, Odd (legs K u + 0) → F 4 u = 0

variable {f : Fin 5 → Fin 5 → Fin 5 → ℝ} {H : Ten 5 3} {F : (q : ℕ) → Ten 5 q}
  {J : (q : ℕ) → Ten 5 q} {Λ tO tK : ℝ}

/-- The class of a direction: along `K`, along neither set, along `I`. -/
def cl : Fin 5 → Fin 3 := ![0, 0, 1, 2, 2]

namespace SysC

theorem rotate {I I' K K' : Finset (Fin 5)} (s : SysC I K f H F J Λ tO tK) {R : Fin 5 → Fin 5 → ℝ} (hR : Orth R)
    (hb : ∀ a b, (a ∈ I' ↔ b ∈ I) ∨ R a b = 0) (hc : ∀ a b, (a ∈ K' ↔ b ∈ K) ∨ R a b = 0) :
    SysC I' K' (rotf R f) (rot R H) (fun q => rot R (F q)) (fun q => rot R (J q)) Λ tO tK := by
  have pr : ∀ {I I' : Finset (Fin 5)}, (∀ a b, (a ∈ I' ↔ b ∈ I) ∨ R a b = 0) →
      (∀ a b c, Odd (legs I ![a, b, c]) → f a b c = 0) →
      ∀ a b c, Odd (legs I' ![a, b, c]) → rotf R f a b c = 0 := by
    intro I I' hb pf a b c h
    exact rot_par (A := ften f) (s := 0) hb (fun v hv => pf _ _ _ (by
      have : ![v 0, v 1, v 2] = v := by funext i; fin_cases i <;> rfl
      rw [this]; exact hv)) ![a, b, c] h
  refine ⟨?_, pr hb s.pf, rot_par hb s.pH, rot_par hb s.p2, rot_par hb s.p4,
    pr hc s.qf, rot_par hc s.qH, rot_par hc s.q2, rot_par hc s.q4⟩
  have h := s.B.rotate hR
  convert h using 1
  funext x y
  refine (conj_diag hR (g := fun x => (if x ∈ I then tO else 0) + (if x ∈ K then tK else 0))
    (g' := fun x => (if x ∈ I' then tO else 0) + (if x ∈ K' then tK else 0)) (fun a b => ?_) x y).symm
  rcases hb a b with h | h
  · rcases hc a b with h' | h'
    · right; simp only [h, h']
    · left; exact h'
  · left; exact h

variable (s : SysC {3, 4} {0, 1} f H F J Λ tO tK)
include s

theorem gv {i j : Fin 5} (hij : i ≠ j) (hI : i ∈ ({3, 4} : Finset (Fin 5)) ↔ j ∈ ({3, 4} : Finset (Fin 5)))
    (hK : i ∈ ({0, 1} : Finset (Fin 5)) ↔ j ∈ ({0, 1} : Finset (Fin 5)))
    {c z : ℝ} (h : c ^ 2 + z ^ 2 = 1) :
    SysC {3, 4} {0, 1} (rotf (gv i j c z) f) (rot (QGdS.gv i j c z) H) (fun q => rot (QGdS.gv i j c z) (F q))
      (fun q => rot (QGdS.gv i j c z) (J q)) Λ tO tK :=
  s.rotate (orth_gv hij h) (gv_block hI c z) (gv_block hK c z)

/-! ## Zero components -/
theorem an0 (a b) : f a b b = 0 := by linarith [s.B.E.anti a b b]
theorem ans (a b c) (_ : c < b) : f a b c = -f a c b := s.B.E.anti a b c
theorem zI (a b c) (h : Odd (legs {3, 4} ![a, b, c]) ∨ Odd (legs {0, 1} ![a, b, c])) : f a b c = 0 :=
  h.elim (s.pf a b c) (s.qf a b c)
theorem z1 (a b c) (h : cl a = cl b) : f a b c = 0 := s.zI a b c (by revert h; clear * -; revert a b c; decide)
theorem z2 (a b c) (h : cl a = cl c) : f a b c = 0 := s.zI a b c (by revert h; clear * -; revert a b c; decide)
theorem z3 (a b c) (h : cl b = cl c) : f a b c = 0 := s.zI a b c (by revert h; clear * -; revert a b c; decide)
theorem Hs1 (a b c) (_ : b < a) : H ![a, b, c] = -H ![b, a, c] := s.B.E.altH.s3a a b c
theorem Hs2 (a b c) (_ : c < b) : H ![a, b, c] = -H ![a, c, b] := s.B.E.altH.s3b a b c
theorem Hz1 (a c) : H ![a, a, c] = 0 := s.B.E.altH.eq_zero (i := 0) (j := 1) (by decide) rfl
theorem Hz2 (a c) : H ![a, c, c] = 0 := s.B.E.altH.eq_zero (i := 1) (j := 2) (by decide) rfl
theorem Hz3 (a b c) (ha : a < 2) (hc : 2 < c) : H ![a, b, c] = 0 := by
  have : Odd (legs {3, 4} ![a, b, c] + 1) ∨ Odd (legs {0, 1} ![a, b, c] + 1) := by
    revert ha hc; clear * -; revert a b c; decide
  exact this.elim (s.pH _) (s.qH _)
theorem Ps (a b) (_ : b < a) : F 2 ![a, b] = -F 2 ![b, a] := (s.B.E.altF 2).two a b
theorem Pz1 (a b) (h : cl a = cl b) : F 2 ![a, b] = 0 :=
  s.p2 _ (by revert h; clear * -; revert a b; decide)
theorem Pz2 (a b) (h : a = 2 ∨ b = 2) : F 2 ![a, b] = 0 := by
  have : Odd (legs {3, 4} ![a, b] + 1) ∨ Odd (legs {0, 1} ![a, b] + 1) := by
    revert h; clear * -; revert a b; decide
  exact this.elim (s.p2 _) (s.q2 _)

/-! ## Norms in components -/
theorem Hc : nsq H = H ![0, 1, 2] ^ 2 + H ![2, 3, 4] ^ 2 ∧ cip H H 0 0 = H ![0, 1, 2] ^ 2 ∧
    cip H H 1 1 = H ![0, 1, 2] ^ 2 ∧ cip H H 2 2 = H ![0, 1, 2] ^ 2 + H ![2, 3, 4] ^ 2 ∧
    cip H H 3 3 = H ![2, 3, 4] ^ 2 ∧ cip H H 4 4 = H ![2, 3, 4] ^ 2 := by
  have c0 : cip H H 0 0 = H ![0, 1, 2] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_five, s.Hs1, s.Hs2, s.Hz1, s.Hz2, s.Hz3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  have c1 : cip H H 1 1 = H ![0, 1, 2] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_five, s.Hs1, s.Hs2, s.Hz1, s.Hz2, s.Hz3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  have c2 : cip H H 2 2 = H ![0, 1, 2] ^ 2 + H ![2, 3, 4] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_five, s.Hs1, s.Hs2, s.Hz1, s.Hz2, s.Hz3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  have c3 : cip H H 3 3 = H ![2, 3, 4] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_five, s.Hs1, s.Hs2, s.Hz1, s.Hz2, s.Hz3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  have c4 : cip H H 4 4 = H ![2, 3, 4] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_five, s.Hs1, s.Hs2, s.Hz1, s.Hz2, s.Hz3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  refine ⟨?_, c0, c1, c2, c3, c4⟩
  have := sum_cip H
  rw [Fin.sum_univ_five, c0, c1, c2, c3, c4] at this
  push_cast at this; linarith

theorem Pc : nsq (F 2) = F 2 ![0, 3] ^ 2 + F 2 ![0, 4] ^ 2 + F 2 ![1, 3] ^ 2 + F 2 ![1, 4] ^ 2 ∧
    cip (F 2) (F 2) 0 0 = F 2 ![0, 3] ^ 2 + F 2 ![0, 4] ^ 2 ∧
    cip (F 2) (F 2) 1 1 = F 2 ![1, 3] ^ 2 + F 2 ![1, 4] ^ 2 ∧ cip (F 2) (F 2) 2 2 = 0 ∧
    cip (F 2) (F 2) 3 3 = F 2 ![0, 3] ^ 2 + F 2 ![1, 3] ^ 2 ∧
    cip (F 2) (F 2) 4 4 = F 2 ![0, 4] ^ 2 + F 2 ![1, 4] ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nsq2]; simp (disch := decide) only [Fin.sum_univ_five, s.Ps, s.Pz1, s.Pz2]; ring
  all_goals rw [cip2]; simp (disch := decide) only [Fin.sum_univ_five, s.Ps, s.Pz1, s.Pz2]; ring

theorem F4im {u} (h0 : F 4 u ≠ 0) : univ.image u = ({2} : Finset (Fin 5))ᶜ := by
  have hi := (s.B.E.altF 4).inj h0
  have hc : (univ.image u).card = 4 := by
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]
  have h1 : ¬ Odd (legs {3, 4} u + 0) := fun h => h0 (s.p4 u h)
  have h2 : ¬ Odd (legs {0, 1} u + 0) := fun h => h0 (s.q4 u h)
  have hl : ∀ I : Finset (Fin 5), legs I u = ∑ x ∈ univ.image u, if x ∈ I then 0 else 1 := by
    intro I; rw [sum_image (fun a _ b _ hab => hi hab)]; rfl
  rw [hl] at h1 h2
  generalize univ.image u = X at *
  clear * - hc h1 h2; revert X; decide

theorem G2 : cip (F 4) (F 4) 2 2 = 0 := cip_z _ _ fun u => by
  by_contra h0
  have := s.F4im h0
  have h2 : (2 : Fin 5) ∈ univ.image (Fin.cons 2 u : Fin (3 + 1) → Fin 5) :=
    mem_image.2 ⟨0, mem_univ _, by simp⟩
  rw [this] at h2; exact absurd h2 (by decide)

theorem G4 {y : Fin 5} (hy : y ≠ 2) : cip (F 4) (F 4) y y = nsq (F 4) := by
  refine (nsq_eq_cip (s.B.E.altF 4) y fun u hu => ?_).symm
  by_contra h0
  have h2 : y ∈ univ.image u := by rw [s.F4im h0]; clear * - hy; revert y; decide
  obtain ⟨i, _, hi⟩ := mem_image.1 h2
  exact hu i hi

theorem ein' (x) : ric f x x = 1 / 2 * cip H H x x + 1 / 2 * (cip (F 2) (F 2) x x + cip (F 4) (F 4) x x)
    + 1 / 2 * ((if x ∈ ({3, 4} : Finset (Fin 5)) then tO else 0)
      + (if x ∈ ({0, 1} : Finset (Fin 5)) then tK else 0)) - 1 / 2 * (tO + tK) + Λ := by
  have := s.B.ein x
  simp only [if_true] at this
  exact this

/-- The brackets `[e_a, e_i] ∈ ℝ e_2` do not all vanish. -/
theorem c_ne (hL : 0 < Λ) (h1 : f 2 0 3 = 0) (h2 : f 2 0 4 = 0) (h3 : f 2 1 3 = 0) (h4 : f 2 1 4 = 0) :
    False := by
  have e0 := s.ein' 0; have e1 := s.ein' 1; have e3 := s.ein' 3; have e4 := s.ein' 4
  obtain ⟨t1, t2⟩ := s.B.traces
  obtain ⟨nH, a0, a1, _, a3, a4⟩ := s.Hc
  obtain ⟨nP, b0, b1, _, b3, b4⟩ := s.Pc
  rw [a0, b0, s.G4 (by decide), if_neg (by decide), if_pos (by decide)] at e0
  rw [a1, b1, s.G4 (by decide), if_neg (by decide), if_pos (by decide)] at e1
  rw [a3, b3, s.G4 (by decide), if_pos (by decide), if_neg (by decide)] at e3
  rw [a4, b4, s.G4 (by decide), if_pos (by decide), if_neg (by decide)] at e4
  have tr : ric f 0 0 + ric f 1 1 + ric f 3 3 + ric f 4 4 = 0 := by
    unfold ric
    simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3, h1, h2, h3, h4,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]
    ring
  linarith

/-- Rank two: all other brackets vanish. -/
theorem rk2 (hL : 0 < Λ) (hd : f 2 0 3 * f 2 1 4 - f 2 0 4 * f 2 1 3 ≠ 0) : False := by
  have J := s.B.E.jac
  have j1 := J 0 0 3 4; have j2 := J 0 1 3 4; have j3 := J 1 0 3 4; have j4 := J 1 1 3 4
  have j5 := J 3 0 1 3; have j6 := J 3 0 1 4; have j7 := J 4 0 1 3; have j8 := J 4 0 1 4
  simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]
    at j1 j2 j3 j4 j5 j6 j7 j8
  have a1 : f 0 2 3 = 0 := (mul_eq_zero.1 (by linear_combination f 2 1 3 * j1 - f 2 0 3 * j2 :
    f 0 2 3 * (f 2 0 3 * f 2 1 4 - f 2 0 4 * f 2 1 3) = 0)).resolve_right hd
  have a2 : f 0 2 4 = 0 := (mul_eq_zero.1 (by linear_combination f 2 1 4 * j1 - f 2 0 4 * j2 :
    f 0 2 4 * (f 2 0 3 * f 2 1 4 - f 2 0 4 * f 2 1 3) = 0)).resolve_right hd
  have a3 : f 1 2 3 = 0 := (mul_eq_zero.1 (by linear_combination f 2 1 3 * j3 - f 2 0 3 * j4 :
    f 1 2 3 * (f 2 0 3 * f 2 1 4 - f 2 0 4 * f 2 1 3) = 0)).resolve_right hd
  have a4 : f 1 2 4 = 0 := (mul_eq_zero.1 (by linear_combination f 2 1 4 * j3 - f 2 0 4 * j4 :
    f 1 2 4 * (f 2 0 3 * f 2 1 4 - f 2 0 4 * f 2 1 3) = 0)).resolve_right hd
  have a5 : f 3 0 2 = 0 := (mul_eq_zero.1 (by linear_combination f 2 0 4 * j5 - f 2 0 3 * j6 :
    f 3 0 2 * (f 2 0 3 * f 2 1 4 - f 2 0 4 * f 2 1 3) = 0)).resolve_right hd
  have a6 : f 3 1 2 = 0 := (mul_eq_zero.1 (by linear_combination f 2 1 4 * j5 - f 2 1 3 * j6 :
    f 3 1 2 * (f 2 0 3 * f 2 1 4 - f 2 0 4 * f 2 1 3) = 0)).resolve_right hd
  have a7 : f 4 0 2 = 0 := (mul_eq_zero.1 (by linear_combination f 2 0 4 * j7 - f 2 0 3 * j8 :
    f 4 0 2 * (f 2 0 3 * f 2 1 4 - f 2 0 4 * f 2 1 3) = 0)).resolve_right hd
  have a8 : f 4 1 2 = 0 := (mul_eq_zero.1 (by linear_combination f 2 1 4 * j7 - f 2 1 3 * j8 :
    f 4 1 2 * (f 2 0 3 * f 2 1 4 - f 2 0 4 * f 2 1 3) = 0)).resolve_right hd
  have r : ric f 2 2 = 1 / 2 * (f 2 0 3 ^ 2 + f 2 0 4 ^ 2 + f 2 1 3 ^ 2 + f 2 1 4 ^ 2) := by
    unfold ric
    simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3, a1, a2, a3, a4, a5, a6, a7, a8,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]
    ring
  have e := s.ein' 2
  obtain ⟨t1, t2⟩ := s.B.traces
  obtain ⟨nH, _, _, a, _, _⟩ := s.Hc
  obtain ⟨_, _, _, b, _, _⟩ := s.Pc
  rw [a, b, s.G2, if_neg (by decide), if_neg (by decide), r] at e
  linarith [nsq_nonneg (F 2), nsq_nonneg (F 4), sq_nonneg (f 2 0 3), sq_nonneg (f 2 0 4), sq_nonneg (f 2 1 3),
    sq_nonneg (f 2 1 4)]

/-- Rank one: the pair `e_1, e_4`. -/
theorem rk1 (hL : 0 < Λ) (h1 : f 2 0 4 = 0) (h2 : f 2 1 3 = 0) (h3 : f 2 1 4 = 0) (hk : f 2 0 3 ≠ 0) :
    False := by
  have J := s.B.E.jac
  have j1 := J 0 0 3 4; have j3 := J 1 0 3 4; have j5 := J 3 0 1 3; have j7 := J 4 0 1 3
  simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3, h1, h2, h3,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg] at j1 j3 j5 j7
  have a2 : f 0 2 4 = 0 := (mul_eq_zero.1 (by linarith : f 0 2 4 * f 2 0 3 = 0)).resolve_right hk
  have a4 : f 1 2 4 = 0 := (mul_eq_zero.1 (by linarith : f 1 2 4 * f 2 0 3 = 0)).resolve_right hk
  have a6 : f 3 1 2 = 0 := (mul_eq_zero.1 (by linarith : f 3 1 2 * f 2 0 3 = 0)).resolve_right hk
  have a8 : f 4 1 2 = 0 := (mul_eq_zero.1 (by linarith : f 4 1 2 * f 2 0 3 = 0)).resolve_right hk
  have r : ric f 1 1 + ric f 4 4 = 1 / 2 * (f 1 2 3 ^ 2 + f 4 0 2 ^ 2) := by
    unfold ric
    simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3, h1, h2, h3, a2, a4, a6, a8,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]
    ring
  have e1 := s.ein' 1; have e4 := s.ein' 4
  obtain ⟨t1, t2⟩ := s.B.traces
  rw [nsq0 (F 0) ![]] at t1 t2
  obtain ⟨nH, _, c1, _, _, c4⟩ := s.Hc
  obtain ⟨nP, _, b1, _, _, b4⟩ := s.Pc
  rw [c1, b1, s.G4 (by decide), if_neg (by decide), if_pos (by decide)] at e1
  rw [c4, b4, s.G4 (by decide), if_pos (by decide), if_neg (by decide)] at e4
  have aG := s.B.E.altF 4
  have Gz : ∀ a b, a = 1 ∨ a = 2 ∨ a = 4 ∨ b = 1 ∨ b = 2 ∨ b = 4 ∨ a = b → F 4 ![1, 4, a, b] = 0 := by
    intro a b h
    by_contra h0
    have hi := aG.inj h0
    have hm := s.F4im h0
    have d1 := hi.ne (show (0 : Fin 4) ≠ 2 by decide); have d2 := hi.ne (show (0 : Fin 4) ≠ 3 by decide)
    have d3 := hi.ne (show (1 : Fin 4) ≠ 2 by decide); have d4 := hi.ne (show (1 : Fin 4) ≠ 3 by decide)
    have d5 := hi.ne (show (2 : Fin 4) ≠ 3 by decide)
    have m2 : ∀ i, (![1, 4, a, b] : Fin 4 → Fin 5) i ≠ 2 := by
      intro i hi2
      have : (2 : Fin 5) ∈ univ.image ![1, 4, a, b] := mem_image.2 ⟨i, mem_univ _, hi2⟩
      rw [hm] at this; exact absurd this (by decide)
    have m3 : a ≠ 2 := m2 2
    have m4 : b ≠ 2 := m2 3
    have d1 : (1 : Fin 5) ≠ a := d1
    have d2 : (1 : Fin 5) ≠ b := d2
    have d3 : (4 : Fin 5) ≠ a := d3
    have d4 : (4 : Fin 5) ≠ b := d4
    have d5 : a ≠ b := d5
    rcases h with h | h | h | h | h | h | h
    exacts [d1 h.symm, m3 h, d3 h.symm, d2 h.symm, m4 h, d4 h.symm, d5 h]
  have Gs : F 4 ![1, 4, 3, 0] = -F 4 ![1, 4, 0, 3] := aG.s4c 1 4 3 0
  have i1 : ip (F 2) (i2 (F 4) 1 4) = F 2 ![0, 3] * F 4 ![1, 4, 0, 3] := by
    have g : ∀ a b, i2 (F 4) 1 4 ![a, b] = F 4 ![1, 4, a, b] := fun _ _ => rfl
    rw [ip2]
    simp only [g]
    simp (disch := decide) only [Fin.sum_univ_five, s.Ps, s.Pz1, s.Pz2, Gz, Gs,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]
    ring
  have cG : F 4 ![1, 4, 0, 3] ^ 2 ≤ nsq (F 4) := by
    have k1 : nsq (fun u : Fin 3 → Fin 5 => F 4 (Fin.cons 1 u)) = nsq (F 4) := s.G4 (y := 1) (by decide)
    have k2 : cip (fun u : Fin 3 → Fin 5 => F 4 (Fin.cons 1 u)) (fun u : Fin 3 → Fin 5 => F 4 (Fin.cons 1 u)) 4 4
      = nsq (i2 (F 4) 1 4) := rfl
    have k3 := cip_le (aG.contract 1) 4
    rw [k1, k2] at k3
    refine le_trans (le_of_eq ?_) k3
    have g : ∀ a b, i2 (F 4) 1 4 ![a, b] = F 4 ![1, 4, a, b] := fun _ _ => rfl
    rw [nsq2]
    simp only [g]
    simp (disch := decide) only [Fin.sum_univ_five, Gz, Gs]
    ring
  have K := s.B.KB 1 4
  rw [i2_swap aG 4 1, ip_smul_r, i1] at K
  simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3, h1, h2, h3, a2, a4, a6, a8,
    s.Hs1, s.Hs2, s.Hz1, s.Hz2, s.Hz3, s.Ps,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg] at K
  have hU : 6 * Λ + (0 + f 4 0 2 ^ 2 + f 1 2 3 ^ 2 + F 2 ![0, 3] ^ 2) ≤ F 2 ![1, 4] ^ 2 := by linarith
  have hW : 6 * Λ + (0 + H ![0, 1, 2] ^ 2 + H ![2, 3, 4] ^ 2 + (-F 4 ![1, 4, 0, 3]) ^ 2) ≤ F 0 ![] ^ 2 := by
    linarith
  have hUW : F 2 ![1, 4] * F 0 ![] = 0 + f 4 0 2 * H ![0, 1, 2] + f 1 2 3 * H ![2, 3, 4]
      + F 2 ![0, 3] * -F 4 ![1, 4, 0, 3] := by linarith
  have cs := cs1 (x := F 2 ![0, 3]) (y := -F 4 ![1, 4, 0, 3]) (by positivity) (by positivity)
    (cs1 (x := f 1 2 3) (y := H ![2, 3, 4]) (by positivity) (by positivity)
    (cs1 (x := f 4 0 2) (y := H ![0, 1, 2]) (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
      (show (0 : ℝ) ^ 2 ≤ 0 * 0 by norm_num)))
  rw [← hUW] at cs
  exact cs_end hL (by positivity) (by positivity) hU hW cs

/-! ## Rotations to the normal form -/

/-- Only the row of `e_0` is non-zero. -/
theorem row (hL : 0 < Λ) (h2 : f 2 1 3 = 0) (h3 : f 2 1 4 = 0) : False := by
  by_cases h : f 2 0 3 ≠ 0 ∨ f 2 0 4 ≠ 0
  · obtain ⟨c, z, h0, h', h''⟩ := ang _ _ h
    have e : (3 : Fin 5) ≠ 4 := by decide
    refine (s.gv e (by decide) (by decide) h0).rk1 hL ?_ ?_ ?_ ?_ <;> rw [rotf_gv e]
    · exact h'
    · show c * f 2 1 3 + z * f 2 1 4 = 0
      rw [h2, h3]; ring
    · show -z * f 2 1 3 + c * f 2 1 4 = 0
      rw [h2, h3]; ring
    · exact h''
  · push Not at h
    exact s.c_ne hL h.1 h.2 h2 h3

/-- **Case (ii)**: no solution with `Λ > 0`. -/
theorem false (hL : 0 < Λ) : False := by
  by_cases hd : f 2 0 3 * f 2 1 4 - f 2 0 4 * f 2 1 3 ≠ 0
  · exact s.rk2 hL hd
  push Not at hd
  have e : (0 : Fin 5) ≠ 1 := by decide
  by_cases h : f 2 0 3 ≠ 0 ∨ f 2 1 3 ≠ 0
  · obtain ⟨c, z, h0, h', h''⟩ := ang _ _ h
    refine (s.gv e (by decide) (by decide) h0).row hL ?_ ?_ <;> rw [rotf_gv e]
    · exact h'
    · show -z * f 2 0 4 + c * f 2 1 4 = 0
      refine (mul_eq_zero.1 (?_ : (-z * f 2 0 4 + c * f 2 1 4) * (c * f 2 0 3 + z * f 2 1 3) = 0)).resolve_right h''
      linear_combination (c * f 2 0 4 + z * f 2 1 4) * h' + (c ^ 2 + z ^ 2) * hd
  · push Not at h
    obtain ⟨g1, g2⟩ := h
    obtain ⟨c, z, h0, h'⟩ := ang' (f 2 0 4) (f 2 1 4)
    refine (s.gv e (by decide) (by decide) h0).row hL ?_ ?_ <;> rw [rotf_gv e]
    · show -z * f 2 0 3 + c * f 2 1 3 = 0
      rw [g1, g2]; ring
    · exact h'

end SysC
end QGdS
#print axioms QGdS.SysC.false
