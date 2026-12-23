import QGdSA5A
import QGdSO5B

/-! # Type IIA, `d = 5`, one set of O6-planes and D6 sets that meet it: the system, its rotations, components -/

namespace QGdS
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The end of the pair argument. -/
theorem cs_end {Λ x y X Y : ℝ} (L : 0 < Λ) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (hU : 6 * Λ + X ≤ x ^ 2)
    (hW : 6 * Λ + Y ≤ y ^ 2) (cs : (x * y) ^ 2 ≤ X * Y) : False := by
  have m := mul_le_mul hU hW (by linarith) (sq_nonneg x)
  rw [mul_pow] at cs
  nlinarith [mul_nonneg X0 L.le, mul_nonneg Y0 L.le, mul_pos L L]

/-- One set of O6-planes along `I` (`t = tO`), and source sets `α` with `t α ≤ 0` and unit volume forms `v α`
that have one leg outside `I`; `w` is a volume form of the directions outside `I`. The hypothesis `C` holds
when every contributing current is closed, and when at most one set besides `I` contributes. -/
structure SysA {ι : Type*} [Fintype ι] (I : Finset (Fin 5)) (f : Fin 5 → Fin 5 → Fin 5 → ℝ) (H : Ten 5 3)
    (F : (q : ℕ) → Ten 5 q) (J : (q : ℕ) → Ten 5 q) (Λ tO : ℝ) (t : ι → ℝ) (v : ι → Ten 5 3) (w : Ten 5 3) :
    Prop where
  B : E6 f H F (fun x y => (if x = y then (if x ∈ I then tO else 0) else 0)
    + ∑ α, t α * ((if x = y then 1 else 0) - cip (v α) (v α) x y)) J Λ (tO + ∑ α, t α)
  pf : ∀ a b c, Odd (legs I ![a, b, c]) → f a b c = 0
  pH : ∀ u, Odd (legs I u + 1) → H u = 0
  p2 : ∀ u, Odd (legs I u + 1) → F 2 u = 0
  p4 : ∀ u, Odd (legs I u + 0) → F 4 u = 0
  tn : ∀ α, t α ≤ 0
  av : ∀ α, Alt (v α)
  pv : ∀ α, t α ≠ 0 → ∀ u, legs I u ≠ 1 → v α u = 0
  nv : ∀ α, t α ≠ 0 → nsq (v α) = 1
  aw : Alt w
  pw : ∀ u, legs I u ≠ 3 → w u = 0
  C : ∀ α, ∃ r, ∀ u, t α * dext f (v α) u = r * dext f w u

variable {ι : Type*} [Fintype ι] {f : Fin 5 → Fin 5 → Fin 5 → ℝ} {H : Ten 5 3} {F : (q : ℕ) → Ten 5 q}
  {J : (q : ℕ) → Ten 5 q} {Λ tO : ℝ} {t : ι → ℝ} {v : ι → Ten 5 3} {w : Ten 5 3}

namespace SysA

theorem rotate {I I' : Finset (Fin 5)} (s : SysA I f H F J Λ tO t v w) {R : Fin 5 → Fin 5 → ℝ} (hR : Orth R)
    (hb : ∀ a b, (a ∈ I' ↔ b ∈ I) ∨ R a b = 0) :
    SysA I' (rotf R f) (rot R H) (fun q => rot R (F q)) (fun q => rot R (J q)) Λ tO t
      (fun α => rot R (v α)) (rot R w) := by
  refine ⟨?_, ?_, rot_par hb s.pH, rot_par hb s.p2, rot_par hb s.p4, s.tn, fun α => (s.av α).rot,
    fun α h => rot_legs hb (s.pv α h), fun α h => (nsq_rot hR _).trans (s.nv α h), s.aw.rot,
    rot_legs hb s.pw, fun α => ?_⟩
  · have h := s.B.rotate hR
    convert h using 1
    funext x y
    set G : Fin 5 → Fin 5 → ℝ := fun x y => if x = y then (if x ∈ I then tO else 0) else 0 with hG
    set D : Fin 5 → Fin 5 → ℝ := fun x y => if x = y then 1 else 0 with hD
    have e1 := conj_lin (R := R) G (fun x y => ∑ α, (t α * D x y + -(t α) * cip (v α) (v α) x y + 0 * D x y))
      G 1 1 0 x y
    have e2 := conj_fsum univ R (fun α x y => t α * D x y + -(t α) * cip (v α) (v α) x y + 0 * D x y) x y
    have e3 := fun α => conj_lin (R := R) D (cip (v α) (v α)) D (t α) (-(t α)) 0 x y
    have g1 : conj R G x y = if x = y then (if x ∈ I' then tO else 0) else 0 := by
      refine conj_diag hR (g := fun a => if a ∈ I then tO else 0) (g' := fun a => if a ∈ I' then tO else 0)
        (fun a b => ?_) x y
      rcases hb a b with h | h
      · right; simp only [h]
      · left; exact h
    have g2 : conj R D x y = if x = y then 1 else 0 := conj_delta hR 1 x y
    have e0 : (fun x y => G x y + ∑ α, t α * (D x y - cip (v α) (v α) x y))
        = fun x y => 1 * G x y + 1 * (∑ α, (t α * D x y + -(t α) * cip (v α) (v α) x y + 0 * D x y))
          + 0 * G x y := by
      funext x y
      simp only [one_mul, zero_mul, add_zero]
      congr 1; exact sum_congr rfl fun α _ => by ring
    show _ = conj R (fun x y => G x y + ∑ α, t α * (D x y - cip (v α) (v α) x y)) x y
    rw [e0, e1, e2, g1, sum_congr rfl fun α _ => e3 α]
    simp only [g2, cip_rot hR, one_mul, zero_mul, add_zero]
    congr 1; exact sum_congr rfl fun α _ => by ring
  · intro a b c h
    exact rot_par (A := ften f) (s := 0) hb (fun v hv => s.pf _ _ _ (by
      have : ![v 0, v 1, v 2] = v := by funext i; fin_cases i <;> rfl
      rw [this]; exact hv)) ![a, b, c] h
  · obtain ⟨r, hr⟩ := s.C α
    refine ⟨r, fun u => ?_⟩
    have a1 : dext (rotf R f) (rot R (v α)) u = rot R (dext f (v α)) u := dext_rot hR f (v α) u
    have a2 : dext (rotf R f) (rot R w) u = rot R (dext f w) u := dext_rot hR f w u
    rw [a1, a2, ← rot_mul, ← rot_mul]
    congr 1; funext u; exact hr u

variable (s : SysA {3, 4} f H F J Λ tO t v w)
include s

theorem gv {i j : Fin 5} (hij : i ≠ j) (hI : i ∈ ({3, 4} : Finset (Fin 5)) ↔ j ∈ ({3, 4} : Finset (Fin 5)))
    {c z : ℝ} (h : c ^ 2 + z ^ 2 = 1) :
    SysA {3, 4} (rotf (gv i j c z) f) (rot (QGdS.gv i j c z) H) (fun q => rot (QGdS.gv i j c z) (F q))
      (fun q => rot (QGdS.gv i j c z) (J q)) Λ tO t (fun α => rot (QGdS.gv i j c z) (v α))
      (rot (QGdS.gv i j c z) w) :=
  s.rotate (orth_gv hij h) (gv_block hI c z)

/-! ## Zero components -/
theorem an0 (a b) : f a b b = 0 := by linarith [s.B.E.anti a b b]
theorem ans (a b c) (_ : c < b) : f a b c = -f a c b := s.B.E.anti a b c
theorem z1 (a b c) (ha : a < 3) (hb : b < 3) (hc : c < 3) : f a b c = 0 :=
  s.pf a b c (by revert ha hb hc; clear * -; revert a b c; decide)
theorem z2 (a b c) (ha : a < 3) (hb : 3 ≤ b) (hc : 3 ≤ c) : f a b c = 0 :=
  s.pf a b c (by revert ha hb hc; clear * -; revert a b c; decide)
theorem z3 (a b c) (ha : 3 ≤ a) (hb : b < 3) (hc : 3 ≤ c) : f a b c = 0 :=
  s.pf a b c (by revert ha hb hc; clear * -; revert a b c; decide)
theorem Hs1 (a b c) (_ : b < a) : H ![a, b, c] = -H ![b, a, c] := s.B.E.altH.s3a a b c
theorem Hs2 (a b c) (_ : c < b) : H ![a, b, c] = -H ![a, c, b] := s.B.E.altH.s3b a b c
theorem Hz1 (a c) : H ![a, a, c] = 0 := s.B.E.altH.eq_zero (i := 0) (j := 1) (by decide) rfl
theorem Hz2 (a c) : H ![a, c, c] = 0 := s.B.E.altH.eq_zero (i := 1) (j := 2) (by decide) rfl
theorem Hz3 (a b c) (ha : a < 3) (hb : b < 3) (hc : 3 ≤ c) : H ![a, b, c] = 0 :=
  s.pH _ (by revert ha hb hc; clear * -; revert a b c; decide)
theorem Ps (a b) (_ : b < a) : F 2 ![a, b] = -F 2 ![b, a] := (s.B.E.altF 2).two a b
theorem Pz1 (a b) (ha : a < 3) (hb : b < 3) : F 2 ![a, b] = 0 :=
  s.p2 _ (by revert ha hb; clear * -; revert a b; decide)
theorem Pz2 (a b) (ha : 3 ≤ a) (hb : 3 ≤ b) : F 2 ![a, b] = 0 :=
  s.p2 _ (by revert ha hb; clear * -; revert a b; decide)

/-! ## Norms in components -/
theorem Hc : nsq H = H ![0, 1, 2] ^ 2 + H ![0, 3, 4] ^ 2 + H ![1, 3, 4] ^ 2 + H ![2, 3, 4] ^ 2 ∧
    cip H H 0 0 = H ![0, 1, 2] ^ 2 + H ![0, 3, 4] ^ 2 ∧
    cip H H 2 2 = H ![0, 1, 2] ^ 2 + H ![2, 3, 4] ^ 2 ∧
    cip H H 3 3 = H ![0, 3, 4] ^ 2 + H ![1, 3, 4] ^ 2 + H ![2, 3, 4] ^ 2 := by
  have c0 : cip H H 0 0 = H ![0, 1, 2] ^ 2 + H ![0, 3, 4] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_five, s.Hs1, s.Hs2, s.Hz1, s.Hz2, s.Hz3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  have c1 : cip H H 1 1 = H ![0, 1, 2] ^ 2 + H ![1, 3, 4] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_five, s.Hs1, s.Hs2, s.Hz1, s.Hz2, s.Hz3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  have c2 : cip H H 2 2 = H ![0, 1, 2] ^ 2 + H ![2, 3, 4] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_five, s.Hs1, s.Hs2, s.Hz1, s.Hz2, s.Hz3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  have c3 : cip H H 3 3 = H ![0, 3, 4] ^ 2 + H ![1, 3, 4] ^ 2 + H ![2, 3, 4] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_five, s.Hs1, s.Hs2, s.Hz1, s.Hz2, s.Hz3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  have c4 : cip H H 4 4 = H ![0, 3, 4] ^ 2 + H ![1, 3, 4] ^ 2 + H ![2, 3, 4] ^ 2 := by
    rw [cip3]; simp (disch := decide) only [Fin.sum_univ_five, s.Hs1, s.Hs2, s.Hz1, s.Hz2, s.Hz3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
  refine ⟨?_, c0, c2, c3⟩
  have := sum_cip H
  rw [Fin.sum_univ_five, c0, c1, c2, c3, c4] at this
  push_cast at this; linarith

theorem Pc : nsq (F 2) = F 2 ![0, 3] ^ 2 + F 2 ![1, 3] ^ 2 + F 2 ![2, 3] ^ 2 + F 2 ![0, 4] ^ 2 + F 2 ![1, 4] ^ 2
      + F 2 ![2, 4] ^ 2 ∧
    cip (F 2) (F 2) 2 2 = F 2 ![2, 3] ^ 2 + F 2 ![2, 4] ^ 2 ∧
    cip (F 2) (F 2) 3 3 = F 2 ![0, 3] ^ 2 + F 2 ![1, 3] ^ 2 + F 2 ![2, 3] ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [nsq2]; simp (disch := decide) only [Fin.sum_univ_five, s.Ps, s.Pz1, s.Pz2]; ring
  · rw [cip2]; simp (disch := decide) only [Fin.sum_univ_five, s.Ps, s.Pz1, s.Pz2]; ring
  · rw [cip2]; simp (disch := decide) only [Fin.sum_univ_five, s.Ps, s.Pz1, s.Pz2]; ring

theorem F4nc {y : Fin 5} (hy : 3 ≤ y) (u) (h : ∀ i, u i ≠ y) : F 4 u = 0 := by
  by_contra h0
  have hi := (s.B.E.altF 4).inj h0
  refine h0 (s.p4 u ?_)
  have hs : univ.image u ⊆ ({y} : Finset (Fin 5))ᶜ := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    simpa using h i
  have he : univ.image u = ({y} : Finset (Fin 5))ᶜ := by
    refine eq_of_subset_of_card_le hs ?_
    rw [card_image_of_injective _ hi, card_compl, card_univ, Fintype.card_fin, Fintype.card_fin]; simp
  have hl : legs {3, 4} u = ∑ x ∈ univ.image u, if x ∈ ({3, 4} : Finset (Fin 5)) then 0 else 1 := by
    rw [sum_image (fun a _ b _ hab => hi hab)]; rfl
  rw [hl, he]; clear * - hy; revert y; decide

theorem G33 {y : Fin 5} (hy : 3 ≤ y) : cip (F 4) (F 4) y y = nsq (F 4) :=
  (nsq_eq_cip (s.B.E.altF 4) y (s.F4nc hy)).symm

/-- `F₄ = P ∧ e³⁴`. -/
theorem Psi : ∃ P : Ten 5 2, Alt P ∧ nsq (F 4) = nsq P ∧ (∀ x b, F 4 ![x, 3, 4, b] = P ![x, b]) ∧
    (∀ x b, F 4 ![x, 3, b, 4] = -P ![x, b]) ∧ ∀ x a b, a ≠ 4 → b ≠ 4 → x ≠ 4 → F 4 ![x, 3, a, b] = 0 := by
  refine ⟨i2 (F 4) 3 4, alt_i2 (s.B.E.altF 4) 3 4, ?_, fun x b => ?_, fun x b => ?_, fun x a b ha hb hx => ?_⟩
  · have k : nsq (F 4) = nsq (fun u : Fin 3 → Fin 5 => F 4 (Fin.cons 3 u)) := (s.G33 (by decide)).symm
    rw [k]
    exact nsq_eq_cip ((s.B.E.altF 4).contract 3) 4 (fun v hv => s.F4nc (by decide) _ (nce (by decide) hv))
  · exact (mv3 (s.B.E.altF 4) 3 4 x ![b]).symm
  · have e1 : F 4 ![x, 3, b, 4] = -F 4 ![x, 3, 4, b] := (s.B.E.altF 4).s4c x 3 b 4
    rw [e1]; congr 1
    exact (mv3 (s.B.E.altF 4) 3 4 x ![b]).symm
  · refine s.F4nc (y := 4) (by decide) _ fun i => ?_
    fin_cases i
    exacts [hx, (show (3 : Fin 5) ≠ 4 by decide), ha, hb]

/-! ## The volume forms of the other sets -/
section
variable {α : ι} (h : t α ≠ 0)
include h

theorem vz (a b c : Fin 5) (hu : legs {3, 4} ![a, b, c] ≠ 1) : v α ![a, b, c] = 0 := s.pv α h _ hu
omit h in
theorem vs1 (a b c) (_ : b < a) : v α ![a, b, c] = -v α ![b, a, c] := (s.av α).s3a a b c
omit h in
theorem vs2 (a b c) (_ : c < b) : v α ![a, b, c] = -v α ![a, c, b] := (s.av α).s3b a b c
omit h in
theorem vz1 (a c) : v α ![a, a, c] = 0 := (s.av α).eq_zero (i := 0) (j := 1) (by decide) rfl
omit h in
theorem vz2 (a c) : v α ![a, c, c] = 0 := (s.av α).eq_zero (i := 1) (j := 2) (by decide) rfl
theorem vz3 (a b c) (ha : a < 3) (hb : b < 3) : v α ![a, b, c] = 0 :=
  s.pv α h _ (by revert ha hb; clear * -; revert a b c; decide)

theorem v33 {y : Fin 5} (hy : 3 ≤ y) : cip (v α) (v α) y y = 1 := by
  rw [← s.nv α h]
  refine (nsq_eq_cip (s.av α) y fun u hu => ?_).symm
  by_contra h0
  have hi := (s.av α).inj h0
  have hl : legs {3, 4} u = 1 := by by_contra hl; exact h0 (s.pv α h u hl)
  have e : u = ![u 0, u 1, u 2] := by funext i; fin_cases i <;> rfl
  have d1 : u 0 ≠ u 1 := fun h => absurd (hi h) (by decide)
  have d2 : u 0 ≠ u 2 := fun h => absurd (hi h) (by decide)
  have d3 : u 1 ≠ u 2 := fun h => absurd (hi h) (by decide)
  rw [e] at hl
  have h1 := hu 0; have h2 := hu 1; have h3 := hu 2
  generalize u 0 = a at *; generalize u 1 = b at *; generalize u 2 = c at *
  clear * - hl d1 d2 d3 h1 h2 h3 hy
  revert y a b c; decide

theorem v11 : cip (v α) (v α) 1 1 = v α ![1, 3, 4] ^ 2 := by
  rw [cip3]; simp (disch := decide) only [Fin.sum_univ_five, s.vs1, s.vs2, s.vz1, s.vz2, s.vz3 h, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
theorem v22 : cip (v α) (v α) 2 2 = v α ![2, 3, 4] ^ 2 := by
  rw [cip3]; simp (disch := decide) only [Fin.sum_univ_five, s.vs1, s.vs2, s.vz1, s.vz2, s.vz3 h, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]; ring
end

theorem wz (a b c : Fin 5) (h : 3 ≤ a ∨ 3 ≤ b ∨ 3 ≤ c) : w ![a, b, c] = 0 :=
  s.pw _ (by revert h; clear * -; revert a b c; decide)

/-! ## Einstein equations with the source terms evaluated -/
theorem einI {y : Fin 5} (hy : 3 ≤ y) : ric f y y = 1 / 2 * cip H H y y
    + 1 / 2 * (cip (F 2) (F 2) y y + nsq (F 4)) - 1 / 2 * ∑ α, t α + Λ := by
  have hm : y ∈ ({3, 4} : Finset (Fin 5)) := by clear * - hy; revert y; decide
  rw [s.B.ein y, s.G33 hy]
  have e : ∑ α, t α * ((if y = y then 1 else 0) - cip (v α) (v α) y y) = 0 := by
    refine sum_eq_zero fun α _ => ?_
    by_cases h : t α = 0
    · rw [h, zero_mul]
    · rw [s.v33 h hy, if_pos rfl, sub_self, mul_zero]
  simp only [if_pos hm] at e ⊢
  rw [e]; simp only [if_true]; ring

/-- The current of the set `α` is orthogonal to `e_x`: then its stress along `e_x` is `t α`. -/
theorem einP {x : Fin 5} (hx : x < 3) (h0 : ∀ α, t α * cip (v α) (v α) x x = 0) :
    ric f x x = 1 / 2 * cip H H x x + 1 / 2 * (cip (F 2) (F 2) x x + cip (F 4) (F 4) x x) - 1 / 2 * tO + Λ := by
  have hm : x ∉ ({3, 4} : Finset (Fin 5)) := by clear * - hx; revert x; decide
  rw [s.B.ein x]
  have e : ∑ α, t α * ((if x = x then 1 else 0) - cip (v α) (v α) x x) = ∑ α, t α := by
    refine sum_congr rfl fun α _ => ?_
    rw [if_pos rfl, mul_sub, h0, mul_one, sub_zero]
  simp only [if_neg hm] at e ⊢
  rw [e]; simp only [if_true]; ring

/-! ## `A^Y ≠ 0` -/
theorem noA3 (hL : 0 < Λ) (h1 : f 3 0 1 = 0) (h2 : f 3 0 2 = 0) (h3 : f 3 1 2 = 0) : False := by
  have r : ric f 3 3 = -(f 0 0 3 ^ 2 + f 1 1 3 ^ 2 + f 2 2 3 ^ 2 + f 4 3 4 ^ 2 + 1 / 2 * (f 0 1 3 + f 1 0 3) ^ 2
      + 1 / 2 * (f 0 2 3 + f 2 0 3) ^ 2 + 1 / 2 * (f 1 2 3 + f 2 1 3) ^ 2) := by
    unfold ric
    simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3, h1, h2, h3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]
    ring
  have e := s.einI (y := 3) (by decide)
  have ts : ∑ α, t α ≤ 0 := sum_nonpos fun α _ => s.tn α
  rw [r] at e
  have q1 := cip_self_nonneg H 3; have q2 := cip_self_nonneg (F 2) 3; have q3 := nsq_nonneg (F 4)
  linarith [sq_nonneg (f 0 0 3), sq_nonneg (f 1 1 3), sq_nonneg (f 2 2 3), sq_nonneg (f 4 3 4),
    sq_nonneg (f 0 1 3 + f 1 0 3), sq_nonneg (f 0 2 3 + f 2 0 3), sq_nonneg (f 1 2 3 + f 2 1 3)]

theorem noA4 (hL : 0 < Λ) (h1 : f 4 0 1 = 0) (h2 : f 4 0 2 = 0) (h3 : f 4 1 2 = 0) : False := by
  have r : ric f 4 4 = -(f 0 0 4 ^ 2 + f 1 1 4 ^ 2 + f 2 2 4 ^ 2 + f 3 3 4 ^ 2 + 1 / 2 * (f 0 1 4 + f 1 0 4) ^ 2
      + 1 / 2 * (f 0 2 4 + f 2 0 4) ^ 2 + 1 / 2 * (f 1 2 4 + f 2 1 4) ^ 2) := by
    unfold ric
    simp (disch := decide) only [Fin.sum_univ_five, s.an0, s.ans, s.z1, s.z2, s.z3, h1, h2, h3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_neg, neg_mul, neg_neg]
    ring
  have e := s.einI (y := 4) (by decide)
  have ts : ∑ α, t α ≤ 0 := sum_nonpos fun α _ => s.tn α
  rw [r] at e
  have q1 := cip_self_nonneg H 4; have q2 := cip_self_nonneg (F 2) 4; have q3 := nsq_nonneg (F 4)
  linarith [sq_nonneg (f 0 0 4), sq_nonneg (f 1 1 4), sq_nonneg (f 2 2 4), sq_nonneg (f 3 3 4),
    sq_nonneg (f 0 1 4 + f 1 0 4), sq_nonneg (f 0 2 4 + f 2 0 4), sq_nonneg (f 1 2 4 + f 2 1 4)]

end SysA
end QGdS
#print axioms QGdS.SysA.rotate
#print axioms QGdS.SysA.einP
#print axioms QGdS.SysA.noA4
