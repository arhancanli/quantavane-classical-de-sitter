import QGdSDualC

/-! # One set of O5-planes: `d² = 0`, `g₀` is abelian, plane rotations, central directions (written by gen/gen6.py) -/

namespace QGdS
open Finset
set_option maxHeartbeats 3000000

section dd
variable {n : ℕ} {f : Fin n → Fin n → Fin n → ℝ}

noncomputable def JJ (f : Fin n → Fin n → Fin n → ℝ) (A : Ten n 3) (i j k l m : Fin n) : ℝ :=
  ∑ u, ∑ w, f u i j * f w u k * A ![w, l, m]
noncomputable def SS (f : Fin n → Fin n → Fin n → ℝ) (A : Ten n 3) (i j k l m : Fin n) : ℝ :=
  ∑ u, ∑ w, f u i j * f w k l * A ![w, u, m]

/-- `d² = 0` on three-forms. -/
theorem dd3 (an : ∀ a b c, f a b c = -f a c b)
    (hj : ∀ e a b c, ∑ u, (f u a b * f e u c + f u b c * f e u a + f u c a * f e u b) = 0)
    {A : Ten n 3} (hA : Alt A) (a b c d e : Fin n) :
    dext f (dext f A : Ten n 4) ![a, b, c, d, e] = 0 := by
  have aT : Alt (dext f A : Ten n 4) := Alt.dext f A
  have E : ∀ i j k l m, ∑ u, f u i j * (dext f A : Ten n 4) ![u, k, l, m]
      = -(JJ f A i j k l m - JJ f A i j l k m + JJ f A i j m k l + SS f A i j k l m - SS f A i j k m l
        + SS f A i j l m k) := by
    intro i j k l m
    have h : ∀ u, f u i j * (dext f A : Ten n 4) ![u, k, l, m]
        = -∑ w, (f u i j * f w u k * A ![w, l, m] - f u i j * f w u l * A ![w, k, m]
          + f u i j * f w u m * A ![w, k, l] + f u i j * f w k l * A ![w, u, m]
          - f u i j * f w k m * A ![w, u, l] + f u i j * f w l m * A ![w, u, k]) := by
      intro u
      have := dext_three an hA u k l m
      rw [show (dext f A : Ten n 4) ![u, k, l, m] = _ from this, mul_neg, mul_sum]
      congr 1; exact sum_congr rfl fun w _ => by ring
    rw [sum_congr rfl fun u _ => h u, sum_neg_distrib]
    simp only [sum_add_distrib, sum_sub_distrib]; rfl
  have J3 : ∀ a b c l m, JJ f A a b c l m - JJ f A a c b l m + JJ f A b c a l m = 0 := by
    intro a b c l m
    have co : ∀ i j k, JJ f A i j k l m = ∑ w, (∑ u, f u i j * f w u k) * A ![w, l, m] := by
      intro i j k; unfold JJ; rw [sum_comm]
      exact sum_congr rfl fun w _ => (sum_mul _ _ _).symm
    rw [co, co, co, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun w _ => ?_
    have h := hj w a b c
    simp only [sum_add_distrib] at h
    have h2 : ∑ u, f u a c * f w u b = -∑ u, f u c a * f w u b := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun u _ => by rw [an u a c]; ring
    rw [h2]; linear_combination A ![w, l, m] * h
  have S2 : ∀ i j k l m, SS f A i j k l m + SS f A k l i j m = 0 := by
    intro i j k l m
    have : SS f A i j k l m = -SS f A k l i j m := by
      unfold SS; rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun u _ => by rw [hA.s3a w u m]; ring
    rw [this]; ring
  have h := dextA4 an aT a b c d e
  refine Eq.trans h ?_
  rw [E a b c d e]
  rw [E a c b d e]
  rw [E a d b c e]
  rw [E a e b c d]
  rw [E b c a d e]
  rw [E b d a c e]
  rw [E b e a c d]
  rw [E c d a b e]
  rw [E c e a b d]
  rw [E d e a b c]
  linear_combination J3 a b c d e - J3 a b d c e + J3 a b e c d + J3 a c d b e - J3 a c e b d + J3 a d e b c - J3 b c d a e + J3 b c e a d - J3 b d e a c + J3 c d e a b + S2 b c d e a - S2 b d c e a + S2 b e c d a - S2 a c d e b + S2 a d c e b - S2 a e c d b + S2 a b d e c - S2 a d b e c + S2 a e b d c - S2 a b c e d + S2 a c b e d - S2 a e b c d + S2 a b c d e - S2 a c b d e + S2 a d b c e

/-- `d(A ∧ B) = 0` for closed `A`, `B` of degrees 3 and 1. -/
theorem dw31 (an : ∀ a b c, f a b c = -f a c b) {A : Ten n 3} (hA : Alt A) (B : Ten n 1)
    (hdA : ∀ v, dext f A v = 0) (hdB : ∀ a b, ∑ u, f u a b * B ![u] = 0) (a b c d e : Fin n) :
    dext f (wedge A B : Ten n 4) ![a, b, c, d, e] = 0 := by
  have E : ∀ i j k l m, ∑ u, f u i j * (wedge A B : Ten n 4) ![u, k, l, m]
      = (∑ u, f u i j * A ![u, k, l]) * B ![m] - (∑ u, f u i j * A ![u, k, m]) * B ![l]
        + (∑ u, f u i j * A ![u, l, m]) * B ![k] := by
    intro i j k l m
    have h : ∀ u, f u i j * (wedge A B : Ten n 4) ![u, k, l, m] = f u i j * A ![u, k, l] * B ![m]
        - f u i j * A ![u, k, m] * B ![l] + f u i j * A ![u, l, m] * B ![k]
        - A ![k, l, m] * (f u i j * B ![u]) := by
      intro u
      rw [show (wedge A B : Ten n 4) ![u, k, l, m] = _ from wedgeA31 hA B u k l m]; ring
    rw [sum_congr rfl fun u _ => h u]
    simp only [sum_add_distrib, sum_sub_distrib]
    rw [← mul_sum, hdB, sum_mul, sum_mul, sum_mul]; ring
  have dX : ∀ a b c e, ∑ u, f u a b * A ![u, c, e] - ∑ u, f u a c * A ![u, b, e] + ∑ u, f u a e * A ![u, b, c]
      + ∑ u, f u b c * A ![u, a, e] - ∑ u, f u b e * A ![u, a, c] + ∑ u, f u c e * A ![u, a, b] = 0 := by
    intro a b c e
    have h := hdA ![a, b, c, e]
    rw [dext_three an hA, neg_eq_zero] at h
    simpa only [sum_add_distrib, sum_sub_distrib] using h
  refine Eq.trans (dextA4 an (Alt.wedge A B) a b c d e) ?_
  rw [E a b c d e]
  rw [E a c b d e]
  rw [E a d b c e]
  rw [E a e b c d]
  rw [E b c a d e]
  rw [E b d a c e]
  rw [E b e a c d]
  rw [E c d a b e]
  rw [E c e a b d]
  rw [E d e a b c]
  linear_combination (-1 : ℝ) * (B ![e] * dX a b c d - B ![d] * dX a b c e + B ![c] * dX a b d e - B ![b] * dX a c d e + B ![a] * dX b c d e)
end dd

/-! ## Plane rotations -/

/-- Rotation in the plane `(e_i, e_j)`. -/
def giv (i j : Fin 6) (c s : ℝ) : Fin 6 → Fin 6 → ℝ := fun a x =>
  if a = i then (if x = i then c else if x = j then s else 0)
  else if a = j then (if x = i then -s else if x = j then c else 0) else if a = x then 1 else 0

def mix (i j : Fin 6) (c s : ℝ) (g : Fin 6 → ℝ) (a : Fin 6) : ℝ :=
  if a = i then c * g i + s * g j else if a = j then -s * g i + c * g j else g a

theorem sum_giv {i j : Fin 6} (hij : i ≠ j) (c s : ℝ) (g : Fin 6 → ℝ) (a) :
    ∑ x, giv i j c s a x * g x = mix i j c s g a := by
  have key : ∀ p q : ℝ, ∑ x, (if x = i then p else if x = j then q else 0) * g x = p * g i + q * g j := by
    intro p q
    have : ∀ x, (if x = i then p else if x = j then q else 0) * g x
        = (if x = i then p * g i else 0) + (if x = j then q * g j else 0) := by
      intro x
      by_cases h1 : x = i
      · rw [if_pos h1, if_pos h1, if_neg (fun h => hij (h1.symm.trans h)), h1]; ring
      · by_cases h2 : x = j
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, h2]; ring
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; ring
    rw [sum_congr rfl fun x _ => this x, sum_add_distrib]; simp
  unfold giv mix
  by_cases h1 : a = i
  · simp only [if_pos h1]; exact key c s
  · by_cases h2 : a = j
    · simp only [if_neg h1, if_pos h2]; exact key (-s) c
    · simp only [if_neg h1, if_neg h2]; simp

theorem giv_symm {i j : Fin 6} (hij : i ≠ j) (c s : ℝ) (a x) : giv i j c s a x = giv i j c (-s) x a := by
  unfold giv
  by_cases h1 : a = i <;> by_cases h2 : a = j <;> by_cases h3 : x = i <;> by_cases h4 : x = j <;>
    simp_all [eq_comm]

theorem giv_row {i j : Fin 6} (hij : i ≠ j) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (a b) :
    ∑ x, giv i j c s a x * giv i j c s b x = if a = b then 1 else 0 := by
  have hji := hij.symm
  rw [sum_giv hij]
  unfold mix giv
  by_cases h1 : a = i
  · subst h1
    by_cases h3 : b = a
    · subst h3; simp [hji]; linarith
    · by_cases h4 : b = j
      · subst h4; simp [hij, hji]; ring
      · simp [h3, h4, Ne.symm h3]
  · by_cases h2 : a = j
    · subst h2
      by_cases h3 : b = i
      · subst h3; simp [hij, hji]; ring
      · by_cases h4 : b = a
        · subst h4; simp [hij, hji]; linarith
        · simp [h3, h4, hij, hji, Ne.symm h4]
    · by_cases h3 : b = i
      · subst h3; simp [h1, h2]
      · by_cases h4 : b = j
        · subst h4; simp [h1, h2, hji]
        · simp [h1, h2, h3, h4, eq_comm]

theorem orth_giv {i j : Fin 6} (hij : i ≠ j) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : Orth (giv i j c s) := by
  refine ⟨fun b x => ?_, giv_row hij h⟩
  have := giv_row (c := c) (s := -s) hij (by rw [neg_sq]; exact h) b x
  rw [← this]
  exact sum_congr rfl fun a _ => by rw [giv_symm hij c s a b, giv_symm hij c s a x]

theorem rot1 (R : Fin 6 → Fin 6 → ℝ) (A : Ten 6 1) (a) : rot R A ![a] = ∑ x, R a x * A ![x] := by
  unfold rot; simp only [sum_cons (q := 0)]; simp; rfl
theorem rot3 (R : Fin 6 → Fin 6 → ℝ) (A : Ten 6 3) (a b c) :
    rot R A ![a, b, c] = ∑ x, R a x * ∑ y, R b y * ∑ z, R c z * A ![x, y, z] := by
  unfold rot
  simp only [sum_cons (q := 2), sum_cons (q := 1), sum_cons (q := 0), mul_sum]
  simp only [Fin.prod_univ_three, univ_unique, sum_singleton]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  show R a x * R b y * R c z * A ![x, y, z] = _
  ring

theorem rot1_giv {i j : Fin 6} (hij : i ≠ j) (c s : ℝ) (A : Ten 6 1) (a) :
    rot (giv i j c s) A ![a] = mix i j c s (fun x => A ![x]) a := by rw [rot1, sum_giv hij]
theorem rot3_giv {i j : Fin 6} (hij : i ≠ j) (c s : ℝ) (A : Ten 6 3) (a b d) : rot (giv i j c s) A ![a, b, d]
    = mix i j c s (fun x => mix i j c s (fun y => mix i j c s (fun z => A ![x, y, z]) d) b) a := by
  rw [rot3]; simp only [sum_giv hij]
theorem rotf_giv {i j : Fin 6} (hij : i ≠ j) (c s : ℝ) (f : Fin 6 → Fin 6 → Fin 6 → ℝ) (a b d) :
    rotf (giv i j c s) f a b d
    = mix i j c s (fun x => mix i j c s (fun y => mix i j c s (fun z => f x y z) d) b) a :=
  rot3_giv hij c s (ften f) a b d

theorem ang (p q : ℝ) (h : p ≠ 0 ∨ q ≠ 0) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ -s * p + c * q = 0 ∧ c * p + s * q ≠ 0 := by
  have hr : 0 < p ^ 2 + q ^ 2 := by
    rcases h with h | h
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg q]
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg p]
  have h0 : Real.sqrt (p ^ 2 + q ^ 2) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have h2 : Real.sqrt (p ^ 2 + q ^ 2) ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt hr.le
  refine ⟨p / Real.sqrt (p ^ 2 + q ^ 2), q / Real.sqrt (p ^ 2 + q ^ 2), ?_, ?_, ?_⟩
  · rw [div_pow, div_pow, h2, ← add_div, div_self hr.ne']
  · field_simp; ring
  · have : p / Real.sqrt (p ^ 2 + q ^ 2) * p + q / Real.sqrt (p ^ 2 + q ^ 2) * q
        = (p ^ 2 + q ^ 2) / Real.sqrt (p ^ 2 + q ^ 2) := by field_simp
    rw [this]; exact div_ne_zero hr.ne' h0

theorem ang' (p q : ℝ) : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ -s * p + c * q = 0 := by
  by_cases h : p ≠ 0 ∨ q ≠ 0
  · obtain ⟨c, s, h1, h2, _⟩ := ang p q h; exact ⟨c, s, h1, h2⟩
  · push Not at h; exact ⟨1, 0, by norm_num, by rw [h.1, h.2]; ring⟩

variable {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F : (q : ℕ) → Ten 6 q}
  {J : (q : ℕ) → Ten 6 q} {Λ t : ℝ}

theorem Sys5.giv (s : Sys5 {4, 5} f H F J Λ t) {i j : Fin 6} (hij : i ≠ j)
    (hI : i ∈ ({4, 5} : Finset (Fin 6)) ↔ j ∈ ({4, 5} : Finset (Fin 6))) {c z : ℝ} (h : c ^ 2 + z ^ 2 = 1) :
    Sys5 {4, 5} (rotf (giv i j c z) f) (rot (giv i j c z) H) (fun q => rot (giv i j c z) (F q))
      (fun q => rot (giv i j c z) (J q)) Λ t := by
  refine s.rotate (orth_giv hij h) fun a b => ?_
  by_cases ha : a = i
  · by_cases hb : b = i
    · left; rw [ha, hb]
    · by_cases hb' : b = j
      · left; rw [ha, hb']; exact hI
      · right; unfold QGdS.giv; rw [if_pos ha, if_neg hb, if_neg hb']
  · by_cases ha' : a = j
    · by_cases hb : b = i
      · left; rw [ha', hb]; exact hI.symm
      · by_cases hb' : b = j
        · left; rw [ha', hb']
        · right; unfold QGdS.giv; rw [if_neg ha, if_pos ha', if_neg hb, if_neg hb']
    · by_cases hab : a = b
      · left; rw [hab]
      · right; unfold QGdS.giv; rw [if_neg ha, if_neg ha', if_neg hab]

namespace Sys5

/-! ## Central directions -/
section
variable {I : Finset (Fin 6)} (s : Sys5 I f H F J Λ t)
include s

/-- Lemma 5: a frame vector of `P` is not central. -/
theorem noP (hL : 0 < Λ) {j} (hj : j ∉ I) (h1 : F 1 ![j] = 0) (h : ∀ a b, f a j b = 0) : False := by
  obtain ⟨t1, t2⟩ := s.traces
  have r : 0 ≤ ric f j j := by
    unfold ric; simp only [h]
    have : 0 ≤ ∑ b, ∑ c, f j b c * f j b c := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
    simp; linarith
  rw [s.ein j j, if_pos rfl, if_neg hj, cip1, h1] at r
  linarith [cip_le s.E.altH j, cip_le (s.E.altF 3) j, cip_le (s.E.altF 5) j, nsq_nonneg H,
    nsq_nonneg (F 3), nsq_nonneg (F 5)]

/-- `A^Y ≠ 0` for a frame vector `Y` of `g₀`. -/
theorem noA (hL : 0 < Λ) {j} (hj : j ∈ I) (h1 : F 1 ![j] = 0) (h : ∀ a b, f j a b = 0) : False := by
  obtain ⟨t1, t2⟩ := s.traces
  have r : ric f j j = -(1 / 4) * ∑ a, ∑ c, (f a j c + f c j a) ^ 2 := by
    unfold ric
    have : ∑ a, ∑ c, (f a j c + f c j a) ^ 2 = 2 * ∑ a, ∑ c, f a j c * f c j a
        + 2 * ∑ a, ∑ c, f a j c * f a j c := by
      have e : ∑ a, ∑ c, f c j a * f c j a = ∑ a, ∑ c, f a j c * f a j c := sum_comm
      calc _ = ∑ a, ∑ c, f c j a * f c j a + ∑ a, ∑ c, f a j c * f a j c
            + 2 * ∑ a, ∑ c, f a j c * f c j a := by
            simp only [mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
        _ = _ := by rw [e]; ring
    rw [this]; simp [h]; ring
  have r2 : 0 ≤ ∑ a, ∑ c, (f a j c + f c j a) ^ 2 := sum_nonneg fun a _ => sum_nonneg fun c _ => sq_nonneg _
  have e := s.ein j j
  rw [r, if_pos rfl, if_pos hj, cip1, h1] at e
  linarith [cip_self_nonneg H j, cip_self_nonneg (F 3) j, cip_self_nonneg (F 5) j]
end

/-! ## `g₀` is abelian -/
variable (s : Sys5 {4, 5} f H F J Λ t)
include s

theorem altJ4 : Alt (J 4) := by
  have : J 4 = fun v => dext f (F 3) v - wedge H (F 1) v := funext fun v => (s.E.bi3 v).symm
  rw [this]; exact alt_sub (Alt.dext f (F 3)) (Alt.wedge H (F 1))

theorem dJ4 (a b c d e) : dext f (J 4) ![a, b, c, d, e] = 0 := by
  have h1 := dd3 s.E.anti s.E.jac (s.E.altF 3) a b c d e
  have h2 := dw31 s.E.anti s.E.altH (F 1) s.E.dH s.d1 a b c d e
  have k : ∀ i j k l m, ∑ u, f u i j * J 4 ![u, k, l, m] = ∑ u, f u i j * (dext f (F 3) : Ten 6 4) ![u, k, l, m]
      - ∑ u, f u i j * (wedge H (F 1) : Ten 6 4) ![u, k, l, m] := by
    intro i j k l m
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_sub]; congr 1; exact (s.E.bi3 ![u, k, l, m]).symm
  have a1 := dextA4 s.E.anti (Alt.dext f (F 3) : Alt (dext f (F 3) : Ten 6 4)) a b c d e
  have a2 := dextA4 s.E.anti (Alt.wedge H (F 1) : Alt (wedge H (F 1) : Ten 6 4)) a b c d e
  rw [dextA4 s.E.anti s.altJ4]
  simp only [k]
  have b1 := a1.symm.trans h1
  have b2 := a2.symm.trans h2
  linear_combination b1 - b2

theorem J4_0123 : J 4 ![0, 1, 2, 3] ^ 2 = t ^ 2 := by rw [← top4 s.altJ4 s.J4, s.J4n]

/-- `tr N_a = 0`. -/
theorem tr4 (ht : t ≠ 0) {x : Fin 6} (hx : x ∈ ({4, 5} : Finset (Fin 6))) :
    f 0 0 x + f 1 1 x + f 2 2 x + f 3 3 x = 0 := by
  have h := s.dJ4 0 1 2 3 x
  have aJ := s.altJ4
  have h0 : J 4 ![0, 1, 2, 3] ≠ 0 := by
    intro h0; have := s.J4_0123; rw [h0] at this
    exact ht (pow_eq_zero_iff (two_ne_zero)|>.1 (by rw [← this]; ring))
  have z : ∀ a b c, J 4 ![a, b, c, x] = 0 := fun a b c => s.J4 _ ⟨3, hx⟩
  have z4 : ∀ b c d, J 4 ![4, b, c, d] = 0 := fun b c d => s.J4 _ ⟨0, by simp⟩
  have z5 : ∀ b c d, J 4 ![5, b, c, d] = 0 := fun b c d => s.J4 _ ⟨0, by simp⟩
  have r1 : ∀ a c d, J 4 ![a, a, c, d] = 0 := fun a c d => aJ.eq_zero (i := 0) (j := 1) (by decide) rfl
  have r2 : ∀ a b d, J 4 ![a, b, a, d] = 0 := fun a b d => aJ.eq_zero (i := 0) (j := 2) (by decide) rfl
  have r3 : ∀ a b c, J 4 ![a, b, c, a] = 0 := fun a b c => aJ.eq_zero (i := 0) (j := 3) (by decide) rfl
  have p1 : J 4 ![1, 0, 2, 3] = -J 4 ![0, 1, 2, 3] := aJ.s4a _ _ _ _
  have p2 : J 4 ![2, 0, 1, 3] = J 4 ![0, 1, 2, 3] := by rw [aJ.s4a 2 0 1 3, aJ.s4b 0 2 1 3]; ring
  have p3 : J 4 ![3, 0, 1, 2] = -J 4 ![0, 1, 2, 3] := by
    rw [aJ.s4a 3 0 1 2, aJ.s4b 0 3 1 2, aJ.s4c 0 1 3 2]; ring
  rw [dextA4 s.E.anti aJ] at h
  simp only [Fin.sum_univ_six, z, z4, z5, r1, r2, r3, p1, p2, p3, mul_zero, add_zero, zero_add, sub_zero,
    zero_sub] at h
  refine (mul_eq_zero.1 (?_ : J 4 ![0, 1, 2, 3] * _ = 0)).resolve_left h0
  linear_combination h

theorem ab45 (ht : t ≠ 0) : f 4 4 5 = 0 ∧ f 5 4 5 = 0 := by
  have h4 := s.tr4 ht (x := 4) (by decide); have h5 := s.tr4 ht (x := 5) (by decide)
  have u4 := s.E.unim 4; have u5 := s.E.unim 5
  rw [Fin.sum_univ_six] at u4 u5
  have e4 : f 4 4 4 = 0 := by linarith [s.E.anti 4 4 4]
  have e5 : f 5 5 5 = 0 := by linarith [s.E.anti 5 5 5]
  exact ⟨by linarith, by linarith [s.E.anti 5 5 4]⟩

end Sys5
end QGdS
#print axioms QGdS.dd3
#print axioms QGdS.Sys5.giv
#print axioms QGdS.Sys5.noP
#print axioms QGdS.Sys5.noA
#print axioms QGdS.Sys5.ab45
