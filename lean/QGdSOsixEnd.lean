import QGdSOsixVar
import QGdSNfOf

/-! # Theorem 2 (O6-planes): the algebra of a solution with `d = 4`, `Λ > 0` and one set of O6-planes/D6-branes

The Killing form is nondegenerate, so the Lie algebra is semisimple; its signature is (0,6), (3,3) or (4,2). -/

namespace QGdS
open Finset
set_option maxHeartbeats 4000000

/-- The bracket of two vectors. -/
def brk (f : Fin 6 → Fin 6 → Fin 6 → ℝ) (u v : Fin 6 → ℝ) (a : Fin 6) : ℝ := ∑ y, ∑ z, u y * v z * f a y z

theorem brk_anti {f : Fin 6 → Fin 6 → Fin 6 → ℝ} (an : ∀ a b c, f a b c = -f a c b) (u v a) : brk f u v a = -brk f v u a := by
  unfold brk
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_neg_distrib]; exact sum_congr rfl fun z _ => by rw [an a z y]; ring

/-- Jacobi identity in a new basis, from `d² = 0` on one-forms. -/
theorem jac_gl {f g : Fin 6 → Fin 6 → Fin 6 → ℝ} {R P : Fin 6 → Fin 6 → ℝ} (h : Inv R P) (hH : Hom f g R)
    (an : ∀ a b c, f a b c = -f a c b) (an' : ∀ a b c, g a b c = -g a c b)
    (jac : ∀ e a b c, ∑ u, (f u a b * f e u c + f u b c * f e u a + f u c a * f e u b) = 0) (e a b c) :
    ∑ u, (g u a b * g e u c + g u b c * g e u a + g u c a * g e u b) = 0 := by
  have dd : ∀ (f : Fin 6 → Fin 6 → Fin 6 → ℝ), (∀ a b c, f a b c = -f a c b) → ∀ (A : Ten 6 1) (a b c),
      dext f (dext f A : Ten 6 2) ![a, b, c]
        = ∑ e, A ![e] * ∑ u, (f u a b * f e u c + f u b c * f e u a + f u c a * f e u b) := by
    intro f an A a b c
    rw [dext_two an]
    have e1 : ∀ x y, (dext f A : Ten 6 2) ![x, y] = -∑ e, f e x y * A ![e] := fun x y => dext_one an A x y
    simp only [e1, mul_sum]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    simp only [mul_neg, mul_sum]
    rw [← sum_neg_distrib, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun e _ => by ring
  obtain ⟨A', hA'⟩ : ∃ A' : Ten 6 1, ∀ v, A' v = if v 0 = e then 1 else 0 := ⟨_, fun _ => rfl⟩
  have rA : rot R (rot P A') = A' := funext (rot_inv' h.symm A')
  have h1 : dext g (dext g A' : Ten 6 2) ![a, b, c] = 0 := by
    have e1 : (dext g A' : Ten 6 2) = rot R (dext f (rot P A') : Ten 6 2) := by
      refine funext fun v => ?_
      have := dext_gl hH (rot P A') v
      rw [rA] at this; exact this
    rw [e1]
    refine (dext_gl (m := 1) hH _ _).trans ?_
    have z : (dext f (dext f (rot P A') : Ten 6 2) : Ten 6 3) = 0 := by
      funext v
      have ev : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
      rw [ev]
      exact (dd f an _ _ _ _).trans (sum_eq_zero fun e _ => by rw [jac, mul_zero])
    exact (congrArg (fun X : Ten 6 3 => rot R X ![a, b, c]) z).trans (rot_zero _)
  rw [dd g an' A' a b c] at h1
  simp only [hA'] at h1
  simpa using h1

/-- A basis in which the algebra is `nf q0 q1 q2`. -/
theorem exists_normal {D : Config 6} (hD : D.IsSolution) {I : Finset (Fin 6)} (hI : I.card = 3)
    (h : ∀ J, J ≠ I → D.t J = 0) (hL : 0 < D.Λ) : ∃ R P : Fin 6 → Fin 6 → ℝ, ∃ q0 q1 q2 : ℝ, Inv R P ∧
      Hom D.f (nf q0 q1 q2) R ∧ ∀ a b, (a ∈ ({3, 4, 5} : Finset (Fin 6)) ↔ b ∈ I) ∨ R a b = 0 := by
  have hC := hD.toCore
  have an := hC.anti
  have hc : (Iᶜ).card = 3 := by rw [card_compl, hI]; rfl
  have T : ∑ J, D.t J = D.t I := sum_eq_single I (fun J _ hJ => h J hJ) (by simp)
  have hF : 0 ≤ D.F2 := sum_nonneg fun q _ => nsq_nonneg _
  have L1 := hC.L1
  rw [T] at L1
  have hO : D.O I := by by_contra h'; linarith [hC.dbrane _ h']
  have pf := hC.projf I hO
  have lg : ∀ (I : Finset (Fin 6)) (a b c : Fin 6), legs I ![a, b, c] = (if a ∈ I then 0 else 1) + (if b ∈ I then 0 else 1)
      + (if c ∈ I then 0 else 1) := fun I a b c => by
    unfold legs; rw [Fin.sum_univ_three]; rfl
  obtain ⟨xs, hxs⟩ : ∃ xs : Fin 3 → Fin 6, xs = ⇑((Iᶜ).orderEmbOfFin hc) := ⟨_, rfl⟩
  have xm : ∀ i, xs i ∉ I := fun i => by rw [hxs]; exact mem_compl.1 (orderEmbOfFin_mem (Iᶜ) hc i)
  have xsurj : ∀ a, a ∉ I → ∃ i, xs i = a := by
    intro a ha
    have : a ∈ Set.range ((Iᶜ).orderEmbOfFin hc) := by rw [range_orderEmbOfFin]; simpa using ha
    rw [hxs]; exact this
  -- an orthogonal basis of `g₁` for the Killing form
  obtain ⟨S, S', hS, hdiag⟩ := diag3 (B := fun i j => kill D.f (xs i) (xs j)) (fun i j => kill_symm _ _)
  obtain ⟨V, hV⟩ : ∃ V : Fin 3 → Fin 6 → ℝ, ∀ i a, V i a = ∑ j, S i j * (if a = xs j then 1 else 0) := ⟨_, fun _ _ => rfl⟩
  have V0 : ∀ i a, a ∈ I → V i a = 0 := by
    intro i a ha; rw [hV]
    refine sum_eq_zero fun j _ => ?_
    have hne : a ≠ xs j := fun e => xm j (e ▸ ha)
    rw [if_neg hne, mul_zero]
  have sumV : ∀ i (φ : Fin 6 → ℝ), ∑ a, V i a * φ a = ∑ j, S i j * φ (xs j) := by
    intro i φ
    simp only [hV, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have : ∀ a, S i j * (if a = xs j then 1 else 0) * φ a = if a = xs j then S i j * φ a else 0 := fun a => by
      split_ifs <;> ring
    rw [sum_congr rfl fun a _ => this a, sum_ite_eq', if_pos (mem_univ _)]
  have VV : ∀ i j (K : Fin 6 → Fin 6 → ℝ), ∑ y, ∑ z, V i y * V j z * K y z = ∑ a, ∑ b, S i a * S j b * K (xs a) (xs b) := by
    intro i j K
    have e1 : ∑ y, ∑ z, V i y * V j z * K y z = ∑ y, V i y * ∑ z, V j z * K y z := by
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
    rw [e1, sumV i (fun y => ∑ z, V j z * K y z)]
    refine sum_congr rfl fun a _ => ?_
    simp only [sumV j (fun z => K (xs a) z)]
    rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
  have br0 : ∀ i j a, a ∉ I → brk D.f (V i) (V j) a = 0 := by
    intro i j a ha
    refine sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
    by_cases hy : y ∈ I
    · rw [V0 i y hy]; ring
    by_cases hz : z ∈ I
    · rw [V0 j z hz]; ring
    rw [pf a y z (by rw [lg]; simp only [ha, hy, hz, if_false]; decide)]; ring
  -- the new basis
  obtain ⟨R, hR⟩ : ∃ R : Fin 6 → Fin 6 → ℝ, R = ![V 0, V 1, V 2, brk D.f (V 1) (V 2), brk D.f (V 2) (V 0), brk D.f (V 0) (V 1)] :=
    ⟨_, rfl⟩
  have R0 : R 0 = V 0 := by rw [hR]; rfl
  have R1 : R 1 = V 1 := by rw [hR]; rfl
  have R2 : R 2 = V 2 := by rw [hR]; rfl
  have R3 : R 3 = brk D.f (V 1) (V 2) := by rw [hR]; rfl
  have R4 : R 4 = brk D.f (V 2) (V 0) := by rw [hR]; rfl
  have R5 : R 5 = brk D.f (V 0) (V 1) := by rw [hR]; rfl
  have hb : ∀ a b, (a ∈ ({3, 4, 5} : Finset (Fin 6)) ↔ b ∈ I) ∨ R a b = 0 := by
    intro a b
    have low : ∀ (a : Fin 6) i, a ∉ ({3, 4, 5} : Finset (Fin 6)) → R a = V i →
        (a ∈ ({3, 4, 5} : Finset (Fin 6)) ↔ b ∈ I) ∨ R a b = 0 := by
      intro a i ha e
      by_cases hbI : b ∈ I
      · right; rw [e]; exact V0 i b hbI
      · left; exact iff_of_false ha hbI
    have high : ∀ (a : Fin 6) i j, a ∈ ({3, 4, 5} : Finset (Fin 6)) → R a = brk D.f (V i) (V j) →
        (a ∈ ({3, 4, 5} : Finset (Fin 6)) ↔ b ∈ I) ∨ R a b = 0 := by
      intro a i j ha e
      by_cases hbI : b ∈ I
      · left; exact iff_of_true ha hbI
      · right; rw [e]; exact br0 i j b hbI
    fin_cases a
    exacts [low 0 0 (by decide) R0, low 1 1 (by decide) R1, low 2 2 (by decide) R2, high 3 1 2 (by decide) R3,
      high 4 2 0 (by decide) R4, high 5 0 1 (by decide) R5]
  -- it is a basis, by `[g₁, g₁] = g₀`
  have hker : ∀ Y : Fin 6 → ℝ, (∀ b, ∑ x, R b x * Y x = 0) → ∀ x, Y x = 0 := by
    intro Y hY
    have y0 := hY 0; have y1 := hY 1; have y2 := hY 2; have y3 := hY 3; have y4 := hY 4; have y5 := hY 5
    rw [R0, sumV] at y0; rw [R1, sumV] at y1; rw [R2, sumV] at y2
    rw [R3] at y3; rw [R4] at y4; rw [R5] at y5
    have a1 : ∀ i : Fin 3, ∑ j, S i j * Y (xs j) = 0 := by
      intro i; fin_cases i
      exacts [y0, y1, y2]
    have a2 : ∀ j, Y (xs j) = 0 := by
      intro j
      have e : ∑ i, S' j i * ∑ k, S i k * Y (xs k) = Y (xs j) := by
        simp only [mul_sum]; rw [sum_comm]
        have : ∀ k, ∑ i, S' j i * (S i k * Y (xs k)) = (if j = k then 1 else 0) * Y (xs k) := by
          intro k; rw [← hS.r, sum_mul]; exact sum_congr rfl fun i _ => by ring
        simp [this]
      rw [← e]; simp [a1]
    have a3 : ∀ a, a ∉ I → Y a = 0 := fun a ha => by obtain ⟨i, rfl⟩ := xsurj a ha; exact a2 i
    obtain ⟨ω, hω⟩ : ∃ ω : Fin 3 → Fin 3 → ℝ, ∀ i j, ω i j = ∑ a, Y a * D.f a (xs i) (xs j) := ⟨_, fun _ _ => rfl⟩
    have a4 : ∀ i j, ∑ a, ∑ b, S i a * S j b * ω a b = ∑ x, brk D.f (V i) (V j) x * Y x := by
      intro i j
      have e1 : ∀ x, brk D.f (V i) (V j) x * Y x = ∑ a, ∑ b, S i a * S j b * (Y x * D.f x (xs a) (xs b)) := by
        intro x; unfold brk; rw [VV i j (fun y z => D.f x y z), sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_mul]; exact sum_congr rfl fun b _ => by ring
      simp only [hω, mul_sum, e1]
      rw [comm3]
    have sw : ∀ i j, ∑ x, brk D.f (V i) (V j) x * Y x = -∑ x, brk D.f (V j) (V i) x * Y x := by
      intro i j; rw [← sum_neg_distrib]; exact sum_congr rfl fun x _ => by rw [brk_anti an]; ring
    have a5 : ∀ i j, ∑ x, brk D.f (V i) (V j) x * Y x = 0 := by
      have dg : ∀ i, ∑ x, brk D.f (V i) (V i) x * Y x = 0 := fun i => by linarith [sw i i]
      have z10 : ∑ x, brk D.f (V 1) (V 0) x * Y x = 0 := by rw [sw, y5, neg_zero]
      have z02 : ∑ x, brk D.f (V 0) (V 2) x * Y x = 0 := by rw [sw, y4, neg_zero]
      have z21 : ∑ x, brk D.f (V 2) (V 1) x * Y x = 0 := by rw [sw, y3, neg_zero]
      intro i j; fin_cases i <;> fin_cases j
      exacts [dg 0, y5, z02, z10, dg 1, y3, y4, z21, dg 2]
    have a6 : ∀ i j, ω i j = 0 := by
      intro i j
      have := rot_inj hS (A := fun u : Fin 2 → Fin 3 => ω (u 0) (u 1)) (B := 0) (fun v => by
        have ev : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
        rw [rot_zero, ev, rot_two]
        exact (a4 (v 0) (v 1)).trans (a5 _ _)) ![i, j]
      exact this
    by_contra hne
    push Not at hne
    obtain ⟨x0, hx0⟩ := hne
    have hN : 0 < ∑ a, Y a ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x0, mem_univ _, by positivity⟩
    obtain ⟨i, j, hi, hj, hij⟩ := o6_full hD hI h hL (Y := fun a => (Real.sqrt (∑ a, Y a ^ 2))⁻¹ * Y a) (by
        have : ∀ a, ((Real.sqrt (∑ a, Y a ^ 2))⁻¹ * Y a) ^ 2 = (∑ a, Y a ^ 2)⁻¹ * Y a ^ 2 := fun a => by
          rw [mul_pow, inv_pow, Real.sq_sqrt hN.le]
        rw [sum_congr rfl fun a _ => this a, ← mul_sum, inv_mul_cancel₀ hN.ne'])
      (fun a ha => by rw [a3 a ha, mul_zero])
    apply hij
    obtain ⟨i', rfl⟩ := xsurj i hi
    obtain ⟨j', rfl⟩ := xsurj j hj
    have : ∑ a, (Real.sqrt (∑ a, Y a ^ 2))⁻¹ * Y a * D.f a (xs i') (xs j') = (Real.sqrt (∑ a, Y a ^ 2))⁻¹ * ω i' j' := by
      rw [hω, mul_sum]; exact sum_congr rfl fun a _ => by ring
    exact this.trans (by rw [a6, mul_zero])
  obtain ⟨P, hRP⟩ := exists_inv hker
  -- structure constants in the new basis
  obtain ⟨g, hg⟩ : ∃ g : Fin 6 → Fin 6 → Fin 6 → ℝ, ∀ a b c, g a b c = ∑ x, P x a * brk D.f (R b) (R c) x := ⟨_, fun _ _ _ => rfl⟩
  have hH : Hom D.f g R := by
    intro b c x
    simp only [hg, sum_mul]
    rw [sum_comm]
    have : ∀ x', ∑ a, P x' a * brk D.f (R b) (R c) x' * R a x = (if x' = x then 1 else 0) * brk D.f (R b) (R c) x' := by
      intro x'; rw [← hRP.r, sum_mul]; exact sum_congr rfl fun a _ => by ring
    simp only [this]
    simp [brk]
  have an' : ∀ a b c, g a b c = -g a c b := by
    intro a b c; rw [hg, hg, ← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by rw [brk_anti an (R b) (R c)]; ring
  have bR : ∀ a b c d, brk D.f (R b) (R c) = R d → g a b c = if a = d then 1 else 0 := by
    intro a b c d e
    rw [hg, e]
    exact (sum_congr rfl fun x _ => mul_comm _ _).trans ((hRP.l d a).trans (if_congr eq_comm rfl rfl))
  have hP : ∀ x a, (a ∈ ({3, 4, 5} : Finset (Fin 6)) ↔ x ∈ I) ∨ P x a = 0 := by
    intro x a
    have e1 : ∑ b, P x b * (if b ∈ ({3, 4, 5} : Finset (Fin 6)) then 1 else 0) * ∑ z, R b z * P z a
        = P x a * (if a ∈ ({3, 4, 5} : Finset (Fin 6)) then 1 else 0) := by
      rw [sum_eq_single a]
      · rw [hRP.l, if_pos rfl, mul_one]
      · intro b _ hb'; rw [hRP.l, if_neg hb', mul_zero]
      · intro ha; exact absurd (mem_univ a) ha
    have e2 : ∑ b, P x b * (if b ∈ ({3, 4, 5} : Finset (Fin 6)) then 1 else 0) * ∑ z, R b z * P z a
        = (if x ∈ I then 1 else 0) * P x a := by
      have e3 : ∀ b z, P x b * (if b ∈ ({3, 4, 5} : Finset (Fin 6)) then 1 else 0) * (R b z * P z a)
          = P x b * R b z * ((if z ∈ I then 1 else 0) * P z a) := by
        intro b z
        rcases hb b z with e | e
        · by_cases hz : z ∈ I
          · rw [if_pos hz, if_pos (e.2 hz)]; ring
          · rw [if_neg hz, if_neg fun k => hz (e.1 k)]; ring
        · rw [e]; ring
      simp only [mul_sum, e3]
      rw [sum_comm]
      simp only [← sum_mul, hRP.r]
      simp
    rw [e1] at e2
    by_cases ha : a ∈ ({3, 4, 5} : Finset (Fin 6)) <;> by_cases hx : x ∈ I
    · left; exact iff_of_true ha hx
    · right; rw [if_pos ha, if_neg hx] at e2; linarith
    · right; rw [if_neg ha, if_pos hx] at e2; linarith
    · left; exact iff_of_false ha hx
  have pz : ∀ a b c, Odd (legs ({3, 4, 5} : Finset (Fin 6)) ![a, b, c]) → g a b c = 0 := by
    intro a b c hh
    rw [hg]
    refine sum_eq_zero fun x _ => ?_
    unfold brk; rw [mul_sum]
    refine sum_eq_zero fun y _ => ?_
    rw [mul_sum]
    refine sum_eq_zero fun z _ => ?_
    rcases hP x a with e1 | e1
    · rcases hb b y with e2 | e2
      · rcases hb c z with e3 | e3
        · have k : legs I ![x, y, z] = legs ({3, 4, 5} : Finset (Fin 6)) ![a, b, c] := by
            rw [lg, lg, if_congr e1 rfl rfl, if_congr e2 rfl rfl, if_congr e3 rfl rfl]
          rw [pf x y z (by rw [k]; exact hh)]; ring
        · rw [e3]; ring
      · rw [e2]; ring
    · rw [e1]; ring
  have un : ∀ b, ∑ a, g a a b = 0 := by
    intro b
    have e1 : ∀ a, g a a b = ∑ x, ∑ y, P x a * R a y * ∑ z, R b z * D.f x y z := by
      intro a; rw [hg]; unfold brk; simp only [mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
    have e2 : ∑ a, g a a b = ∑ x, ∑ y, (∑ a, P x a * R a y) * ∑ z, R b z * D.f x y z := by
      rw [sum_congr rfl fun a _ => e1 a, sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun y _ => by rw [sum_mul]
    have e3 : ∑ x, ∑ y, (∑ a, P x a * R a y) * ∑ z, R b z * D.f x y z = ∑ x, ∑ z, R b z * D.f x x z := by
      refine sum_congr rfl fun x _ => ?_
      simp only [hRP.r]; simp
    rw [e2, e3, sum_comm]
    refine sum_eq_zero fun z _ => ?_
    rw [← mul_sum, hC.unim z, mul_zero]
  have jac' := jac_gl hRP hH an an' hC.jac
  have hk : ∀ i j a b, R a = V i → R b = V j → i ≠ j → kill g a b = 0 := by
    intro i j a b ha hb' hij
    rw [kill_gl hRP hH, ha, hb', VV]; exact hdiag i j hij
  obtain ⟨q0, q1, q2, e⟩ := nf_of an' jac' un pz
    (fun a => bR a 0 1 5 (by rw [R0, R1, R5])) (fun a => bR a 1 2 3 (by rw [R1, R2, R3])) (fun a => bR a 2 0 4 (by rw [R2, R0, R4]))
    (hk 0 1 0 1 R0 R1 (by decide)) (hk 0 2 0 2 R0 R2 (by decide)) (hk 1 2 1 2 R1 R2 (by decide))
  exact ⟨R, P, q0, q1, q2, hRP, by rw [← e]; exact hH, hb⟩

/-- **Theorem 2, normal form.** One set of O6-planes/D6-branes, `d = 4`, `Λ > 0`: in some basis adapted to `g = g₀ ⊕ g₁` the
brackets are `[e_i, e_j] = ε_{ijk} E^k`, `[E^k, e_l] = ε^{kml} q_l e_m`, `[E^k, E^l] = -ε^{klp} q_p E^p` with `q0 q1 q2 ≠ 0`. -/
theorem osix_normal_form {D : Config 6} (hD : D.IsSolution) {I : Finset (Fin 6)} (hI : I.card = 3)
    (h : ∀ J, J ≠ I → D.t J = 0) (hL : 0 < D.Λ) : ∃ R P : Fin 6 → Fin 6 → ℝ, ∃ q0 q1 q2 : ℝ, Inv R P ∧
      Hom D.f (nf q0 q1 q2) R ∧ (∀ a b, (a ∈ ({3, 4, 5} : Finset (Fin 6)) ↔ b ∈ I) ∨ R a b = 0) ∧
      q0 ≠ 0 ∧ q1 ≠ 0 ∧ q2 ≠ 0 := by
  obtain ⟨R, P, q0, q1, q2, hRP, hH, hb⟩ := exists_normal hD hI h hL
  exact ⟨R, P, q0, q1, q2, hRP, hH, hb, det_ne_zero_of_solution hD hI h hL hRP hH hb⟩

/-- **Theorem 2**: the Killing form of the bracket is nondegenerate, so the Lie algebra is semisimple. -/
theorem osix {D : Config 6} (hD : D.IsSolution) {I : Finset (Fin 6)} (hI : I.card = 3)
    (h : ∀ J, J ≠ I → D.t J = 0) (hL : 0 < D.Λ) : (Matrix.of (kill D.f)).det ≠ 0 := by
  obtain ⟨R, P, q0, q1, q2, hRP, hH, -, h0, h1, h2⟩ := osix_normal_form hD hI h hL
  have e : Matrix.of R * Matrix.of (kill D.f) * (Matrix.of R).transpose
      = Matrix.diagonal (![4 * q0, 4 * q1, 4 * q2, -4 * (q1 * q2), -4 * (q0 * q2), -4 * (q0 * q1)] : Fin 6 → ℝ) := by
    ext a b
    have k := kill_gl hRP hH a b
    rw [kill_nf] at k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, sum_mul, Matrix.diagonal_apply]
    rw [k, sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  intro hz
  have d := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_mul, hz, Matrix.det_diagonal, Fin.prod_univ_six] at d
  change _ = 4 * q0 * (4 * q1) * (4 * q2) * (-4 * (q1 * q2)) * (-4 * (q0 * q2)) * (-4 * (q0 * q1)) at d
  have : q0 * q1 * q2 ≠ 0 := mul_ne_zero (mul_ne_zero h0 h1) h2
  have h3 : (q0 * q1 * q2) ^ 3 = 0 := by linear_combination (1 / 4096) * d
  exact this (pow_eq_zero_iff (by norm_num) |>.1 h3)

/-- The signature of the Killing form is (0,6), (3,3) or (4,2) (number of plus and minus signs). -/
theorem osix_signature {D : Config 6} (hD : D.IsSolution) {I : Finset (Fin 6)} (hI : I.card = 3)
    (h : ∀ J, J ≠ I → D.t J = 0) (hL : 0 < D.Λ) : ∃ R P : Fin 6 → Fin 6 → ℝ, ∃ d : Fin 6 → ℝ, Inv R P ∧
      (∀ a b, ∑ x, ∑ y, R a x * R b y * kill D.f x y = if a = b then d a else 0) ∧ (∀ a, d a ≠ 0) ∧
      ((univ.filter fun a => 0 < d a).card = 0 ∨ (univ.filter fun a => 0 < d a).card = 3 ∨
        (univ.filter fun a => 0 < d a).card = 4) := by
  obtain ⟨R, P, q0, q1, q2, hRP, hH, -, h0, h1, h2⟩ := osix_normal_form hD hI h hL
  refine ⟨R, P, ![4 * q0, 4 * q1, 4 * q2, -4 * (q1 * q2), -4 * (q0 * q2), -4 * (q0 * q1)], hRP, fun a b => ?_, ?_, ?_⟩
  · rw [← kill_gl hRP hH, kill_nf]
  · intro a
    have m0 := mul_ne_zero h1 h2; have m1 := mul_ne_zero h0 h2; have m2 := mul_ne_zero h0 h1
    fin_cases a
    exacts [mul_ne_zero (by norm_num) h0, mul_ne_zero (by norm_num) h1, mul_ne_zero (by norm_num) h2,
      mul_ne_zero (by norm_num) m0, mul_ne_zero (by norm_num) m1, mul_ne_zero (by norm_num) m2]
  · have cd : ∀ d : Fin 6 → ℝ, (univ.filter fun a => 0 < d a).card = (if 0 < d 0 then 1 else 0) + (if 0 < d 1 then 1 else 0)
        + (if 0 < d 2 then 1 else 0) + (if 0 < d 3 then 1 else 0) + (if 0 < d 4 then 1 else 0) + (if 0 < d 5 then 1 else 0) :=
      fun d => by rw [card_filter, Fin.sum_univ_six]
    rw [cd]
    change (if 0 < 4 * q0 then 1 else 0) + (if 0 < 4 * q1 then 1 else 0) + (if 0 < 4 * q2 then 1 else 0)
        + (if 0 < -4 * (q1 * q2) then 1 else 0) + (if 0 < -4 * (q0 * q2) then 1 else 0) + (if 0 < -4 * (q0 * q1) then 1 else 0) = 0 ∨
      (if 0 < 4 * q0 then 1 else 0) + (if 0 < 4 * q1 then 1 else 0) + (if 0 < 4 * q2 then 1 else 0)
        + (if 0 < -4 * (q1 * q2) then 1 else 0) + (if 0 < -4 * (q0 * q2) then 1 else 0) + (if 0 < -4 * (q0 * q1) then 1 else 0) = 3 ∨
      (if 0 < 4 * q0 then 1 else 0) + (if 0 < 4 * q1 then 1 else 0) + (if 0 < 4 * q2 then 1 else 0)
        + (if 0 < -4 * (q1 * q2) then 1 else 0) + (if 0 < -4 * (q0 * q2) then 1 else 0) + (if 0 < -4 * (q0 * q1) then 1 else 0) = 4
    have pp : ∀ {a b : ℝ}, 0 < a → 0 < b → ¬ 0 < -4 * (a * b) := fun ha hb => by have := mul_pos ha hb; linarith
    have pn : ∀ {a b : ℝ}, 0 < a → b < 0 → 0 < -4 * (a * b) := fun ha hb => by have := mul_neg_of_pos_of_neg ha hb; linarith
    have np : ∀ {a b : ℝ}, a < 0 → 0 < b → 0 < -4 * (a * b) := fun ha hb => by have := mul_neg_of_neg_of_pos ha hb; linarith
    have nn : ∀ {a b : ℝ}, a < 0 → b < 0 → ¬ 0 < -4 * (a * b) := fun ha hb => by have := mul_pos_of_neg_of_neg ha hb; linarith
    have po : ∀ {a : ℝ}, 0 < a → 0 < 4 * a := fun ha => by linarith
    have ne : ∀ {a : ℝ}, a < 0 → ¬ 0 < 4 * a := fun ha => by linarith
    rcases lt_or_gt_of_ne h0 with s0 | s0 <;> rcases lt_or_gt_of_ne h1 with s1 | s1 <;> rcases lt_or_gt_of_ne h2 with s2 | s2
    · rw [if_neg (ne s0), if_neg (ne s1), if_neg (ne s2), if_neg (nn s1 s2), if_neg (nn s0 s2), if_neg (nn s0 s1)]; decide
    · rw [if_neg (ne s0), if_neg (ne s1), if_pos (po s2), if_pos (np s1 s2), if_pos (np s0 s2), if_neg (nn s0 s1)]; decide
    · rw [if_neg (ne s0), if_pos (po s1), if_neg (ne s2), if_pos (pn s1 s2), if_neg (nn s0 s2), if_pos (np s0 s1)]; decide
    · rw [if_neg (ne s0), if_pos (po s1), if_pos (po s2), if_neg (pp s1 s2), if_pos (np s0 s2), if_pos (np s0 s1)]; decide
    · rw [if_pos (po s0), if_neg (ne s1), if_neg (ne s2), if_neg (nn s1 s2), if_pos (pn s0 s2), if_pos (pn s0 s1)]; decide
    · rw [if_pos (po s0), if_neg (ne s1), if_pos (po s2), if_pos (np s1 s2), if_neg (pp s0 s2), if_pos (pn s0 s1)]; decide
    · rw [if_pos (po s0), if_pos (po s1), if_neg (ne s2), if_pos (pn s1 s2), if_pos (pn s0 s2), if_neg (pp s0 s1)]; decide
    · rw [if_pos (po s0), if_pos (po s1), if_pos (po s2), if_neg (pp s1 s2), if_neg (pp s0 s2), if_neg (pp s0 s1)]; decide

end QGdS
#print axioms QGdS.exists_normal
#print axioms QGdS.osix_normal_form
#print axioms QGdS.osix
#print axioms QGdS.osix_signature
