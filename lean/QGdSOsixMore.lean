import QGdSOsixEnd

/-! # Theorem 2 (O6-planes), the remaining claims: `F₆ = 0`, and `Q` is not positive definite

`Q > 0` would be `so(3,1)` with compact `g₀`; so in the case `so(3,1)` the directions along the O6-planes form `sl(2,R)`. -/

namespace QGdS
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def tc (q0 q1 q2 : ℝ) (x y z : Fin 6) : ℝ :=
  if x = 1 ∧ y = 2 ∧ z = 3 then q1*q2 else if x = 0 ∧ y = 2 ∧ z = 4 then -(q0*q2) else
    if x = 0 ∧ y = 1 ∧ z = 5 then q0*q1 else if x = 3 ∧ y = 4 ∧ z = 5 then -(q0*q1*q2) else 0

/-- The closed three-form of Section 6 and its product with `H`. -/
theorem normal_closed {q0 q1 q2 y φ τ : ℝ} (hy : φ * y = 1) {H : Ten 6 3} {F2 : Ten 6 2} (a2 : Alt F2) (aH : Alt H)
    (p2 : ∀ v, Odd (legs ({3, 4, 5} : Finset (Fin 6)) v + 1) → F2 v = 0)
    (p3 : ∀ v, Odd (legs ({3, 4, 5} : Finset (Fin 6)) v + 1) → H v = 0)
    (b2 : ∀ a b c : Fin 6, legs ({3, 4, 5} : Finset (Fin 6)) ![a, b, c] ≠ 3 → φ * H ![a, b, c] = dext (nf q0 q1 q2) F2 ![a, b, c])
    (b3 : φ * H ![0, 1, 2] + τ = dext (nf q0 q1 q2) F2 ![0, 1, 2]) :
    ∃ C : Ten 6 3, Alt C ∧ (∀ v : Fin (2 + 2) → Fin 6, dext (nf q0 q1 q2) C v = 0)
      ∧ wedge H C ![0, 1, 2, 3, 4, 5] = (q0*q1*q2*y*τ) := by
  have na := nf_anti q0 q1 q2
  have u00 : F2 ![0, 0] = 0 := a2.eq_zero (v := ![0, 0]) (i := 0) (j := 1) (by decide) rfl
  have u01 : F2 ![0, 1] = 0 := p2 ![0, 1] (by decide)
  have u02 : F2 ![0, 2] = 0 := p2 ![0, 2] (by decide)
  have u10 : F2 ![1, 0] = 0 := p2 ![1, 0] (by decide)
  have u11 : F2 ![1, 1] = 0 := a2.eq_zero (v := ![1, 1]) (i := 0) (j := 1) (by decide) rfl
  have u12 : F2 ![1, 2] = 0 := p2 ![1, 2] (by decide)
  have u20 : F2 ![2, 0] = 0 := p2 ![2, 0] (by decide)
  have u21 : F2 ![2, 1] = 0 := p2 ![2, 1] (by decide)
  have u22 : F2 ![2, 2] = 0 := a2.eq_zero (v := ![2, 2]) (i := 0) (j := 1) (by decide) rfl
  have u30 : F2 ![3, 0] = -F2 ![0, 3] := a2.two 3 0
  have u31 : F2 ![3, 1] = -F2 ![1, 3] := a2.two 3 1
  have u32 : F2 ![3, 2] = -F2 ![2, 3] := a2.two 3 2
  have u33 : F2 ![3, 3] = 0 := a2.eq_zero (v := ![3, 3]) (i := 0) (j := 1) (by decide) rfl
  have u34 : F2 ![3, 4] = 0 := p2 ![3, 4] (by decide)
  have u35 : F2 ![3, 5] = 0 := p2 ![3, 5] (by decide)
  have u40 : F2 ![4, 0] = -F2 ![0, 4] := a2.two 4 0
  have u41 : F2 ![4, 1] = -F2 ![1, 4] := a2.two 4 1
  have u42 : F2 ![4, 2] = -F2 ![2, 4] := a2.two 4 2
  have u43 : F2 ![4, 3] = 0 := p2 ![4, 3] (by decide)
  have u44 : F2 ![4, 4] = 0 := a2.eq_zero (v := ![4, 4]) (i := 0) (j := 1) (by decide) rfl
  have u45 : F2 ![4, 5] = 0 := p2 ![4, 5] (by decide)
  have u50 : F2 ![5, 0] = -F2 ![0, 5] := a2.two 5 0
  have u51 : F2 ![5, 1] = -F2 ![1, 5] := a2.two 5 1
  have u52 : F2 ![5, 2] = -F2 ![2, 5] := a2.two 5 2
  have u53 : F2 ![5, 3] = 0 := p2 ![5, 3] (by decide)
  have u54 : F2 ![5, 4] = 0 := p2 ![5, 4] (by decide)
  have u55 : F2 ![5, 5] = 0 := a2.eq_zero (v := ![5, 5]) (i := 0) (j := 1) (by decide) rfl
  have h045 : H ![0, 4, 5] = y * (-(F2 ![0, 3])*q0 + (F2 ![1, 4])*q0 + (F2 ![2, 5])*q0) := by
    have b := b2 0 4 5 (by decide)
    rw [dext_two na] at b; simp only [sum_add_distrib, nfs] at b
    simp only [u00, u01, u02, u10, u11, u12, u20, u21, u22, u30, u31, u32, u33, u34, u35, u40, u41, u42, u43, u44, u45, u50, u51, u52, u53, u54, u55] at b
    linear_combination y * b - H ![0, 4, 5] * hy
  have h135 : H ![1, 3, 5] = y * (-(F2 ![0, 3])*q1 + (F2 ![1, 4])*q1 - (F2 ![2, 5])*q1) := by
    have b := b2 1 3 5 (by decide)
    rw [dext_two na] at b; simp only [sum_add_distrib, nfs] at b
    simp only [u00, u01, u02, u10, u11, u12, u20, u21, u22, u30, u31, u32, u33, u34, u35, u40, u41, u42, u43, u44, u45, u50, u51, u52, u53, u54, u55] at b
    linear_combination y * b - H ![1, 3, 5] * hy
  have h234 : H ![2, 3, 4] = y * ((F2 ![0, 3])*q2 + (F2 ![1, 4])*q2 - (F2 ![2, 5])*q2) := by
    have b := b2 2 3 4 (by decide)
    rw [dext_two na] at b; simp only [sum_add_distrib, nfs] at b
    simp only [u00, u01, u02, u10, u11, u12, u20, u21, u22, u30, u31, u32, u33, u34, u35, u40, u41, u42, u43, u44, u45, u50, u51, u52, u53, u54, u55] at b
    linear_combination y * b - H ![2, 3, 4] * hy
  have h012 : H ![0, 1, 2] = y * ((F2 ![0, 3]) + (F2 ![1, 4]) + (F2 ![2, 5]) - τ) := by
    have b := b3
    rw [dext_two na] at b; simp only [sum_add_distrib, nfs] at b
    simp only [u00, u01, u02, u10, u11, u12, u20, u21, u22, u30, u31, u32, u33, u34, u35, u40, u41, u42, u43, u44, u45, u50, u51, u52, u53, u54, u55] at b
    linear_combination y * b - H ![0, 1, 2] * hy
  have h013 : H ![0, 1, 3] = 0 := p3 ![0, 1, 3] (by decide)
  have h014 : H ![0, 1, 4] = 0 := p3 ![0, 1, 4] (by decide)
  have h015 : H ![0, 1, 5] = 0 := p3 ![0, 1, 5] (by decide)
  have h023 : H ![0, 2, 3] = 0 := p3 ![0, 2, 3] (by decide)
  have h024 : H ![0, 2, 4] = 0 := p3 ![0, 2, 4] (by decide)
  have h025 : H ![0, 2, 5] = 0 := p3 ![0, 2, 5] (by decide)
  have h123 : H ![1, 2, 3] = 0 := p3 ![1, 2, 3] (by decide)
  have h124 : H ![1, 2, 4] = 0 := p3 ![1, 2, 4] (by decide)
  have h125 : H ![1, 2, 5] = 0 := p3 ![1, 2, 5] (by decide)
  have h345 : H ![3, 4, 5] = 0 := p3 ![3, 4, 5] (by decide)
  obtain ⟨C, hC⟩ : ∃ C : Ten 6 3, C = asym (fun w : Fin 3 → Fin 6 => tc q0 q1 q2 (w 0) (w 1) (w 2)) := ⟨_, rfl⟩
  have aC : Alt C := hC ▸ alt_asym _
  have cv : ∀ a b c, C ![a, b, c] = tc q0 q1 q2 a b c - tc q0 q1 q2 a c b - tc q0 q1 q2 b a c
      + tc q0 q1 q2 b c a - tc q0 q1 q2 c b a + tc q0 q1 q2 c a b := fun a b c => by
    rw [hC]; exact asym_three (fun w : Fin 3 → Fin 6 => tc q0 q1 q2 (w 0) (w 1) (w 2)) ![a, b, c]
  have pC : ∀ v, Odd (legs ({3, 4, 5} : Finset (Fin 6)) v + 0) → C v = 0 := by
    intro v hv; rw [hC]
    refine asym_par (s := 0) (fun w hw => ?_) v hv
    show tc q0 q1 q2 (w 0) (w 1) (w 2) = 0
    have lg : legs ({3, 4, 5} : Finset (Fin 6)) w = legs ({3, 4, 5} : Finset (Fin 6)) ![w 0, w 1, w 2] := by
      congr 1; funext i; fin_cases i <;> rfl
    rw [lg] at hw
    unfold tc
    split_ifs with c1 c2 c3 c4
    · rw [c1.1, c1.2.1, c1.2.2] at hw; exact absurd hw (by decide)
    · rw [c2.1, c2.2.1, c2.2.2] at hw; exact absurd hw (by decide)
    · rw [c3.1, c3.2.1, c3.2.2] at hw; exact absurd hw (by decide)
    · rw [c4.1, c4.2.1, c4.2.2] at hw; exact absurd hw (by decide)
    · rfl
  have c534 : C ![5, 3, 4] = -q0*q1*q2 := by rw [cv]; simp [tc]
  have c213 : C ![2, 1, 3] = -q1*q2 := by rw [cv]; simp [tc]
  have c204 : C ![2, 0, 4] = q0*q2 := by rw [cv]; simp [tc]
  have c501 : C ![5, 0, 1] = q0*q1 := by rw [cv]; simp [tc]
  have c535 : C ![5, 3, 5] = 0 := aC.eq_zero (v := ![5, 3, 5]) (i := 0) (j := 2) (by decide) rfl
  have c113 : C ![1, 1, 3] = 0 := aC.eq_zero (v := ![1, 1, 3]) (i := 0) (j := 1) (by decide) rfl
  have c205 : C ![2, 0, 5] = 0 := by rw [cv]; simp [tc]
  have c003 : C ![0, 0, 3] = 0 := aC.eq_zero (v := ![0, 0, 3]) (i := 0) (j := 1) (by decide) rfl
  have c401 : C ![4, 0, 1] = 0 := by rw [cv]; simp [tc]
  have c545 : C ![5, 4, 5] = 0 := aC.eq_zero (v := ![5, 4, 5]) (i := 0) (j := 2) (by decide) rfl
  have c215 : C ![2, 1, 5] = 0 := by rw [cv]; simp [tc]
  have c114 : C ![1, 1, 4] = 0 := aC.eq_zero (v := ![1, 1, 4]) (i := 0) (j := 1) (by decide) rfl
  have c004 : C ![0, 0, 4] = 0 := aC.eq_zero (v := ![0, 0, 4]) (i := 0) (j := 1) (by decide) rfl
  have c301 : C ![3, 0, 1] = 0 := by rw [cv]; simp [tc]
  have c434 : C ![4, 3, 4] = 0 := aC.eq_zero (v := ![4, 3, 4]) (i := 0) (j := 2) (by decide) rfl
  have c223 : C ![2, 2, 3] = 0 := aC.eq_zero (v := ![2, 2, 3]) (i := 0) (j := 1) (by decide) rfl
  have c104 : C ![1, 0, 4] = 0 := by rw [cv]; simp [tc]
  have c502 : C ![5, 0, 2] = 0 := by rw [cv]; simp [tc]
  have c435 : C ![4, 3, 5] = q0*q1*q2 := by rw [cv]; simp [tc]
  have c123 : C ![1, 2, 3] = q1*q2 := by rw [cv]; simp [tc]
  have c105 : C ![1, 0, 5] = -q0*q1 := by rw [cv]; simp [tc]
  have c402 : C ![4, 0, 2] = -q0*q2 := by rw [cv]; simp [tc]
  have c445 : C ![4, 4, 5] = 0 := aC.eq_zero (v := ![4, 4, 5]) (i := 0) (j := 1) (by decide) rfl
  have c225 : C ![2, 2, 5] = 0 := aC.eq_zero (v := ![2, 2, 5]) (i := 0) (j := 1) (by decide) rfl
  have c124 : C ![1, 2, 4] = 0 := by rw [cv]; simp [tc]
  have c005 : C ![0, 0, 5] = 0 := aC.eq_zero (v := ![0, 0, 5]) (i := 0) (j := 1) (by decide) rfl
  have c302 : C ![3, 0, 2] = 0 := by rw [cv]; simp [tc]
  have c334 : C ![3, 3, 4] = 0 := aC.eq_zero (v := ![3, 3, 4]) (i := 0) (j := 1) (by decide) rfl
  have c224 : C ![2, 2, 4] = 0 := aC.eq_zero (v := ![2, 2, 4]) (i := 0) (j := 1) (by decide) rfl
  have c013 : C ![0, 1, 3] = 0 := by rw [cv]; simp [tc]
  have c512 : C ![5, 1, 2] = 0 := by rw [cv]; simp [tc]
  have c335 : C ![3, 3, 5] = 0 := aC.eq_zero (v := ![3, 3, 5]) (i := 0) (j := 1) (by decide) rfl
  have c023 : C ![0, 2, 3] = 0 := by rw [cv]; simp [tc]
  have c115 : C ![1, 1, 5] = 0 := aC.eq_zero (v := ![1, 1, 5]) (i := 0) (j := 1) (by decide) rfl
  have c412 : C ![4, 1, 2] = 0 := by rw [cv]; simp [tc]
  have c345 : C ![3, 4, 5] = -q0*q1*q2 := by rw [cv]; simp [tc]
  have c024 : C ![0, 2, 4] = -q0*q2 := by rw [cv]; simp [tc]
  have c015 : C ![0, 1, 5] = q0*q1 := by rw [cv]; simp [tc]
  have c312 : C ![3, 1, 2] = q1*q2 := by rw [cv]; simp [tc]
  have c012 : C ![0, 1, 2] = 0 := by rw [cv]; simp [tc]
  have c014 : C ![0, 1, 4] = 0 := by rw [cv]; simp [tc]
  have c025 : C ![0, 2, 5] = 0 := by rw [cv]; simp [tc]
  have c034 : C ![0, 3, 4] = 0 := by rw [cv]; simp [tc]
  have c035 : C ![0, 3, 5] = 0 := by rw [cv]; simp [tc]
  have c045 : C ![0, 4, 5] = 0 := by rw [cv]; simp [tc]
  have c125 : C ![1, 2, 5] = 0 := by rw [cv]; simp [tc]
  have c134 : C ![1, 3, 4] = 0 := by rw [cv]; simp [tc]
  have c135 : C ![1, 3, 5] = 0 := by rw [cv]; simp [tc]
  have c145 : C ![1, 4, 5] = 0 := by rw [cv]; simp [tc]
  have c234 : C ![2, 3, 4] = 0 := by rw [cv]; simp [tc]
  have c235 : C ![2, 3, 5] = 0 := by rw [cv]; simp [tc]
  have c245 : C ![2, 4, 5] = 0 := by rw [cv]; simp [tc]
  have key : dext (nf q0 q1 q2) C ![0, 1, 3, 4] = 0 ∧
      dext (nf q0 q1 q2) C ![0, 1, 3, 5] = 0 ∧
      dext (nf q0 q1 q2) C ![0, 1, 4, 5] = 0 ∧
      dext (nf q0 q1 q2) C ![0, 2, 3, 4] = 0 ∧
      dext (nf q0 q1 q2) C ![0, 2, 3, 5] = 0 ∧
      dext (nf q0 q1 q2) C ![0, 2, 4, 5] = 0 ∧
      dext (nf q0 q1 q2) C ![1, 2, 3, 4] = 0 ∧
      dext (nf q0 q1 q2) C ![1, 2, 3, 5] = 0 ∧
      dext (nf q0 q1 q2) C ![1, 2, 4, 5] = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [dext_three na aC] <;>
      simp only [sum_add_distrib, sum_sub_distrib, nfs] <;>
      simp only [c534, c213, c204, c501, c535, c113, c205, c003, c401, c545, c215, c114, c004, c301, c434, c223, c104, c502, c435, c123, c105,
      c402, c445, c225, c124, c005, c302, c334, c224, c013, c512, c335, c023, c115, c412, c345, c024, c015, c312, c012, c014,
      c025, c034, c035, c045, c125, c134, c135, c145, c234, c235, c245] <;> ring
  refine ⟨C, aC, fun v => ?_, ?_⟩
  · refine Alt.sorted (A := (dext (nf q0 q1 q2) C : Ten 6 (2 + 2))) (B := 0) (Alt.dext _ _) (fun v σ => by simp) (fun v hv => ?_) v
    by_cases ho : Odd (legs ({3, 4, 5} : Finset (Fin 6)) v + 0)
    · exact dext_par (s := 0) (nf_par q0 q1 q2) pC v ho
    · have ev : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
      have o1 : v 0 < v 1 := hv (by decide)
      have o2 : v 1 < v 2 := hv (by decide)
      have o3 : v 2 < v 3 := hv (by decide)
      generalize v 0 = a at ev o1; generalize v 1 = b at ev o1 o2; generalize v 2 = c at ev o2 o3; generalize v 3 = d at ev o3
      subst ev
      have en1 : ∀ a b c d : Fin 6, a < b → b < c → c < d → ¬ Odd (legs ({3, 4, 5} : Finset (Fin 6)) ![a, b, c, d] + 0) →
          b < 3 ∧ 3 ≤ c := by decide +kernel
      have en2 : ∀ a b : Fin 6, a < b → b < 3 → (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by decide +kernel
      have en3 : ∀ c d : Fin 6, c < d → 3 ≤ c → (c = 3 ∧ d = 4) ∨ (c = 3 ∧ d = 5) ∨ (c = 4 ∧ d = 5) := by decide +kernel
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := key
      obtain ⟨n1, n2⟩ := en1 a b c d o1 o2 o3 ho
      rcases en2 a b o1 n1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases en3 c d o3 n2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [k1, k2, k3, k4, k5, k6, k7, k8, k9]
  · rw [wedge_three_three aH aC]
    simp only [h045, h135, h234, h012, h013, h014, h015, h023, h024, h025, h123, h124, h125, h345, c012, c013, c014, c015, c023, c024, c025,
      c034, c035, c045, c123, c124, c125, c134, c135, c145, c234, c235, c245, c345]
    ring

/-- The inverse of a block matrix has the same blocks. -/
theorem inv_block {R P : Fin 6 → Fin 6 → ℝ} (hRP : Inv R P) {I : Finset (Fin 6)}
    (hb : ∀ a b, (a ∈ ({3, 4, 5} : Finset (Fin 6)) ↔ b ∈ I) ∨ R a b = 0) (x a) :
    (a ∈ ({3, 4, 5} : Finset (Fin 6)) ↔ x ∈ I) ∨ P x a = 0 := by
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

/-- `Q` is not positive definite: this excludes `so(3,1)` with compact `g₀`. -/
theorem osix_not_pos {D : Config 6} (hD : D.IsSolution) {I : Finset (Fin 6)} (hI : I.card = 3)
    (h : ∀ J, J ≠ I → D.t J = 0) (hL : 0 < D.Λ) {R P : Fin 6 → Fin 6 → ℝ} (hRP : Inv R P) {q0 q1 q2 : ℝ}
    (hH : Hom D.f (nf q0 q1 q2) R) (hb : ∀ a b, (a ∈ ({3, 4, 5} : Finset (Fin 6)) ↔ b ∈ I) ∨ R a b = 0) :
    ¬ (0 < q0 ∧ 0 < q1 ∧ 0 < q2) := by
  rintro ⟨h0, h1, h2⟩
  refine no_deSitter_O6_of_killing hD.toCore hI h (sum_nonneg fun x hx => ?_) hL
  have hx' : x ∉ I := mem_compl.1 hx
  have rK : ∀ v, rot R (fun v : Fin 2 → Fin 6 => kill D.f (v 0) (v 1)) v = kill (nf q0 q1 q2) (v 0) (v 1) := by
    intro v
    have ev : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    have := rot_two R (fun v : Fin 2 → Fin 6 => kill D.f (v 0) (v 1)) (v 0) (v 1)
    rw [← ev] at this
    rw [this, kill_gl hRP hH]; rfl
  have k1 := rot_inv' hRP (fun v : Fin 2 → Fin 6 => kill D.f (v 0) (v 1)) ![x, x]
  rw [show rot R (fun v : Fin 2 → Fin 6 => kill D.f (v 0) (v 1)) = fun v => kill (nf q0 q1 q2) (v 0) (v 1) from funext rK,
    rot_two] at k1
  have k2 : kill D.f x x = ∑ a, ∑ b, P x a * P x b * kill (nf q0 q1 q2) a b := k1.symm
  have k3 : ∀ a, ∑ b, P x a * P x b * kill (nf q0 q1 q2) a b = P x a * P x a *
      (![4 * q0, 4 * q1, 4 * q2, -4 * (q1 * q2), -4 * (q0 * q2), -4 * (q0 * q1)] : Fin 6 → ℝ) a := by
    intro a
    rw [sum_eq_single a]
    · rw [kill_nf, if_pos rfl]
    · intro b _ hb'; rw [kill_nf, if_neg (Ne.symm hb'), mul_zero]
    · intro ha; exact absurd (mem_univ a) ha
  have z : ∀ a, a ∈ ({3, 4, 5} : Finset (Fin 6)) → P x a = 0 := fun a ha =>
    (inv_block hRP hb x a).resolve_left fun e => hx' (e.1 ha)
  rw [k2, sum_congr rfl fun a _ => k3 a, Fin.sum_univ_six, z 3 (by decide), z 4 (by decide), z 5 (by decide)]
  change 0 ≤ P x 0 * P x 0 * (4 * q0) + P x 1 * P x 1 * (4 * q1) + P x 2 * P x 2 * (4 * q2) + 0 * 0 * _ + 0 * 0 * _ + 0 * 0 * _
  have a0 := mul_nonneg (mul_self_nonneg (P x 0)) h0.le
  have a1 := mul_nonneg (mul_self_nonneg (P x 1)) h1.le
  have a2 := mul_nonneg (mul_self_nonneg (P x 2)) h2.le
  nlinarith

/-- **Theorem 2, last claim: `F₆ = 0`.** -/
theorem osix_F6 {D : Config 6} (hD : D.IsSolution) {I : Finset (Fin 6)} (hI : I.card = 3)
    (h : ∀ J, J ≠ I → D.t J = 0) (hL : 0 < D.Λ) : D.F 6 = 0 := by
  obtain ⟨R, P, q0, q1, q2, hRP, hH, hb, h0, h1, h2⟩ := osix_normal_form hD hI h hL
  have hc : (Iᶜ).card = 3 := by rw [card_compl, hI]; rfl
  have hC := hD.toCore
  have an := hC.anti
  have T : ∑ J, D.t J = D.t I := sum_eq_single I (fun J _ hJ => h J hJ) (by simp)
  have hF : 0 ≤ D.F2 := sum_nonneg fun q _ => nsq_nonneg _
  have L1 := hC.L1
  rw [T] at L1
  have ht : 0 < D.t I := by linarith
  have hO : D.O I := by by_contra h'; linarith [hC.dbrane _ h']
  have hA : ∀ q, Odd q → D.F q = 0 := by
    rcases hC.type with hA | hB
    · exact hA
    · have := hC.iib_t (by norm_num) hB I (by omega) (by omega) (by omega)
      linarith
  obtain ⟨t1, t2, t3⟩ := hC.p6 hA (fun J hJ => h J fun e => hJ (e ▸ hc))
  rw [nsq0 (D.F 0) ![]] at t2
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = D.F 0 ![] := ⟨_, rfl⟩
  have F0 : φ ≠ 0 := by
    intro e; rw [← hφ, e] at t2
    have := nsq_nonneg D.H; have := nsq_nonneg (D.F 4); have := nsq_nonneg (D.F 6)
    norm_num at t2; linarith
  obtain ⟨y, hy⟩ : ∃ y, φ * y = 1 := ⟨φ⁻¹, mul_inv_cancel₀ F0⟩
  have p2 := rot_par (I' := ({3, 4, 5} : Finset (Fin 6))) hb (hC.parF hO hc 2 1 0 1 (by norm_num) (by norm_num))
  have p3 := rot_par (I' := ({3, 4, 5} : Finset (Fin 6))) hb (hC.parH hO)
  have srcAlt : Alt (D.src 3) := fun v σ => by
    rw [src_single h, src_single h, Torus.pv_alt I 3 v σ]; ring
  have src0 : ∀ v : Fin 3 → Fin 6, (∃ i, v i ∈ ({3, 4, 5} : Finset (Fin 6))) → rot R (D.src 3) v = 0 := by
    rintro v ⟨i, hi⟩
    unfold rot
    refine sum_eq_zero fun u _ => ?_
    by_cases hu : u i ∈ I
    · rw [src_single h, Torus.pv_zero hu]; ring
    · have : R (v i) (u i) = 0 := (hb (v i) (u i)).resolve_left fun e => hu (e.1 hi)
      rw [prod_eq_zero (mem_univ i) this, zero_mul]
  -- the source does not vanish in the new basis
  have hτ : rot R (D.src 3) ![0, 1, 2] ≠ 0 := by
    intro h3
    have z : ∀ v, rot R (D.src 3) v = (0 : Ten 6 3) v := by
      refine Alt.sorted srcAlt.rot (fun v σ => by simp) fun v hv => ?_
      by_cases hi : ∃ i, v i ∈ ({3, 4, 5} : Finset (Fin 6))
      · exact src0 v hi
      · push Not at hi
        have en : ∀ a b c : Fin 6, a < b → b < c → c ∉ ({3, 4, 5} : Finset (Fin 6)) → a = 0 ∧ b = 1 ∧ c = 2 := by decide +kernel
        obtain ⟨x0, x1, x2⟩ := en (v 0) (v 1) (v 2) (hv (by decide)) (hv (by decide)) (hi 2)
        have ev : v = ![0, 1, 2] := by
          funext i; fin_cases i
          exacts [x0, x1, x2]
        rw [ev, h3]; rfl
    have z' := rot_inj hRP (A := D.src 3) (B := 0) (fun v => by rw [z, rot_zero]; rfl) ((Iᶜ).orderEmbOfFin hc)
    rw [src_at D I hc] at z'
    exact mul_ne_zero (hC.eps_ne I) ht.ne' z'
  have B2 : ∀ v : Fin 3 → Fin 6, dext D.f (D.F 2) v = φ * D.H v + 1 * D.src 3 v := by
    intro v
    have b := hC.bi2 v
    rw [wedge_scalar hC.altH (hC.altF 0), ← hφ] at b
    linear_combination b
  have B2' : ∀ v : Fin 3 → Fin 6, dext (nf q0 q1 q2) (rot R (D.F 2)) v = φ * rot R D.H v + rot R (D.src 3) v := by
    intro v
    have e1 : dext (nf q0 q1 q2) (rot R (D.F 2)) v = rot R (dext D.f (D.F 2)) v := dext_gl hH _ _
    have e2 : rot R (dext D.f (D.F 2)) v = rot R (fun v => φ * D.H v + 1 * D.src 3 v) v :=
      congrArg (fun X : Ten 6 3 => rot R X v) (funext B2)
    rw [e1, e2, rot_ax (fun v => φ * D.H v) (D.src 3), rot_mul, one_mul]
  obtain ⟨C', aC', hC0, hC6⟩ := normal_closed (q0 := q0) (q1 := q1) (q2 := q2) (τ := rot R (D.src 3) ![0, 1, 2]) hy
    (hC.altF 2).rot hC.altH.rot p2 p3 (fun a b c hl => by
      have e3 : rot R (D.src 3) ![a, b, c] = 0 := by
        refine src0 _ ?_
        by_contra hn
        push Not at hn
        apply hl
        unfold legs
        rw [Fin.sum_univ_three, if_neg (hn 0), if_neg (hn 1), if_neg (hn 2)]
      rw [B2', e3, add_zero]) (B2' _).symm
  obtain ⟨C, hCd⟩ : ∃ C, C = rot P C' := ⟨_, rfl⟩
  have aC : Alt C := by rw [hCd]; exact aC'.rot
  have rC : rot R C = C' := by rw [hCd]; exact funext (rot_inv' hRP.symm C')
  have dC : (dext D.f C : Ten 6 (2 + 2)) = 0 := by
    refine funext (rot_inj hRP (A := (dext D.f C : Ten 6 (2 + 2))) (B := 0) fun v => ?_)
    have e4 : dext (nf q0 q1 q2) C' v = rot R (dext D.f C) v := by rw [← rC]; exact dext_gl hH _ _
    rw [rot_zero]; exact e4.symm.trans (hC0 v)
  obtain ⟨X, hX⟩ : ∃ X : Ten 6 6, X = wedge D.H C := ⟨_, rfl⟩
  have aX : Alt X := by rw [hX]; exact Alt.wedge _ _
  have X0 : X ![0, 1, 2, 3, 4, 5] ≠ 0 := by
    intro hz
    have zX : X = 0 := by
      refine funext (Alt.sorted aX (fun v σ => by simp) fun v hv => ?_)
      rw [strict6 hv, hz]; rfl
    have e2 : rot R X ![0, 1, 2, 3, 4, 5] = wedge (rot R D.H) C' ![0, 1, 2, 3, 4, 5] := by
      rw [hX, ← rC]; exact (wedge_rot _ _ _).symm
    rw [hC6, zX, rot_zero] at e2
    have hy0 : y ≠ 0 := right_ne_zero_of_mul_eq_one hy
    have := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) hy0) hτ
    exact this (by linarith)
  have f2 := hD.fluxC 2 C aC
  rw [dC] at f2
  have f3 : ip X (D.F 6) = 0 := by
    have z : ip (0 : Ten 6 (2 + 2)) (D.F (2 + 2)) = 0 := by simp [ip]
    rw [z] at f2
    rw [hX]; exact neg_eq_zero.1 (by rw [← zero_sub]; exact f2)
  have top : ∀ v, X ![0, 1, 2, 3, 4, 5] * D.F 6 v = D.F 6 ![0, 1, 2, 3, 4, 5] * X v :=
    Alt.sorted (A := fun v => X ![0, 1, 2, 3, 4, 5] * D.F 6 v) (B := fun v => D.F 6 ![0, 1, 2, 3, 4, 5] * X v)
      (fun v σ => by show X _ * D.F 6 (v ∘ σ) = _; rw [hC.altF 6 v σ]; ring)
      (fun v σ => by show D.F 6 _ * X (v ∘ σ) = _; rw [aX v σ]; ring)
      (fun v hv => by rw [strict6 hv]; ring)
  have f4 : D.F 6 ![0, 1, 2, 3, 4, 5] * nsq X = 0 := by
    have : D.F 6 ![0, 1, 2, 3, 4, 5] * nsq X = X ![0, 1, 2, 3, 4, 5] * ip X (D.F 6) := by
      have e : ∑ v, D.F 6 ![0, 1, 2, 3, 4, 5] * (X v * X v) = ∑ v, X ![0, 1, 2, 3, 4, 5] * (X v * D.F 6 v) :=
        sum_congr rfl fun v _ => by linear_combination (-(X v)) * top v
      rw [← mul_sum, ← mul_sum] at e
      unfold nsq ip
      linear_combination (1 / ((Nat.factorial 6 : ℕ) : ℝ)) * e
    rw [this, f3, mul_zero]
  have nX : nsq X ≠ 0 := by
    have hs : 0 < ∑ v, X v * X v := sum_pos' (fun _ _ => mul_self_nonneg _) ⟨_, mem_univ _, mul_self_pos.2 X0⟩
    unfold nsq ip
    exact mul_ne_zero (by positivity) hs.ne'
  have f5 := (mul_eq_zero.1 f4).resolve_right nX
  funext v
  have := top v
  rw [f5, zero_mul] at this
  exact (mul_eq_zero.1 this).resolve_left X0

end QGdS
#print axioms QGdS.osix_not_pos
#print axioms QGdS.osix_F6
