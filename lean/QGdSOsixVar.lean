import QGdSGL
import QGdSNormal

/-! # One set of O6-planes, `d = 4`, `Λ > 0`: `det Q ≠ 0` (Proposition of Section 6, all ranks at once)

In a basis in which the algebra is `nf q0 q1 q2`, a solution with `Λ > 0` has `q0 q1 q2 ≠ 0`. The basis need not be orthonormal. -/

namespace QGdS
open Finset
set_option maxHeartbeats 4000000

variable {n p q m : ℕ}

theorem ip_ax (A A' B : Ten n q) (c : ℝ) : ip (fun v => A v + c * A' v) B = ip A B + c * ip A' B := by
  unfold ip
  have : ∑ v, (A v + c * A' v) * B v = ∑ v, A v * B v + c * ∑ v, A' v * B v := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
  rw [this]; ring

theorem ip_zero_right (A : Ten n q) : ip A 0 = 0 := by simp [ip]

theorem rot_ax {R : Fin n → Fin n → ℝ} (S T : Ten n q) (c : ℝ) (v) :
    rot R (fun w => S w + c * T w) v = rot R S v + c * rot R T v := by
  rw [rot_add S (fun w => c * T w), rot_mul]

theorem dext_lin (f : Fin n → Fin n → Fin n → ℝ) (A B : Ten n (m + 1)) (a b : ℝ) (v) :
    dext f (fun v => a * A v + b * B v) v = a * dext f A v + b * dext f B v := by
  unfold dext asym
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun σ _ => sum_congr rfl fun u _ => by ring

theorem der_lin (Δ : Fin n → Fin n → ℝ) (A B : Ten n q) (a b : ℝ) (v) :
    der Δ (fun v => a * A v + b * B v) v = a * der Δ A v + b * der Δ B v := by
  unfold der
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun σ _ => sum_congr rfl fun u _ => by ring

theorem wedge_scalar {A : Ten n p} (hA : Alt A) {B : Ten n 0} (hB : Alt B) (v : Fin (p + 0) → Fin n) :
    wedge A B v = B ![] * (A : Ten n (p + 0)) v := by
  rw [Torus.wedge_split hA hB v (fun w ⟨_, x, _⟩ => x.elim0), mul_comm]
  exact congrArg₂ (· * ·) (congrArg B (Subsingleton.elim _ _)) rfl

/-- Weights of the derivation: zero off the kernel of `Q`, equal on the kernel, sum one. -/
theorem exists_wt {q0 q1 q2 : ℝ} (h : ¬ (q0 ≠ 0 ∧ q1 ≠ 0 ∧ q2 ≠ 0)) : ∃ l0 l1 l2 : ℝ, l0 * q0 = 0 ∧ l1 * q1 = 0 ∧
    l2 * q2 = 0 ∧ l0 + l1 + l2 = 1 ∧ (q0 = 0 → q1 = 0 → l0 = l1) ∧ (q0 = 0 → q2 = 0 → l0 = l2) ∧
    (q1 = 0 → q2 = 0 → l1 = l2) := by
  by_cases h0 : q0 = 0 <;> by_cases h1 : q1 = 0 <;> by_cases h2 : q2 = 0
  · refine ⟨1/3, 1/3, 1/3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [h0, h1, h2]
  · refine ⟨1/2, 1/2, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [h0, h1, h2]
  · refine ⟨1/2, 0, 1/2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [h0, h1, h2]
  · refine ⟨1, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [h0, h1, h2]
  · refine ⟨0, 1/2, 1/2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [h0, h1, h2]
  · refine ⟨0, 1, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [h0, h1, h2]
  · refine ⟨0, 0, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [h0, h1, h2]
  · exact absurd ⟨h0, h1, h2⟩ h

theorem src_single {D : Config n} {I : Finset (Fin n)} (h : ∀ J, J ≠ I → D.t J = 0) (k) (v) :
    D.src k v = D.ε I * D.t I * perpVol I k v :=
  sum_eq_single I (fun J _ hJ => by rw [h J hJ]; ring) (by simp)

theorem strict6 {v : Fin 6 → Fin 6} (hv : StrictMono v) : v = ![0, 1, 2, 3, 4, 5] := by
  have o1 : (v 0).val < (v 1).val := hv (by decide)
  have o2 : (v 1).val < (v 2).val := hv (by decide)
  have o3 : (v 2).val < (v 3).val := hv (by decide)
  have o4 : (v 3).val < (v 4).val := hv (by decide)
  have o5 : (v 4).val < (v 5).val := hv (by decide)
  have o6 := (v 5).isLt
  have a0 : v 0 = 0 := Fin.ext (show (v 0).val = 0 by omega)
  have a1 : v 1 = 1 := Fin.ext (show (v 1).val = 1 by omega)
  have a2 : v 2 = 2 := Fin.ext (show (v 2).val = 2 by omega)
  have a3 : v 3 = 3 := Fin.ext (show (v 3).val = 3 by omega)
  have a4 : v 4 = 4 := Fin.ext (show (v 4).val = 4 by omega)
  have a5 : v 5 = 5 := Fin.ext (show (v 5).val = 5 by omega)
  funext i; fin_cases i
  exacts [a0, a1, a2, a3, a4, a5]

theorem det_ne_zero_of_solution {D : Config 6} (hD : D.IsSolution) {I : Finset (Fin 6)} (hI : I.card = 3)
    (h : ∀ J, J ≠ I → D.t J = 0) (hL : 0 < D.Λ) {R P : Fin 6 → Fin 6 → ℝ} (hRP : Inv R P) {q0 q1 q2 : ℝ}
    (hH : Hom D.f (nf q0 q1 q2) R) (hb : ∀ a b, (a ∈ ({3, 4, 5} : Finset (Fin 6)) ↔ b ∈ I) ∨ R a b = 0) :
    q0 ≠ 0 ∧ q1 ≠ 0 ∧ q2 ≠ 0 := by
  by_contra hq
  obtain ⟨l0, l1, l2, h0, h1, h2, hs, e01, e02, e12⟩ := exists_wt hq
  have hc : (Iᶜ).card = 3 := by rw [card_compl, hI]; rfl
  have hC := hD.toCore
  have an := hC.anti
  have T : ∑ J, D.t J = D.t I := sum_eq_single I (fun J _ hJ => h J hJ) (by simp)
  have hF : 0 ≤ D.F2 := sum_nonneg fun q _ => nsq_nonneg _
  have L1 := hC.L1
  rw [T] at L1
  have hO : D.O I := by by_contra h'; linarith [hC.dbrane _ h']
  have hA : ∀ q, Odd q → D.F q = 0 := by
    rcases hC.type with hA | hB
    · exact hA
    · have := hC.iib_t (by norm_num) hB I (by omega) (by omega) (by omega)
      linarith
  obtain ⟨t1, t2, t3⟩ := hC.p6 hA (fun J hJ => h J fun e => hJ (e ▸ hc))
  rw [T] at t1
  rw [nsq0 (D.F 0) ![]] at t2 t3
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = D.F 0 ![] := ⟨_, rfl⟩
  have F0 : φ ≠ 0 := by
    intro e; rw [← hφ, e] at t2
    have := nsq_nonneg D.H; have := nsq_nonneg (D.F 4); have := nsq_nonneg (D.F 6)
    norm_num at t2; linarith
  obtain ⟨y, hy⟩ : ∃ y, φ * y = 1 := ⟨φ⁻¹, mul_inv_cancel₀ F0⟩
  obtain ⟨w, hw⟩ : ∃ w, w = wt l0 l1 l2 := ⟨_, rfl⟩
  have wv := wts l0 l1 l2
  rw [← hw] at wv
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := wv
  -- parity in the new basis
  have p2 := rot_par (I' := ({3, 4, 5} : Finset (Fin 6))) hb (hC.parF hO hc 2 1 0 1 (by norm_num) (by norm_num))
  have p4 := rot_par (I' := ({3, 4, 5} : Finset (Fin 6))) hb (hC.parF hO hc 4 0 (-1) 1 (by norm_num) (by norm_num))
  have p3 := rot_par (I' := ({3, 4, 5} : Finset (Fin 6))) hb (hC.parH hO)
  -- the source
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
  have S3 : ∀ v : Fin 3 → Fin 6, (∑ i, w (v i)) * rot R (D.src 3) v = rot R (D.src 3) v := by
    intro v
    by_cases hi : ∃ i, v i ∈ ({3, 4, 5} : Finset (Fin 6))
    · rw [src0 v hi, mul_zero]
    by_cases hv : Function.Injective v
    · push Not at hi
      have en : ∀ a : Fin 6, a ∉ ({3, 4, 5} : Finset (Fin 6)) → a = 0 ∨ a = 1 ∨ a = 2 := by decide +kernel
      have d01 : v 0 ≠ v 1 := hv.ne (by decide)
      have d02 : v 0 ≠ v 2 := hv.ne (by decide)
      have d12 : v 1 ≠ v 2 := hv.ne (by decide)
      have s1 : ∑ i, w (v i) = 1 := by
        rw [Fin.sum_univ_three]
        rcases en _ (hi 0) with x | x | x <;> rcases en _ (hi 1) with y | y | y <;> rcases en _ (hi 2) with z | z | z <;>
          first
          | exact absurd (x.trans y.symm) d01
          | exact absurd (x.trans z.symm) d02
          | exact absurd (y.trans z.symm) d12
          | (rw [x, y, z]; simp only [w0, w1, w2]; linear_combination hs)
      rw [s1, one_mul]
    · unfold Function.Injective at hv; push Not at hv
      obtain ⟨i, j, e, hij⟩ := hv
      rw [srcAlt.rot.eq_zero hij e, mul_zero]
  -- Bianchi identities
  have B2 : ∀ v : Fin 3 → Fin 6, dext D.f (D.F 2) v = φ * D.H v + 1 * D.src 3 v := by
    intro v
    have b := hC.bi2 v
    rw [wedge_scalar hC.altH (hC.altF 0), ← hφ] at b
    linear_combination b
  have B4 : ∀ v : Fin 5 → Fin 6, dext D.f (D.F 4) v = wedge D.H (D.F 2) v := by
    intro v
    have b := hC.bi4 v
    have z' : perpVol I 5 = 0 := Torus.pv_deg (by rw [hc]; decide)
    have z : D.src 5 v = 0 := by rw [src_single h, z']; simp
    rw [z] at b; linear_combination b
  have b2 : ∀ a b c : Fin 6, legs ({3, 4, 5} : Finset (Fin 6)) ![a, b, c] ≠ 3 →
      rot R D.H ![a, b, c] = y * dext (nf q0 q1 q2) (rot R (D.F 2)) ![a, b, c] := by
    intro a b c hl
    have e1 : dext (nf q0 q1 q2) (rot R (D.F 2)) ![a, b, c] = rot R (dext D.f (D.F 2)) ![a, b, c] := dext_gl hH _ _
    have e2 : rot R (dext D.f (D.F 2)) ![a, b, c] = rot R (fun v => φ * D.H v + 1 * D.src 3 v) ![a, b, c] :=
      congrArg (fun X : Ten 6 3 => rot R X ![a, b, c]) (funext B2)
    have e3 : rot R (D.src 3) ![a, b, c] = 0 := by
      refine src0 _ ?_
      by_contra hn
      push Not at hn
      apply hl
      unfold legs
      rw [Fin.sum_univ_three, if_neg (hn 0), if_neg (hn 1), if_neg (hn 2)]
    rw [e1, e2, rot_ax (fun v => φ * D.H v) (D.src 3), rot_mul, e3]
    linear_combination (-(rot R D.H ![a, b, c])) * hy
  have b4 : ∀ a b c d e : Fin 6, dext (nf q0 q1 q2) (rot R (D.F 4)) ![a, b, c, d, e]
      = wedge (rot R D.H) (rot R (D.F 2)) ![a, b, c, d, e] := by
    intro a b c d e
    have e1 : dext (nf q0 q1 q2) (rot R (D.F 4)) ![a, b, c, d, e] = rot R (dext D.f (D.F 4)) ![a, b, c, d, e] := dext_gl hH _ _
    have e2 : rot R (dext D.f (D.F 4)) ![a, b, c, d, e] = rot R (wedge D.H (D.F 2)) ![a, b, c, d, e] :=
      congrArg (fun X : Ten 6 5 => rot R X ![a, b, c, d, e]) (funext B4)
    rw [e1, e2]; exact (wedge_rot _ _ _).symm
  -- the variations in the new basis
  obtain ⟨B', hB'⟩ : ∃ B' : Ten 6 2, ∀ v, B' v = y * (((∑ i, wt l0 l1 l2 (v i)) - 1) * rot R (D.F 2) v) := ⟨_, fun _ => rfl⟩
  have aB' : Alt B' := fun v σ => by
    have e1 : ∑ i, wt l0 l1 l2 ((v ∘ σ) i) = ∑ i, wt l0 l1 l2 (v i) := Equiv.sum_comp σ (fun i => wt l0 l1 l2 (v i))
    rw [hB', hB', e1, (hC.altF 2).rot v σ]; ring
  obtain ⟨C', aC', hC4, hC6⟩ := normal_var h0 h1 h2 e01 e02 e12 (hC.altF 2).rot (hC.altF 4).rot p2 p3 p4 hC.altH.rot b2 b4 aB' hB'
  obtain ⟨B, hB⟩ : ∃ B, B = rot P B' := ⟨_, rfl⟩
  obtain ⟨C, hCd⟩ : ∃ C, C = rot P C' := ⟨_, rfl⟩
  have aB : Alt B := by rw [hB]; exact aB'.rot
  have aC : Alt C := by rw [hCd]; exact aC'.rot
  have rB : rot R B = B' := by rw [hB]; exact funext (rot_inv' hRP.symm B')
  have rC : rot R C = C' := by rw [hCd]; exact funext (rot_inv' hRP.symm C')
  have hΔ := diagDer_spec (w := w) hRP
  have hDer : IsDer D.f (diagDer R P w) := isDer_gl hRP hH (by rw [hw]; exact nf_wt h0 h1 h2 hs)
  have tr1 : ∑ x, diagDer R P w x x = 3 := by
    have : ∑ x, diagDer R P w x x = ∑ a, w a * ∑ x, R a x * P x a := by
      unfold diagDer; rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [this]; simp only [hRP.l, eq_self, if_true, mul_one]
    rw [Fin.sum_univ_six, w0, w1, w2, w3, w4, w5]; ring
  have tr2 : ∑ x, (if x ∈ I then diagDer R P w x x else 0) = 2 := by
    have : ∑ x, (if x ∈ I then diagDer R P w x x else 0)
        = ∑ a, w a * (if a ∈ ({3, 4, 5} : Finset (Fin 6)) then 1 else 0) := by
      have e1 : ∀ a, ∑ x, (if x ∈ I then P x a * w a * R a x else 0)
          = w a * (if a ∈ ({3, 4, 5} : Finset (Fin 6)) then 1 else 0) := by
        intro a
        by_cases ha : a ∈ ({3, 4, 5} : Finset (Fin 6))
        · have k := hRP.l a a
          rw [if_pos rfl] at k
          rw [if_pos ha, ← k, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ I
          · rw [if_pos hx]; ring
          · rw [if_neg hx, (hb a x).resolve_left fun e => hx (e.1 ha)]; ring
        · rw [if_neg ha, mul_zero]
          refine sum_eq_zero fun x _ => ?_
          by_cases hx : x ∈ I
          · rw [if_pos hx, (hb a x).resolve_left fun e => ha (e.2 hx)]; ring
          · rw [if_neg hx]
      rw [← sum_congr rfl fun a _ => e1 a, sum_comm]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ I
      · simp only [if_pos hx]; rfl
      · simp only [if_neg hx, sum_const_zero]
    rw [this, Fin.sum_univ_six, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide),
      if_pos (by decide), if_pos (by decide), w3, w4, w5]
    linear_combination (-1) * hs
  generalize diagDer R P w = Δ at hΔ hDer tr1 tr2
  have dg : ∀ {q} (A : Ten 6 q) (v), rot R (der Δ A) v = (∑ i, w (v i)) * rot R A v := fun A v => der_gl hΔ A v
  -- equation (o6var) in the orthonormal frame
  have c2 : ∀ v : Fin 2 → Fin 6, φ * B v = der Δ (D.F 2) v + (-1) * D.F 2 v := by
    refine rot_inj hRP (A := fun v => φ * B v) (B := fun v => der Δ (D.F 2) v + (-1) * D.F 2 v) fun v => ?_
    rw [rot_mul, rot_ax (der Δ (D.F 2)) (D.F 2), dg, rB, hB', ← hw]
    linear_combination ((∑ i, w (v i)) - 1) * rot R (D.F 2) v * hy
  have csrc : ∀ v : Fin 3 → Fin 6, der Δ (D.src 3) v = D.src 3 v :=
    rot_inj hRP fun v => by rw [dg, S3]
  have cH : ∀ v : Fin 3 → Fin 6, dext D.f B v = der Δ D.H v + (-1) * D.H v := by
    intro v
    have eB : B = fun v => y * der Δ (D.F 2) v + (-y) * D.F 2 v := funext fun v => by
      linear_combination (-(B v)) * hy + y * c2 v
    have e1 : dext D.f B v = y * dext D.f (der Δ (D.F 2)) v + (-y) * dext D.f (D.F 2) v := by
      rw [eB]; exact dext_lin _ _ _ _ _ _
    have ev : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
    have e2 : dext D.f (der Δ (D.F 2)) v = der Δ (dext D.f (D.F 2)) v := by
      rw [ev]; exact dext_der an hDer _ _ _ _
    have e3 : der Δ (dext D.f (D.F 2)) v = φ * der Δ D.H v + 1 * der Δ (D.src 3) v := by
      rw [← der_lin]; exact congrArg (fun X : Ten 6 3 => der Δ X v) (funext B2)
    rw [e1, e2, e3, B2, csrc]
    linear_combination (der Δ D.H v - D.H v) * hy
  have c4 : ∀ v : Fin (2 + 2) → Fin 6, wedge B (D.F 2) v + 1 * dext D.f C v
      = der Δ (D.F 4) v + (-2) * D.F 4 v := by
    refine rot_inj hRP (A := fun v : Fin (2 + 2) → Fin 6 => wedge B (D.F 2) v + 1 * dext D.f C v)
      (B := fun v => der Δ (D.F 4) v + (-2) * D.F 4 v) fun v => ?_
    have e1 := rot_ax (R := R) (wedge B (D.F 2)) (dext D.f C) 1 v
    have e2 := rot_ax (R := R) (der Δ (D.F 4)) (D.F 4) (-2) v
    have e3 : wedge B' (rot R (D.F 2)) v = rot R (wedge B (D.F 2)) v := by rw [← rB]; exact wedge_rot _ _ _
    have e4 : dext (nf q0 q1 q2) C' v = rot R (dext D.f C) v := by rw [← rC]; exact dext_gl hH _ _
    have e5 := hC4 v
    rw [e3, e4, ← hw] at e5
    have e6 : rot R (der Δ (D.F 4)) v = (∑ i, w (v i)) * rot R (D.F 4) v := dg (D.F 4) v
    refine e1.trans (Eq.trans ?_ e2.symm)
    rw [e6]
    linear_combination e5
  have c6 : ∀ v : Fin 6 → Fin 6, wedge B (D.F 4) v = wedge D.H C v := by
    refine rot_inj hRP (A := (wedge B (D.F 4) : Ten 6 6)) (B := (wedge D.H C : Ten 6 6)) fun v => ?_
    have e1 : rot R (wedge B (D.F 4)) = wedge B' (rot R (D.F 4)) := by rw [← rB]; exact funext fun v => (wedge_rot _ _ v).symm
    have e2 : rot R (wedge D.H C) = wedge (rot R D.H) C' := by rw [← rC]; exact funext fun v => (wedge_rot _ _ v).symm
    refine (congrFun e1 v).trans (Eq.trans ?_ (congrFun e2 v).symm)
    refine Alt.sorted (A := (wedge B' (rot R (D.F 4)) : Ten 6 6)) (B := (wedge (rot R D.H) C' : Ten 6 6))
      (Alt.wedge _ _) (Alt.wedge _ _) (fun v hv => ?_) v
    rw [strict6 hv]; exact hC6
  have c7 : ∀ v : Fin 6 → Fin 6, der Δ (D.F 6) v = 3 * D.F 6 v := by
    refine rot_inj hRP (A := der Δ (D.F 6)) (B := fun v => 3 * D.F 6 v) fun v => ?_
    rw [dg, rot_mul]
    by_cases hv : Function.Injective v
    · have : ∑ i, w (v i) = 3 := by
        rw [(Finite.injective_iff_bijective.1 hv).sum_comp w, Fin.sum_univ_six, w0, w1, w2, w3, w4, w5]; ring
      rw [this]
    · unfold Function.Injective at hv; push Not at hv
      obtain ⟨i, j, e, hij⟩ := hv
      rw [(hC.altF 6).rot.eq_zero hij e]; ring
  -- flux equations
  have f1 := hD.fluxB B aB
  have f1' : ∑ q ∈ range 5, ip (wedge B (D.F q)) (D.F (2 + q)) = ip (wedge B (D.F 0)) (D.F (2 + 0))
      + ip (wedge B (D.F 2)) (D.F (2 + 2)) + ip (wedge B (D.F 4)) (D.F (2 + 4)) := by
    simp only [sum_range_succ, sum_range_zero]
    rw [show D.F (2 + 1) = 0 from hA _ (by decide), show D.F (2 + 3) = 0 from hA _ (by decide), ip_zero_right, ip_zero_right]
    ring
  have f2 := hD.fluxC 2 C aC
  have g1 : ip (dext D.f B) D.H = ip (der Δ D.H) D.H + (-1) * nsq D.H := by
    rw [show nsq D.H = ip D.H D.H from rfl, ← ip_ax]
    exact congrArg (fun X : Ten 6 3 => ip X D.H) (funext cH)
  have g2 : ip (wedge B (D.F 0)) (D.F (2 + 0)) = ip (der Δ (D.F 2)) (D.F 2) + (-1) * nsq (D.F 2) := by
    rw [show nsq (D.F 2) = ip (D.F 2) (D.F 2) from rfl, ← ip_ax]
    refine congrArg (fun X : Ten 6 2 => ip X (D.F 2)) (funext fun v => ?_)
    refine (wedge_scalar aB (hC.altF 0) v).trans ?_
    rw [← hφ]; exact c2 v
  have g4 : ip (wedge B (D.F 2)) (D.F (2 + 2)) + 1 * ip (dext D.f C) (D.F (2 + 2))
      = ip (der Δ (D.F 4)) (D.F 4) + (-2) * nsq (D.F 4) := by
    rw [show nsq (D.F 4) = ip (D.F 4) (D.F 4) from rfl, ← ip_ax, ← ip_ax]
    exact congrArg (fun X : Ten 6 (2 + 2) => ip X (D.F (2 + 2))) (funext c4)
  have g6 : ip (wedge B (D.F 4)) (D.F (2 + 4)) = ip (wedge D.H C) (D.F (3 + (2 + 1))) :=
    congrArg (fun X : Ten 6 6 => ip X (D.F 6)) (funext c6)
  have g7 : ip (der Δ (D.F 6)) (D.F 6) = 3 * nsq (D.F 6) := by
    have e1 : ip (der Δ (D.F 6)) (D.F 6) = ip (fun v => (0 : Ten 6 6) v + 3 * D.F 6 v) (D.F 6) :=
      congrArg (fun X : Ten 6 6 => ip X (D.F 6)) (funext fun v => by rw [c7]; simp)
    rw [e1, ip_ax]
    have : ip (0 : Ten 6 6) (D.F 6) = 0 := by simp [ip]
    rw [this, zero_add]; rfl
  -- the Einstein equation contracted with the derivation
  have R0 := ric_der an hDer
  have E : ∀ x y, Δ x y * ric D.f x y = 1 / 2 * (Δ x y * cip D.H D.H x y)
      + 1 / 2 * (Δ x y * cip (m := 1) (D.F 2) (D.F 2) x y) + 1 / 2 * (Δ x y * cip (m := 3) (D.F 4) (D.F 4) x y)
      + 1 / 2 * (Δ x y * cip (m := 5) (D.F 6) (D.F 6) x y)
      + if x = y then 1 / 2 * D.t I * (if x ∈ I then Δ x x else 0) - 1 / 4 * (D.t I + D.F2) * Δ x x else 0 := by
    intro x y
    have Sx : ∑ J, (if x ∈ J then D.t J else 0) = if x ∈ I then D.t I else 0 :=
      sum_eq_single I (fun J _ hJ => by rw [h J hJ, ite_self]) (by simp)
    rw [hC.ein x y, T, Sx]
    simp only [sum_range_succ, sum_range_zero, hA 1 (by decide), hA 3 (by decide), hA 5 (by decide), cip_zero, Nat.reduceAdd]
    by_cases hxy : x = y
    · subst hxy
      simp only [eq_self, if_true]
      by_cases hx : x ∈ I
      · simp only [if_pos hx]; ring
      · simp only [if_neg hx]; ring
    · simp only [if_neg hxy]; ring
  have dgsum : ∑ x, ∑ y, (if x = y then 1 / 2 * D.t I * (if x ∈ I then Δ x x else 0) - 1 / 4 * (D.t I + D.F2) * Δ x x else 0)
      = D.t I - 3 / 4 * (D.t I + D.F2) := by
    have : ∀ x : Fin 6, ∑ y, (if x = y then 1 / 2 * D.t I * (if x ∈ I then Δ x x else 0) - 1 / 4 * (D.t I + D.F2) * Δ x x else 0)
        = 1 / 2 * D.t I * (if x ∈ I then Δ x x else 0) - 1 / 4 * (D.t I + D.F2) * Δ x x := fun x => by
      rw [sum_ite_eq, if_pos (mem_univ _)]
    rw [sum_congr rfl fun x _ => this x, sum_sub_distrib, ← mul_sum, ← mul_sum, tr1, tr2]; ring
  rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => E x y] at R0
  simp only [sum_add_distrib] at R0
  rw [dgsum] at R0
  simp only [← mul_sum (a := (1 / 2 : ℝ))] at R0
  have i1 := ip_der (Δ := Δ) (m := 2) hC.altH
  have i2 := ip_der (Δ := Δ) (m := 1) (hC.altF 2)
  have i4 := ip_der (Δ := Δ) (m := 3) (hC.altF 4)
  have i6 := ip_der (Δ := Δ) (m := 5) (hC.altF 6)
  rw [← i1, ← i2, ← i4, ← i6] at R0
  rw [f1'] at f1
  linarith

end QGdS
#print axioms QGdS.det_ne_zero_of_solution
