import QGdSWedge
import QGdSGL

/-! # The normal form of the algebra and the variation of the fluxes for `det Q = 0`

`nf q0 q1 q2` are the structure constants `[e_i, e_j] = ε_{ijk} E^k`, `[E^k, e_l] = ε^{kml} q_l e_m`,
`[E^k, E^l] = -ε^{klp} q_p E^p` with `E^k = e_{3+k}`. `normal_var` is equation (o6var) of the paper in this frame, for every
rank of `diag (q0, q1, q2)` at once. The component facts were written by a script; Lean checks them. -/

namespace QGdS
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-- Structure constants of the algebra with `Q = diag (q0, q1, q2)`. -/
def nf (q0 q1 q2 : ℝ) (a b c : Fin 6) : ℝ := (![![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -q1], ![0, 0, 0, 0, q2, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, -q2, 0, 0, 0], ![0, q1, 0,
  0, 0, 0]], ![![0, 0, 0, 0, 0, q0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, -q2, 0, 0], ![0, 0, q2, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
  ![-q0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, -q0, 0], ![0, 0, 0, q1, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, -q1, 0, 0, 0, 0], ![q0, 0,
  0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, -q0], ![0, 0, 0, 0, q0, 0]], ![![0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0,
  0, 0, q1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, -q1, 0, 0]], ![![0, 1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, -q2, 0], ![0, 0, 0, q2, 0, 0], ![0, 0, 0, 0, 0, 0]]] : Fin 6 → Fin 6 → Fin 6 → ℝ) a b c

/-- The weights of the derivation. -/
def wt (l0 l1 l2 : ℝ) : Fin 6 → ℝ := ![l0, l1, l2, 1 - l0, 1 - l1, 1 - l2]

theorem wts (l0 l1 l2 : ℝ) : wt l0 l1 l2 0 = l0 ∧ wt l0 l1 l2 1 = l1 ∧ wt l0 l1 l2 2 = l2 ∧ wt l0 l1 l2 3 = 1 - l0
    ∧ wt l0 l1 l2 4 = 1 - l1 ∧ wt l0 l1 l2 5 = 1 - l2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem nfs (q0 q1 q2 : ℝ) (X : Fin 6 → ℝ) : (∑ u, nf q0 q1 q2 u 0 0 * X u = 0) ∧
    (∑ u, nf q0 q1 q2 u 0 1 * X u = X 5) ∧
    (∑ u, nf q0 q1 q2 u 0 2 * X u = -X 4) ∧
    (∑ u, nf q0 q1 q2 u 0 3 * X u = 0) ∧
    (∑ u, nf q0 q1 q2 u 0 4 * X u = -q0 * X 2) ∧
    (∑ u, nf q0 q1 q2 u 0 5 * X u = q0 * X 1) ∧
    (∑ u, nf q0 q1 q2 u 1 0 * X u = -X 5) ∧
    (∑ u, nf q0 q1 q2 u 1 1 * X u = 0) ∧
    (∑ u, nf q0 q1 q2 u 1 2 * X u = X 3) ∧
    (∑ u, nf q0 q1 q2 u 1 3 * X u = q1 * X 2) ∧
    (∑ u, nf q0 q1 q2 u 1 4 * X u = 0) ∧
    (∑ u, nf q0 q1 q2 u 1 5 * X u = -q1 * X 0) ∧
    (∑ u, nf q0 q1 q2 u 2 0 * X u = X 4) ∧
    (∑ u, nf q0 q1 q2 u 2 1 * X u = -X 3) ∧
    (∑ u, nf q0 q1 q2 u 2 2 * X u = 0) ∧
    (∑ u, nf q0 q1 q2 u 2 3 * X u = -q2 * X 1) ∧
    (∑ u, nf q0 q1 q2 u 2 4 * X u = q2 * X 0) ∧
    (∑ u, nf q0 q1 q2 u 2 5 * X u = 0) ∧
    (∑ u, nf q0 q1 q2 u 3 0 * X u = 0) ∧
    (∑ u, nf q0 q1 q2 u 3 1 * X u = -q1 * X 2) ∧
    (∑ u, nf q0 q1 q2 u 3 2 * X u = q2 * X 1) ∧
    (∑ u, nf q0 q1 q2 u 3 3 * X u = 0) ∧
    (∑ u, nf q0 q1 q2 u 3 4 * X u = -q2 * X 5) ∧
    (∑ u, nf q0 q1 q2 u 3 5 * X u = q1 * X 4) ∧
    (∑ u, nf q0 q1 q2 u 4 0 * X u = q0 * X 2) ∧
    (∑ u, nf q0 q1 q2 u 4 1 * X u = 0) ∧
    (∑ u, nf q0 q1 q2 u 4 2 * X u = -q2 * X 0) ∧
    (∑ u, nf q0 q1 q2 u 4 3 * X u = q2 * X 5) ∧
    (∑ u, nf q0 q1 q2 u 4 4 * X u = 0) ∧
    (∑ u, nf q0 q1 q2 u 4 5 * X u = -q0 * X 3) ∧
    (∑ u, nf q0 q1 q2 u 5 0 * X u = -q0 * X 1) ∧
    (∑ u, nf q0 q1 q2 u 5 1 * X u = q1 * X 0) ∧
    (∑ u, nf q0 q1 q2 u 5 2 * X u = 0) ∧
    (∑ u, nf q0 q1 q2 u 5 3 * X u = -q1 * X 4) ∧
    (∑ u, nf q0 q1 q2 u 5 4 * X u = q0 * X 3) ∧
    (∑ u, nf q0 q1 q2 u 5 5 * X u = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Fin.sum_univ_six] <;> simp [nf]

theorem nf_anti (q0 q1 q2 : ℝ) (a b c) : nf q0 q1 q2 a b c = -nf q0 q1 q2 a c b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [nf]

theorem nf_par (q0 q1 q2 : ℝ) (a b c : Fin 6) (h : Odd (legs ({3, 4, 5} : Finset (Fin 6)) ![a, b, c])) : nf q0 q1 q2 a b c = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> first | rfl | exact absurd h (by decide)

/-- The weights respect the bracket. -/
theorem nf_wt {q0 q1 q2 l0 l1 l2 : ℝ} (h0 : l0 * q0 = 0) (h1 : l1 * q1 = 0) (h2 : l2 * q2 = 0) (hs : l0 + l1 + l2 = 1)
    (X : Fin 6 → ℝ) (b c : Fin 6) :
    ∑ d, nf q0 q1 q2 d b c * ((wt l0 l1 l2 d - wt l0 l1 l2 b - wt l0 l1 l2 c) * X d) = 0 := by
  have w00 : ∑ d, nf q0 q1 q2 d 0 0 * ((wt l0 l1 l2 d - wt l0 l1 l2 0 - wt l0 l1 l2 0) * X d) = 0 := by
    simp only [nfs, wts]
  have w01 : ∑ d, nf q0 q1 q2 d 0 1 * ((wt l0 l1 l2 d - wt l0 l1 l2 0 - wt l0 l1 l2 1) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (-1)*(1)*(X 5)*hs + (0)*(X 5)*h2
  have w02 : ∑ d, nf q0 q1 q2 d 0 2 * ((wt l0 l1 l2 d - wt l0 l1 l2 0 - wt l0 l1 l2 2) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (-1)*(-1)*(X 4)*hs + (0)*(X 4)*h2
  have w03 : ∑ d, nf q0 q1 q2 d 0 3 * ((wt l0 l1 l2 d - wt l0 l1 l2 0 - wt l0 l1 l2 3) * X d) = 0 := by
    simp only [nfs, wts]
  have w04 : ∑ d, nf q0 q1 q2 d 0 4 * ((wt l0 l1 l2 d - wt l0 l1 l2 0 - wt l0 l1 l2 4) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (1)*(-q0)*(X 2)*hs + (2)*(X 2)*h0
  have w05 : ∑ d, nf q0 q1 q2 d 0 5 * ((wt l0 l1 l2 d - wt l0 l1 l2 0 - wt l0 l1 l2 5) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (1)*(q0)*(X 1)*hs + (-2)*(X 1)*h0
  have w10 : ∑ d, nf q0 q1 q2 d 1 0 * ((wt l0 l1 l2 d - wt l0 l1 l2 1 - wt l0 l1 l2 0) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (-1)*(-1)*(X 5)*hs + (0)*(X 5)*h2
  have w11 : ∑ d, nf q0 q1 q2 d 1 1 * ((wt l0 l1 l2 d - wt l0 l1 l2 1 - wt l0 l1 l2 1) * X d) = 0 := by
    simp only [nfs, wts]
  have w12 : ∑ d, nf q0 q1 q2 d 1 2 * ((wt l0 l1 l2 d - wt l0 l1 l2 1 - wt l0 l1 l2 2) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (-1)*(1)*(X 3)*hs + (0)*(X 3)*h2
  have w13 : ∑ d, nf q0 q1 q2 d 1 3 * ((wt l0 l1 l2 d - wt l0 l1 l2 1 - wt l0 l1 l2 3) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (1)*(q1)*(X 2)*hs + (-2)*(X 2)*h1
  have w14 : ∑ d, nf q0 q1 q2 d 1 4 * ((wt l0 l1 l2 d - wt l0 l1 l2 1 - wt l0 l1 l2 4) * X d) = 0 := by
    simp only [nfs, wts]
  have w15 : ∑ d, nf q0 q1 q2 d 1 5 * ((wt l0 l1 l2 d - wt l0 l1 l2 1 - wt l0 l1 l2 5) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (1)*(-q1)*(X 0)*hs + (2)*(X 0)*h1
  have w20 : ∑ d, nf q0 q1 q2 d 2 0 * ((wt l0 l1 l2 d - wt l0 l1 l2 2 - wt l0 l1 l2 0) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (-1)*(1)*(X 4)*hs + (0)*(X 4)*h2
  have w21 : ∑ d, nf q0 q1 q2 d 2 1 * ((wt l0 l1 l2 d - wt l0 l1 l2 2 - wt l0 l1 l2 1) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (-1)*(-1)*(X 3)*hs + (0)*(X 3)*h2
  have w22 : ∑ d, nf q0 q1 q2 d 2 2 * ((wt l0 l1 l2 d - wt l0 l1 l2 2 - wt l0 l1 l2 2) * X d) = 0 := by
    simp only [nfs, wts]
  have w23 : ∑ d, nf q0 q1 q2 d 2 3 * ((wt l0 l1 l2 d - wt l0 l1 l2 2 - wt l0 l1 l2 3) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (1)*(-q2)*(X 1)*hs + (2)*(X 1)*h2
  have w24 : ∑ d, nf q0 q1 q2 d 2 4 * ((wt l0 l1 l2 d - wt l0 l1 l2 2 - wt l0 l1 l2 4) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (1)*(q2)*(X 0)*hs + (-2)*(X 0)*h2
  have w25 : ∑ d, nf q0 q1 q2 d 2 5 * ((wt l0 l1 l2 d - wt l0 l1 l2 2 - wt l0 l1 l2 5) * X d) = 0 := by
    simp only [nfs, wts]
  have w30 : ∑ d, nf q0 q1 q2 d 3 0 * ((wt l0 l1 l2 d - wt l0 l1 l2 3 - wt l0 l1 l2 0) * X d) = 0 := by
    simp only [nfs, wts]
  have w31 : ∑ d, nf q0 q1 q2 d 3 1 * ((wt l0 l1 l2 d - wt l0 l1 l2 3 - wt l0 l1 l2 1) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (1)*(-q1)*(X 2)*hs + (2)*(X 2)*h1
  have w32 : ∑ d, nf q0 q1 q2 d 3 2 * ((wt l0 l1 l2 d - wt l0 l1 l2 3 - wt l0 l1 l2 2) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (1)*(q2)*(X 1)*hs + (-2)*(X 1)*h2
  have w33 : ∑ d, nf q0 q1 q2 d 3 3 * ((wt l0 l1 l2 d - wt l0 l1 l2 3 - wt l0 l1 l2 3) * X d) = 0 := by
    simp only [nfs, wts]
  have w34 : ∑ d, nf q0 q1 q2 d 3 4 * ((wt l0 l1 l2 d - wt l0 l1 l2 3 - wt l0 l1 l2 4) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (1)*(-q2)*(X 5)*hs + (2)*(X 5)*h2
  have w35 : ∑ d, nf q0 q1 q2 d 3 5 * ((wt l0 l1 l2 d - wt l0 l1 l2 3 - wt l0 l1 l2 5) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (1)*(q1)*(X 4)*hs + (-2)*(X 4)*h1
  have w40 : ∑ d, nf q0 q1 q2 d 4 0 * ((wt l0 l1 l2 d - wt l0 l1 l2 4 - wt l0 l1 l2 0) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (1)*(q0)*(X 2)*hs + (-2)*(X 2)*h0
  have w41 : ∑ d, nf q0 q1 q2 d 4 1 * ((wt l0 l1 l2 d - wt l0 l1 l2 4 - wt l0 l1 l2 1) * X d) = 0 := by
    simp only [nfs, wts]
  have w42 : ∑ d, nf q0 q1 q2 d 4 2 * ((wt l0 l1 l2 d - wt l0 l1 l2 4 - wt l0 l1 l2 2) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (1)*(-q2)*(X 0)*hs + (2)*(X 0)*h2
  have w43 : ∑ d, nf q0 q1 q2 d 4 3 * ((wt l0 l1 l2 d - wt l0 l1 l2 4 - wt l0 l1 l2 3) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (1)*(q2)*(X 5)*hs + (-2)*(X 5)*h2
  have w44 : ∑ d, nf q0 q1 q2 d 4 4 * ((wt l0 l1 l2 d - wt l0 l1 l2 4 - wt l0 l1 l2 4) * X d) = 0 := by
    simp only [nfs, wts]
  have w45 : ∑ d, nf q0 q1 q2 d 4 5 * ((wt l0 l1 l2 d - wt l0 l1 l2 4 - wt l0 l1 l2 5) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (1)*(-q0)*(X 3)*hs + (2)*(X 3)*h0
  have w50 : ∑ d, nf q0 q1 q2 d 5 0 * ((wt l0 l1 l2 d - wt l0 l1 l2 5 - wt l0 l1 l2 0) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (1)*(-q0)*(X 1)*hs + (2)*(X 1)*h0
  have w51 : ∑ d, nf q0 q1 q2 d 5 1 * ((wt l0 l1 l2 d - wt l0 l1 l2 5 - wt l0 l1 l2 1) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (1)*(q1)*(X 0)*hs + (-2)*(X 0)*h1
  have w52 : ∑ d, nf q0 q1 q2 d 5 2 * ((wt l0 l1 l2 d - wt l0 l1 l2 5 - wt l0 l1 l2 2) * X d) = 0 := by
    simp only [nfs, wts]
  have w53 : ∑ d, nf q0 q1 q2 d 5 3 * ((wt l0 l1 l2 d - wt l0 l1 l2 5 - wt l0 l1 l2 3) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (1)*(-q1)*(X 4)*hs + (2)*(X 4)*h1
  have w54 : ∑ d, nf q0 q1 q2 d 5 4 * ((wt l0 l1 l2 d - wt l0 l1 l2 5 - wt l0 l1 l2 4) * X d) = 0 := by
    simp only [nfs, wts]
    linear_combination (1)*(q0)*(X 3)*hs + (-2)*(X 3)*h0
  have w55 : ∑ d, nf q0 q1 q2 d 5 5 * ((wt l0 l1 l2 d - wt l0 l1 l2 5 - wt l0 l1 l2 5) * X d) = 0 := by
    simp only [nfs, wts]
  fin_cases b <;> fin_cases c
  exacts [w00, w01, w02, w03, w04, w05, w10, w11, w12, w13, w14, w15, w20, w21, w22, w23, w24, w25, w30, w31, w32, w33, w34, w35, w40, w41, w42, w43, w44, w45, w50, w51, w52, w53, w54, w55]

theorem pair {a b x z la lb : ℝ} (h : b * x = a * z) (ha : la * a = 0) (hb : lb * b = 0)
    (e : a = 0 → b = 0 → la = lb) : ∃ s, a * s = (lb - la) * x ∧ b * s = (la - lb) * z := by
  by_cases h1 : a = 0
  · by_cases h2 : b = 0
    · refine ⟨0, ?_, ?_⟩ <;> rw [e h1 h2] <;> ring
    · have hl : lb = 0 := (mul_eq_zero.1 hb).resolve_right h2
      refine ⟨la * z / b, ?_, ?_⟩
      · have : x = 0 := by rw [h1, zero_mul] at h; exact (mul_eq_zero.1 h).resolve_left h2
        rw [h1, hl, this]; ring
      · rw [hl]; field_simp; ring
  · have hl : la = 0 := (mul_eq_zero.1 ha).resolve_right h1
    refine ⟨lb * x / a, ?_, ?_⟩
    · rw [hl]; field_simp; ring
    · have : lb * z = 0 := by
        refine (mul_eq_zero.1 (?_ : a * (lb * z) = 0)).resolve_left h1
        linear_combination x * hb - lb * h
      rw [hl]; field_simp; linear_combination x * hb + a * this

/-- A table for the three-form `C`. -/
def tb (s01 s02 s12 : ℝ) (x y z : Fin 6) : ℝ :=
  if x = 1 ∧ y = 2 ∧ z = 4 then s01 else if x = 1 ∧ y = 2 ∧ z = 5 then s02 else if x = 0 ∧ y = 2 ∧ z = 5 then -s12 else 0

/-- **Equation (o6var)** in the normal form, for all ranks of `Q` with `det Q = 0`. The weights `l` vanish off the kernel of
`Q`, are equal on it and have sum one; `y = 1/F₀`. -/
theorem normal_var {q0 q1 q2 l0 l1 l2 y : ℝ} (h0 : l0 * q0 = 0) (h1 : l1 * q1 = 0) (h2 : l2 * q2 = 0)
    (e01 : q0 = 0 → q1 = 0 → l0 = l1) (e02 : q0 = 0 → q2 = 0 → l0 = l2) (e12 : q1 = 0 → q2 = 0 → l1 = l2)
    {H : Ten 6 3} {F2 : Ten 6 2} {F4 : Ten 6 4} (a2 : Alt F2) (a4 : Alt F4)
    (p2 : ∀ v, Odd (legs ({3, 4, 5} : Finset (Fin 6)) v + 1) → F2 v = 0)
    (p3 : ∀ v, Odd (legs ({3, 4, 5} : Finset (Fin 6)) v + 1) → H v = 0)
    (p4 : ∀ v, Odd (legs ({3, 4, 5} : Finset (Fin 6)) v + 0) → F4 v = 0) (aH : Alt H)
    (b2 : ∀ a b c : Fin 6, legs ({3, 4, 5} : Finset (Fin 6)) ![a, b, c] ≠ 3 →
      H ![a, b, c] = y * dext (nf q0 q1 q2) F2 ![a, b, c])
    (b4 : ∀ a b c d e, dext (nf q0 q1 q2) F4 ![a, b, c, d, e] = wedge H F2 ![a, b, c, d, e])
    {B : Ten 6 2} (aB : Alt B) (hB : ∀ v, B v = y * (((∑ i, wt l0 l1 l2 (v i)) - 1) * F2 v)) :
    ∃ C : Ten 6 3, Alt C ∧ (∀ v : Fin (2 + 2) → Fin 6, wedge B F2 v + dext (nf q0 q1 q2) C v
        = ((∑ i, wt l0 l1 l2 (v i)) - 2) * (F4 : Ten 6 (2 + 2)) v)
      ∧ wedge B F4 ![0, 1, 2, 3, 4, 5] = wedge H C ![0, 1, 2, 3, 4, 5] := by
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
  have h013 : H ![0, 1, 3] = 0 := p3 ![0, 1, 3] (by decide)
  have h014 : H ![0, 1, 4] = 0 := p3 ![0, 1, 4] (by decide)
  have h015 : H ![0, 1, 5] = 0 := p3 ![0, 1, 5] (by decide)
  have h023 : H ![0, 2, 3] = 0 := p3 ![0, 2, 3] (by decide)
  have h024 : H ![0, 2, 4] = 0 := p3 ![0, 2, 4] (by decide)
  have h025 : H ![0, 2, 5] = 0 := p3 ![0, 2, 5] (by decide)
  have h034 : H ![0, 3, 4] = y * (-(F2 ![0, 5])*q2 - (F2 ![2, 3])*q0) := by
    rw [b2 0 3 4 (by decide), dext_two na]; simp only [sum_add_distrib, nfs]
    simp only [u00, u01, u02, u10, u11, u12, u20, u21, u22, u30, u31, u32, u33, u34, u35, u40, u41, u42, u43, u44, u45, u50, u51, u52, u53, u54, u55]; ring
  have h035 : H ![0, 3, 5] = y * ((F2 ![0, 4])*q1 + (F2 ![1, 3])*q0) := by
    rw [b2 0 3 5 (by decide), dext_two na]; simp only [sum_add_distrib, nfs]
    simp only [u00, u01, u02, u10, u11, u12, u20, u21, u22, u30, u31, u32, u33, u34, u35, u40, u41, u42, u43, u44, u45, u50, u51, u52, u53, u54, u55]; ring
  have h045 : H ![0, 4, 5] = y * (-(F2 ![0, 3])*q0 + (F2 ![1, 4])*q0 + (F2 ![2, 5])*q0) := by
    rw [b2 0 4 5 (by decide), dext_two na]; simp only [sum_add_distrib, nfs]
    simp only [u00, u01, u02, u10, u11, u12, u20, u21, u22, u30, u31, u32, u33, u34, u35, u40, u41, u42, u43, u44, u45, u50, u51, u52, u53, u54, u55]; ring
  have h123 : H ![1, 2, 3] = 0 := p3 ![1, 2, 3] (by decide)
  have h124 : H ![1, 2, 4] = 0 := p3 ![1, 2, 4] (by decide)
  have h125 : H ![1, 2, 5] = 0 := p3 ![1, 2, 5] (by decide)
  have h134 : H ![1, 3, 4] = y * (-(F2 ![1, 5])*q2 - (F2 ![2, 4])*q1) := by
    rw [b2 1 3 4 (by decide), dext_two na]; simp only [sum_add_distrib, nfs]
    simp only [u00, u01, u02, u10, u11, u12, u20, u21, u22, u30, u31, u32, u33, u34, u35, u40, u41, u42, u43, u44, u45, u50, u51, u52, u53, u54, u55]; ring
  have h135 : H ![1, 3, 5] = y * (-(F2 ![0, 3])*q1 + (F2 ![1, 4])*q1 - (F2 ![2, 5])*q1) := by
    rw [b2 1 3 5 (by decide), dext_two na]; simp only [sum_add_distrib, nfs]
    simp only [u00, u01, u02, u10, u11, u12, u20, u21, u22, u30, u31, u32, u33, u34, u35, u40, u41, u42, u43, u44, u45, u50, u51, u52, u53, u54, u55]; ring
  have h145 : H ![1, 4, 5] = y * (-(F2 ![0, 4])*q1 - (F2 ![1, 3])*q0) := by
    rw [b2 1 4 5 (by decide), dext_two na]; simp only [sum_add_distrib, nfs]
    simp only [u00, u01, u02, u10, u11, u12, u20, u21, u22, u30, u31, u32, u33, u34, u35, u40, u41, u42, u43, u44, u45, u50, u51, u52, u53, u54, u55]; ring
  have h234 : H ![2, 3, 4] = y * ((F2 ![0, 3])*q2 + (F2 ![1, 4])*q2 - (F2 ![2, 5])*q2) := by
    rw [b2 2 3 4 (by decide), dext_two na]; simp only [sum_add_distrib, nfs]
    simp only [u00, u01, u02, u10, u11, u12, u20, u21, u22, u30, u31, u32, u33, u34, u35, u40, u41, u42, u43, u44, u45, u50, u51, u52, u53, u54, u55]; ring
  have h235 : H ![2, 3, 5] = y * ((F2 ![1, 5])*q2 + (F2 ![2, 4])*q1) := by
    rw [b2 2 3 5 (by decide), dext_two na]; simp only [sum_add_distrib, nfs]
    simp only [u00, u01, u02, u10, u11, u12, u20, u21, u22, u30, u31, u32, u33, u34, u35, u40, u41, u42, u43, u44, u45, u50, u51, u52, u53, u54, u55]; ring
  have h245 : H ![2, 4, 5] = y * (-(F2 ![0, 5])*q2 - (F2 ![2, 3])*q0) := by
    rw [b2 2 4 5 (by decide), dext_two na]; simp only [sum_add_distrib, nfs]
    simp only [u00, u01, u02, u10, u11, u12, u20, u21, u22, u30, u31, u32, u33, u34, u35, u40, u41, u42, u43, u44, u45, u50, u51, u52, u53, u54, u55]; ring
  have h345 : H ![3, 4, 5] = 0 := p3 ![3, 4, 5] (by decide)
  have g5345 : F4 ![5, 3, 4, 5] = 0 := a4.eq_zero (v := ![5, 3, 4, 5]) (i := 0) (j := 3) (by decide) rfl
  have g2135 : F4 ![2, 1, 3, 5] = -F4 ![1, 2, 3, 5] := by linear_combination a4.s4a 2 1 3 5
  have g1134 : F4 ![1, 1, 3, 4] = 0 := a4.eq_zero (v := ![1, 1, 3, 4]) (i := 0) (j := 1) (by decide) rfl
  have g2045 : F4 ![2, 0, 4, 5] = -F4 ![0, 2, 4, 5] := by linear_combination a4.s4a 2 0 4 5
  have g0034 : F4 ![0, 0, 3, 4] = 0 := a4.eq_zero (v := ![0, 0, 3, 4]) (i := 0) (j := 1) (by decide) rfl
  have g5015 : F4 ![5, 0, 1, 5] = 0 := a4.eq_zero (v := ![5, 0, 1, 5]) (i := 0) (j := 3) (by decide) rfl
  have g4014 : F4 ![4, 0, 1, 4] = 0 := a4.eq_zero (v := ![4, 0, 1, 4]) (i := 0) (j := 3) (by decide) rfl
  have g3013 : F4 ![3, 0, 1, 3] = 0 := a4.eq_zero (v := ![3, 0, 1, 3]) (i := 0) (j := 3) (by decide) rfl
  have g4345 : F4 ![4, 3, 4, 5] = 0 := a4.eq_zero (v := ![4, 3, 4, 5]) (i := 0) (j := 2) (by decide) rfl
  have g2235 : F4 ![2, 2, 3, 5] = 0 := a4.eq_zero (v := ![2, 2, 3, 5]) (i := 0) (j := 1) (by decide) rfl
  have g1045 : F4 ![1, 0, 4, 5] = -F4 ![0, 1, 4, 5] := by linear_combination a4.s4a 1 0 4 5
  have g0035 : F4 ![0, 0, 3, 5] = 0 := a4.eq_zero (v := ![0, 0, 3, 5]) (i := 0) (j := 1) (by decide) rfl
  have g5025 : F4 ![5, 0, 2, 5] = 0 := a4.eq_zero (v := ![5, 0, 2, 5]) (i := 0) (j := 3) (by decide) rfl
  have g4024 : F4 ![4, 0, 2, 4] = 0 := a4.eq_zero (v := ![4, 0, 2, 4]) (i := 0) (j := 3) (by decide) rfl
  have g3023 : F4 ![3, 0, 2, 3] = 0 := a4.eq_zero (v := ![3, 0, 2, 3]) (i := 0) (j := 3) (by decide) rfl
  have g3345 : F4 ![3, 3, 4, 5] = 0 := a4.eq_zero (v := ![3, 3, 4, 5]) (i := 0) (j := 1) (by decide) rfl
  have g2245 : F4 ![2, 2, 4, 5] = 0 := a4.eq_zero (v := ![2, 2, 4, 5]) (i := 0) (j := 1) (by decide) rfl
  have g1145 : F4 ![1, 1, 4, 5] = 0 := a4.eq_zero (v := ![1, 1, 4, 5]) (i := 0) (j := 1) (by decide) rfl
  have g5125 : F4 ![5, 1, 2, 5] = 0 := a4.eq_zero (v := ![5, 1, 2, 5]) (i := 0) (j := 3) (by decide) rfl
  have g4124 : F4 ![4, 1, 2, 4] = 0 := a4.eq_zero (v := ![4, 1, 2, 4]) (i := 0) (j := 3) (by decide) rfl
  have g3123 : F4 ![3, 1, 2, 3] = 0 := a4.eq_zero (v := ![3, 1, 2, 3]) (i := 0) (j := 3) (by decide) rfl
  have E01345 : (F4 ![0, 2, 4, 5])*q1 - (F4 ![1, 2, 3, 5])*q0 = (H ![0, 3, 4])*(F2 ![1, 5]) - (H ![0, 3, 5])*(F2 ![1, 4]) + (H ![0, 4, 5])*(F2 ![1, 3]) - (H ![1, 3, 4])*(F2 ![0, 5]) + (H ![1, 3, 5])*(F2 ![0, 4]) - (H ![1, 4, 5])*(F2 ![0, 3]) := by
    have := b4 0 1 3 4 5
    rw [dext_four na a4, wedge_three_two aH a2] at this
    simp only [sum_add_distrib, sum_sub_distrib, nfs] at this
    simp only [g5345, g2135, g1134, g2045, g0034, g5015, g4014, g3013, g4345, g2235, g1045, g0035, g5025, g4024, g3023, g3345, g2245, g1145,
      g5125, g4124, g3123, h013, h014, h015, h023, h024, h025, h123, h124, h125, h345, u00, u01, u02, u10, u11, u12, u20,
      u21, u22, u30, u31, u32, u33, u34, u35, u40, u41, u42, u43, u44, u45, u50, u51, u52, u53, u54, u55] at this
    linear_combination this
  have E02345 : -(F4 ![0, 1, 4, 5])*q2 + (F4 ![1, 2, 3, 4])*q0 = (H ![0, 3, 4])*(F2 ![2, 5]) - (H ![0, 3, 5])*(F2 ![2, 4]) + (H ![0, 4, 5])*(F2 ![2, 3]) - (H ![2, 3, 4])*(F2 ![0, 5]) + (H ![2, 3, 5])*(F2 ![0, 4]) - (H ![2, 4, 5])*(F2 ![0, 3]) := by
    have := b4 0 2 3 4 5
    rw [dext_four na a4, wedge_three_two aH a2] at this
    simp only [sum_add_distrib, sum_sub_distrib, nfs] at this
    simp only [g5345, g2135, g1134, g2045, g0034, g5015, g4014, g3013, g4345, g2235, g1045, g0035, g5025, g4024, g3023, g3345, g2245, g1145,
      g5125, g4124, g3123, h013, h014, h015, h023, h024, h025, h123, h124, h125, h345, u00, u01, u02, u10, u11, u12, u20,
      u21, u22, u30, u31, u32, u33, u34, u35, u40, u41, u42, u43, u44, u45, u50, u51, u52, u53, u54, u55] at this
    linear_combination this
  have E12345 : (F4 ![0, 1, 3, 5])*q2 - (F4 ![0, 2, 3, 4])*q1 = (H ![1, 3, 4])*(F2 ![2, 5]) - (H ![1, 3, 5])*(F2 ![2, 4]) + (H ![1, 4, 5])*(F2 ![2, 3]) - (H ![2, 3, 4])*(F2 ![1, 5]) + (H ![2, 3, 5])*(F2 ![1, 4]) - (H ![2, 4, 5])*(F2 ![1, 3]) := by
    have := b4 1 2 3 4 5
    rw [dext_four na a4, wedge_three_two aH a2] at this
    simp only [sum_add_distrib, sum_sub_distrib, nfs] at this
    simp only [g5345, g2135, g1134, g2045, g0034, g5015, g4014, g3013, g4345, g2235, g1045, g0035, g5025, g4024, g3023, g3345, g2245, g1145,
      g5125, g4124, g3123, h013, h014, h015, h023, h024, h025, h123, h124, h125, h345, u00, u01, u02, u10, u11, u12, u20,
      u21, u22, u30, u31, u32, u33, u34, u35, u40, u41, u42, u43, u44, u45, u50, u51, u52, u53, u54, u55] at this
    linear_combination this
  obtain ⟨s12, s12a, s12b⟩ := pair (a := q1) (b := q2) (x := (F4 ![0, 1, 3, 5]) + (F2 ![0, 3])*(F2 ![1, 5])*y - (F2 ![0, 5])*(F2 ![1, 3])*y) (z := (F4 ![0, 2, 3, 4]) + (F2 ![0, 3])*(F2 ![2, 4])*y - (F2 ![0, 4])*(F2 ![2, 3])*y) (la := l1) (lb := l2)
    (by linear_combination (1)*E12345 + ((F2 ![2, 5]))*h134 + (-(F2 ![2, 4]))*h135 + ((F2 ![2, 3]))*h145 + (-(F2 ![1, 5]))*h234 + ((F2 ![1, 4]))*h235 +
        (-(F2 ![1, 3]))*h245) h1 h2 e12
  obtain ⟨s02, s02a, s02b⟩ := pair (a := q0) (b := q2) (x := (F4 ![0, 1, 4, 5]) + (F2 ![0, 4])*(F2 ![1, 5])*y - (F2 ![0, 5])*(F2 ![1, 4])*y) (z := (F4 ![1, 2, 3, 4]) + (F2 ![1, 3])*(F2 ![2, 4])*y - (F2 ![1, 4])*(F2 ![2, 3])*y) (la := l0) (lb := l2)
    (by linear_combination (-1)*E02345 + (-(F2 ![2, 5]))*h034 + ((F2 ![2, 4]))*h035 + (-(F2 ![2, 3]))*h045 + ((F2 ![0, 5]))*h234 + (-(F2 ![0, 4]))*h235
        + ((F2 ![0, 3]))*h245) h0 h2 e02
  obtain ⟨s01, s01a, s01b⟩ := pair (a := q0) (b := q1) (x := (F4 ![0, 2, 4, 5]) + (F2 ![0, 4])*(F2 ![2, 5])*y - (F2 ![0, 5])*(F2 ![2, 4])*y) (z := (F4 ![1, 2, 3, 5]) + (F2 ![1, 3])*(F2 ![2, 5])*y - (F2 ![1, 5])*(F2 ![2, 3])*y) (la := l0) (lb := l1)
    (by linear_combination (1)*E01345 + ((F2 ![1, 5]))*h034 + (-(F2 ![1, 4]))*h035 + ((F2 ![1, 3]))*h045 + (-(F2 ![0, 5]))*h134 + ((F2 ![0, 4]))*h135 +
        (-(F2 ![0, 3]))*h145) h0 h1 e01
  obtain ⟨C, hC⟩ : ∃ C : Ten 6 3, C = asym (fun w : Fin 3 → Fin 6 => tb s01 (-s02) s12 (w 0) (w 1) (w 2)) := ⟨_, rfl⟩
  have aC : Alt C := hC ▸ alt_asym _
  have cv : ∀ a b c, C ![a, b, c] = tb s01 (-s02) s12 a b c - tb s01 (-s02) s12 a c b - tb s01 (-s02) s12 b a c
      + tb s01 (-s02) s12 b c a - tb s01 (-s02) s12 c b a + tb s01 (-s02) s12 c a b := fun a b c => by
    rw [hC]; exact asym_three (fun w : Fin 3 → Fin 6 => tb s01 (-s02) s12 (w 0) (w 1) (w 2)) ![a, b, c]
  have pC : ∀ v, Odd (legs ({3, 4, 5} : Finset (Fin 6)) v + 0) → C v = 0 := by
    intro v hv; rw [hC]
    refine asym_par (s := 0) (fun w hw => ?_) v hv
    show tb s01 (-s02) s12 (w 0) (w 1) (w 2) = 0
    have lg : legs ({3, 4, 5} : Finset (Fin 6)) w = legs ({3, 4, 5} : Finset (Fin 6)) ![w 0, w 1, w 2] := by
      congr 1; funext i; fin_cases i <;> rfl
    rw [lg] at hw
    unfold tb
    split_ifs with c1 c2 c3
    · rw [c1.1, c1.2.1, c1.2.2] at hw; exact absurd hw (by decide)
    · rw [c2.1, c2.2.1, c2.2.2] at hw; exact absurd hw (by decide)
    · rw [c3.1, c3.2.1, c3.2.2] at hw; exact absurd hw (by decide)
    · rfl
  have c534 : C ![5, 3, 4] = 0 := by rw [cv]; simp [tb]
  have c213 : C ![2, 1, 3] = 0 := by rw [cv]; simp [tb]
  have c204 : C ![2, 0, 4] = 0 := by rw [cv]; simp [tb]
  have c501 : C ![5, 0, 1] = 0 := by rw [cv]; simp [tb]
  have c535 : C ![5, 3, 5] = 0 := aC.eq_zero (v := ![5, 3, 5]) (i := 0) (j := 2) (by decide) rfl
  have c113 : C ![1, 1, 3] = 0 := aC.eq_zero (v := ![1, 1, 3]) (i := 0) (j := 1) (by decide) rfl
  have c205 : C ![2, 0, 5] = s12 := by rw [cv]; simp [tb]
  have c003 : C ![0, 0, 3] = 0 := aC.eq_zero (v := ![0, 0, 3]) (i := 0) (j := 1) (by decide) rfl
  have c401 : C ![4, 0, 1] = 0 := by rw [cv]; simp [tb]
  have c545 : C ![5, 4, 5] = 0 := aC.eq_zero (v := ![5, 4, 5]) (i := 0) (j := 2) (by decide) rfl
  have c215 : C ![2, 1, 5] = s02 := by rw [cv]; simp [tb]
  have c114 : C ![1, 1, 4] = 0 := aC.eq_zero (v := ![1, 1, 4]) (i := 0) (j := 1) (by decide) rfl
  have c004 : C ![0, 0, 4] = 0 := aC.eq_zero (v := ![0, 0, 4]) (i := 0) (j := 1) (by decide) rfl
  have c301 : C ![3, 0, 1] = 0 := by rw [cv]; simp [tb]
  have c434 : C ![4, 3, 4] = 0 := aC.eq_zero (v := ![4, 3, 4]) (i := 0) (j := 2) (by decide) rfl
  have c223 : C ![2, 2, 3] = 0 := aC.eq_zero (v := ![2, 2, 3]) (i := 0) (j := 1) (by decide) rfl
  have c104 : C ![1, 0, 4] = 0 := by rw [cv]; simp [tb]
  have c502 : C ![5, 0, 2] = -s12 := by rw [cv]; simp [tb]
  have c435 : C ![4, 3, 5] = 0 := by rw [cv]; simp [tb]
  have c123 : C ![1, 2, 3] = 0 := by rw [cv]; simp [tb]
  have c105 : C ![1, 0, 5] = 0 := by rw [cv]; simp [tb]
  have c402 : C ![4, 0, 2] = 0 := by rw [cv]; simp [tb]
  have c445 : C ![4, 4, 5] = 0 := aC.eq_zero (v := ![4, 4, 5]) (i := 0) (j := 1) (by decide) rfl
  have c225 : C ![2, 2, 5] = 0 := aC.eq_zero (v := ![2, 2, 5]) (i := 0) (j := 1) (by decide) rfl
  have c124 : C ![1, 2, 4] = s01 := by rw [cv]; simp [tb]
  have c005 : C ![0, 0, 5] = 0 := aC.eq_zero (v := ![0, 0, 5]) (i := 0) (j := 1) (by decide) rfl
  have c302 : C ![3, 0, 2] = 0 := by rw [cv]; simp [tb]
  have c334 : C ![3, 3, 4] = 0 := aC.eq_zero (v := ![3, 3, 4]) (i := 0) (j := 1) (by decide) rfl
  have c224 : C ![2, 2, 4] = 0 := aC.eq_zero (v := ![2, 2, 4]) (i := 0) (j := 1) (by decide) rfl
  have c013 : C ![0, 1, 3] = 0 := by rw [cv]; simp [tb]
  have c512 : C ![5, 1, 2] = -s02 := by rw [cv]; simp [tb]
  have c335 : C ![3, 3, 5] = 0 := aC.eq_zero (v := ![3, 3, 5]) (i := 0) (j := 1) (by decide) rfl
  have c023 : C ![0, 2, 3] = 0 := by rw [cv]; simp [tb]
  have c115 : C ![1, 1, 5] = 0 := aC.eq_zero (v := ![1, 1, 5]) (i := 0) (j := 1) (by decide) rfl
  have c412 : C ![4, 1, 2] = s01 := by rw [cv]; simp [tb]
  have c345 : C ![3, 4, 5] = 0 := by rw [cv]; simp [tb]
  have c024 : C ![0, 2, 4] = 0 := by rw [cv]; simp [tb]
  have c015 : C ![0, 1, 5] = 0 := by rw [cv]; simp [tb]
  have c312 : C ![3, 1, 2] = 0 := by rw [cv]; simp [tb]
  have c012 : C ![0, 1, 2] = 0 := by rw [cv]; simp [tb]
  have c014 : C ![0, 1, 4] = 0 := by rw [cv]; simp [tb]
  have c025 : C ![0, 2, 5] = -s12 := by rw [cv]; simp [tb]
  have c034 : C ![0, 3, 4] = 0 := by rw [cv]; simp [tb]
  have c035 : C ![0, 3, 5] = 0 := by rw [cv]; simp [tb]
  have c045 : C ![0, 4, 5] = 0 := by rw [cv]; simp [tb]
  have c125 : C ![1, 2, 5] = -s02 := by rw [cv]; simp [tb]
  have c134 : C ![1, 3, 4] = 0 := by rw [cv]; simp [tb]
  have c135 : C ![1, 3, 5] = 0 := by rw [cv]; simp [tb]
  have c145 : C ![1, 4, 5] = 0 := by rw [cv]; simp [tb]
  have c234 : C ![2, 3, 4] = 0 := by rw [cv]; simp [tb]
  have c235 : C ![2, 3, 5] = 0 := by rw [cv]; simp [tb]
  have c245 : C ![2, 4, 5] = 0 := by rw [cv]; simp [tb]
  have hB' : ∀ a b, B ![a, b] = y * ((wt l0 l1 l2 a + wt l0 l1 l2 b - 1) * F2 ![a, b]) := by
    intro a b; rw [hB, Fin.sum_univ_two]; rfl
  have key : (wedge B F2 ![0, 1, 3, 4] + dext (nf q0 q1 q2) C ![0, 1, 3, 4] = (0) * F4 ![0, 1, 3, 4]) ∧
      (wedge B F2 ![0, 1, 3, 5] + dext (nf q0 q1 q2) C ![0, 1, 3, 5] = (l1 - l2) * F4 ![0, 1, 3, 5]) ∧
      (wedge B F2 ![0, 1, 4, 5] + dext (nf q0 q1 q2) C ![0, 1, 4, 5] = (l0 - l2) * F4 ![0, 1, 4, 5]) ∧
      (wedge B F2 ![0, 2, 3, 4] + dext (nf q0 q1 q2) C ![0, 2, 3, 4] = (-l1 + l2) * F4 ![0, 2, 3, 4]) ∧
      (wedge B F2 ![0, 2, 3, 5] + dext (nf q0 q1 q2) C ![0, 2, 3, 5] = (0) * F4 ![0, 2, 3, 5]) ∧
      (wedge B F2 ![0, 2, 4, 5] + dext (nf q0 q1 q2) C ![0, 2, 4, 5] = (l0 - l1) * F4 ![0, 2, 4, 5]) ∧
      (wedge B F2 ![1, 2, 3, 4] + dext (nf q0 q1 q2) C ![1, 2, 3, 4] = (-l0 + l2) * F4 ![1, 2, 3, 4]) ∧
      (wedge B F2 ![1, 2, 3, 5] + dext (nf q0 q1 q2) C ![1, 2, 3, 5] = (-l0 + l1) * F4 ![1, 2, 3, 5]) ∧
      (wedge B F2 ![1, 2, 4, 5] + dext (nf q0 q1 q2) C ![1, 2, 4, 5] = (0) * F4 ![1, 2, 4, 5]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [wedge_two_two aB a2, dext_three na aC] <;>
      simp only [sum_add_distrib, sum_sub_distrib, nfs, hB', wts] <;>
      simp only [c534, c213, c204, c501, c535, c113, c205, c003, c401, c545, c215, c114, c004, c301, c434, c223, c104, c502, c435, c123, c105,
      c402, c445, c225, c124, c005, c302, c334, c224, c013, c512, c335, c023, c115, c412, c345, c024, c015, c312, c012, c014,
      c025, c034, c035, c045, c125, c134, c135, c145, c234, c235, c245, u00, u01, u02, u10, u11, u12, u20, u21, u22, u30,
      u31, u32, u33, u34, u35, u40, u41, u42, u43, u44, u45, u50, u51, u52, u53, u54, u55]
    · ring
    · linear_combination (-1)*s12a
    · linear_combination (-1)*s02a
    · linear_combination (-1)*s12b
    · ring
    · linear_combination (-1)*s01a
    · linear_combination (-1)*s02b
    · linear_combination (-1)*s01b
    · ring
  refine ⟨C, aC, fun v => ?_, ?_⟩
  · refine Alt.sorted (A := fun v => wedge B F2 v + dext (nf q0 q1 q2) C v)
      (B := fun v => ((∑ i, wt l0 l1 l2 (v i)) - 2) * (F4 : Ten 6 (2 + 2)) v) (fun v σ => ?_) (fun v σ => ?_) (fun v hv => ?_) v
    · show wedge B F2 (v ∘ σ) + dext (nf q0 q1 q2) C (v ∘ σ) = _
      rw [Alt.wedge B F2, Alt.dext (nf q0 q1 q2) C]; ring
    · show ((∑ i, wt l0 l1 l2 (v (σ i))) - 2) * (F4 : Ten 6 (2 + 2)) (v ∘ σ) = _
      rw [Equiv.sum_comp σ (fun i => wt l0 l1 l2 (v i)), a4]; ring
    · show wedge B F2 v + dext (nf q0 q1 q2) C v = ((∑ i, wt l0 l1 l2 (v i)) - 2) * (F4 : Ten 6 (2 + 2)) v
      by_cases ho : Odd (legs ({3, 4, 5} : Finset (Fin 6)) v + 0)
      · have pB : ∀ v, Odd (legs ({3, 4, 5} : Finset (Fin 6)) v + 1) → B v = 0 := fun v hv => by rw [hB, p2 v hv]; ring
        have z1 := wedge_par (s := 1) (s' := 1) pB p2 v (by rw [Nat.odd_iff] at *; omega)
        have z2 := dext_par (s := 0) (nf_par q0 q1 q2) pC v ho
        have z3 : (F4 : Ten 6 (2 + 2)) v = 0 := p4 v ho
        rw [z1, z2, z3]; ring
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
        have sw : ∑ i, wt l0 l1 l2 ((![a, b, c, d] : Fin 4 → Fin 6) i) = wt l0 l1 l2 a + wt l0 l1 l2 b + wt l0 l1 l2 c + wt l0 l1 l2 d := by
          rw [Fin.sum_univ_four]; rfl
        obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := key
        refine Eq.trans ?_ (congrArg (fun z => (z - 2) * F4 ![a, b, c, d]) sw.symm)
        obtain ⟨n1, n2⟩ := en1 a b c d o1 o2 o3 ho
        rcases en2 a b o1 n1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases en3 c d o3 n2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine k1.trans ?_; simp only [wts]; ring
        · refine k2.trans ?_; simp only [wts]; ring
        · refine k3.trans ?_; simp only [wts]; ring
        · refine k4.trans ?_; simp only [wts]; ring
        · refine k5.trans ?_; simp only [wts]; ring
        · refine k6.trans ?_; simp only [wts]; ring
        · refine k7.trans ?_; simp only [wts]; ring
        · refine k8.trans ?_; simp only [wts]; ring
        · refine k9.trans ?_; simp only [wts]; ring
  · have z0123 : F4 ![0, 1, 2, 3] = 0 := p4 ![0, 1, 2, 3] (by decide)
    have z0124 : F4 ![0, 1, 2, 4] = 0 := p4 ![0, 1, 2, 4] (by decide)
    have z0125 : F4 ![0, 1, 2, 5] = 0 := p4 ![0, 1, 2, 5] (by decide)
    have z0345 : F4 ![0, 3, 4, 5] = 0 := p4 ![0, 3, 4, 5] (by decide)
    have z1345 : F4 ![1, 3, 4, 5] = 0 := p4 ![1, 3, 4, 5] (by decide)
    have z2345 : F4 ![2, 3, 4, 5] = 0 := p4 ![2, 3, 4, 5] (by decide)
    rw [wedge_two_four aB a4, wedge_three_three aH aC]
    simp only [hB', wts]
    simp only [z0123, z0124, z0125, z0345, z1345, z2345, h013, h014, h015, h023, h024, h025, h123, h124, h125, h345, c012, c013, c014, c015,
      c023, c024, c025, c034, c035, c045, c123, c124, c125, c134, c135, c145, c234, c235, c245, c345, u00, u01, u02, u10,
      u11, u12, u20, u21, u22, u30, u31, u32, u33, u34, u35, u40, u41, u42, u43, u44, u45, u50, u51, u52, u53, u54, u55]
    linear_combination (s02)*h034 + (s01)*h035 + (-s12)*h134 + (-1)*y*(F2 ![0, 5])*s02b + (-1)*y*(F2 ![2, 3])*s02a + (1)*y*(F2 ![0, 4])*s01b +
      (1)*y*(F2 ![1, 3])*s01a + (1)*y*(F2 ![1, 5])*s12b + (1)*y*(F2 ![2, 4])*s12a

end QGdS
#print axioms QGdS.nf_wt
#print axioms QGdS.normal_var