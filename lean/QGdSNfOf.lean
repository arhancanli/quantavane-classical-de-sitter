import QGdSNormal

/-! # An algebra with `[g₁, g₁] = g₀` in the basis `E^k = ½ ε^{kij} [e_i, e_j]` (Lemma of Section 6)

If the Killing form is diagonal on `g₁` in the basis `e_0, e_1, e_2`, the structure constants are `nf q0 q1 q2`. The linear
combinations of Jacobi identities were found by a script; Lean checks them. -/

namespace QGdS
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

theorem kill_nf (q0 q1 q2 : ℝ) (a b : Fin 6) : kill (nf q0 q1 q2) a b = if a = b then
    (![4 * q0, 4 * q1, 4 * q2, -4 * (q1 * q2), -4 * (q0 * q2), -4 * (q0 * q1)] : Fin 6 → ℝ) a else 0 := by
  unfold kill
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_six, nf] <;> ring

theorem nf_of {g : Fin 6 → Fin 6 → Fin 6 → ℝ} (an : ∀ a b c, g a b c = -g a c b)
    (jac : ∀ e a b c, ∑ u, (g u a b * g e u c + g u b c * g e u a + g u c a * g e u b) = 0) (un : ∀ b, ∑ a, g a a b = 0)
    (pz : ∀ a b c, Odd (legs ({3, 4, 5} : Finset (Fin 6)) ![a, b, c]) → g a b c = 0)
    (b01 : ∀ a, g a 0 1 = if a = 5 then 1 else 0) (b12 : ∀ a, g a 1 2 = if a = 3 then 1 else 0)
    (b20 : ∀ a, g a 2 0 = if a = 4 then 1 else 0)
    (k01 : kill g 0 1 = 0) (k02 : kill g 0 2 = 0) (k12 : kill g 1 2 = 0) : ∃ q0 q1 q2, g = nf q0 q1 q2 := by
  have gd : ∀ a b, g a b b = 0 := fun a b => by linarith [an a b b]
  have q000 : g 0 0 0 = 0 := pz 0 0 0 (by decide)
  have q001 : g 0 0 1 = 0 := pz 0 0 1 (by decide)
  have q002 : g 0 0 2 = 0 := pz 0 0 2 (by decide)
  have q003 : g 0 0 3 = -g 0 3 0 := an 0 0 3
  have q004 : g 0 0 4 = -g 0 4 0 := an 0 0 4
  have q005 : g 0 0 5 = -g 0 5 0 := an 0 0 5
  have q010 : g 0 1 0 = 0 := pz 0 1 0 (by decide)
  have q011 : g 0 1 1 = 0 := pz 0 1 1 (by decide)
  have q012 : g 0 1 2 = 0 := pz 0 1 2 (by decide)
  have q013 : g 0 1 3 = -g 0 3 1 := an 0 1 3
  have q014 : g 0 1 4 = -g 0 4 1 := an 0 1 4
  have q015 : g 0 1 5 = -g 0 5 1 := an 0 1 5
  have q020 : g 0 2 0 = 0 := pz 0 2 0 (by decide)
  have q021 : g 0 2 1 = 0 := pz 0 2 1 (by decide)
  have q022 : g 0 2 2 = 0 := pz 0 2 2 (by decide)
  have q023 : g 0 2 3 = -g 0 3 2 := an 0 2 3
  have q024 : g 0 2 4 = -g 0 4 2 := an 0 2 4
  have q025 : g 0 2 5 = -g 0 5 2 := an 0 2 5
  have q033 : g 0 3 3 = 0 := pz 0 3 3 (by decide)
  have q034 : g 0 3 4 = 0 := pz 0 3 4 (by decide)
  have q035 : g 0 3 5 = 0 := pz 0 3 5 (by decide)
  have q043 : g 0 4 3 = 0 := pz 0 4 3 (by decide)
  have q044 : g 0 4 4 = 0 := pz 0 4 4 (by decide)
  have q045 : g 0 4 5 = 0 := pz 0 4 5 (by decide)
  have q053 : g 0 5 3 = 0 := pz 0 5 3 (by decide)
  have q054 : g 0 5 4 = 0 := pz 0 5 4 (by decide)
  have q055 : g 0 5 5 = 0 := pz 0 5 5 (by decide)
  have q100 : g 1 0 0 = 0 := pz 1 0 0 (by decide)
  have q101 : g 1 0 1 = 0 := pz 1 0 1 (by decide)
  have q102 : g 1 0 2 = 0 := pz 1 0 2 (by decide)
  have q103 : g 1 0 3 = -g 1 3 0 := an 1 0 3
  have q104 : g 1 0 4 = -g 1 4 0 := an 1 0 4
  have q105 : g 1 0 5 = -g 1 5 0 := an 1 0 5
  have q110 : g 1 1 0 = 0 := pz 1 1 0 (by decide)
  have q111 : g 1 1 1 = 0 := pz 1 1 1 (by decide)
  have q112 : g 1 1 2 = 0 := pz 1 1 2 (by decide)
  have q113 : g 1 1 3 = -g 1 3 1 := an 1 1 3
  have q114 : g 1 1 4 = -g 1 4 1 := an 1 1 4
  have q115 : g 1 1 5 = -g 1 5 1 := an 1 1 5
  have q120 : g 1 2 0 = 0 := pz 1 2 0 (by decide)
  have q121 : g 1 2 1 = 0 := pz 1 2 1 (by decide)
  have q122 : g 1 2 2 = 0 := pz 1 2 2 (by decide)
  have q123 : g 1 2 3 = -g 1 3 2 := an 1 2 3
  have q124 : g 1 2 4 = -g 1 4 2 := an 1 2 4
  have q125 : g 1 2 5 = -g 1 5 2 := an 1 2 5
  have q133 : g 1 3 3 = 0 := pz 1 3 3 (by decide)
  have q134 : g 1 3 4 = 0 := pz 1 3 4 (by decide)
  have q135 : g 1 3 5 = 0 := pz 1 3 5 (by decide)
  have q143 : g 1 4 3 = 0 := pz 1 4 3 (by decide)
  have q144 : g 1 4 4 = 0 := pz 1 4 4 (by decide)
  have q145 : g 1 4 5 = 0 := pz 1 4 5 (by decide)
  have q153 : g 1 5 3 = 0 := pz 1 5 3 (by decide)
  have q154 : g 1 5 4 = 0 := pz 1 5 4 (by decide)
  have q155 : g 1 5 5 = 0 := pz 1 5 5 (by decide)
  have q200 : g 2 0 0 = 0 := pz 2 0 0 (by decide)
  have q201 : g 2 0 1 = 0 := pz 2 0 1 (by decide)
  have q202 : g 2 0 2 = 0 := pz 2 0 2 (by decide)
  have q203 : g 2 0 3 = -g 2 3 0 := an 2 0 3
  have q204 : g 2 0 4 = -g 2 4 0 := an 2 0 4
  have q205 : g 2 0 5 = -g 2 5 0 := an 2 0 5
  have q210 : g 2 1 0 = 0 := pz 2 1 0 (by decide)
  have q211 : g 2 1 1 = 0 := pz 2 1 1 (by decide)
  have q212 : g 2 1 2 = 0 := pz 2 1 2 (by decide)
  have q213 : g 2 1 3 = -g 2 3 1 := an 2 1 3
  have q214 : g 2 1 4 = -g 2 4 1 := an 2 1 4
  have q215 : g 2 1 5 = -g 2 5 1 := an 2 1 5
  have q220 : g 2 2 0 = 0 := pz 2 2 0 (by decide)
  have q221 : g 2 2 1 = 0 := pz 2 2 1 (by decide)
  have q222 : g 2 2 2 = 0 := pz 2 2 2 (by decide)
  have q223 : g 2 2 3 = -g 2 3 2 := an 2 2 3
  have q224 : g 2 2 4 = -g 2 4 2 := an 2 2 4
  have q225 : g 2 2 5 = -g 2 5 2 := an 2 2 5
  have q233 : g 2 3 3 = 0 := pz 2 3 3 (by decide)
  have q234 : g 2 3 4 = 0 := pz 2 3 4 (by decide)
  have q235 : g 2 3 5 = 0 := pz 2 3 5 (by decide)
  have q243 : g 2 4 3 = 0 := pz 2 4 3 (by decide)
  have q244 : g 2 4 4 = 0 := pz 2 4 4 (by decide)
  have q245 : g 2 4 5 = 0 := pz 2 4 5 (by decide)
  have q253 : g 2 5 3 = 0 := pz 2 5 3 (by decide)
  have q254 : g 2 5 4 = 0 := pz 2 5 4 (by decide)
  have q255 : g 2 5 5 = 0 := pz 2 5 5 (by decide)
  have q300 : g 3 0 0 = 0 := gd 3 0
  have q301 : g 3 0 1 = 0 := by rw [b01]; simp
  have q302 : g 3 0 2 = 0 := by rw [an, b20]; simp
  have q303 : g 3 0 3 = 0 := pz 3 0 3 (by decide)
  have q304 : g 3 0 4 = 0 := pz 3 0 4 (by decide)
  have q305 : g 3 0 5 = 0 := pz 3 0 5 (by decide)
  have q310 : g 3 1 0 = 0 := by rw [an, b01]; simp
  have q311 : g 3 1 1 = 0 := gd 3 1
  have q312 : g 3 1 2 = 1 := by rw [b12]; simp
  have q313 : g 3 1 3 = 0 := pz 3 1 3 (by decide)
  have q314 : g 3 1 4 = 0 := pz 3 1 4 (by decide)
  have q315 : g 3 1 5 = 0 := pz 3 1 5 (by decide)
  have q320 : g 3 2 0 = 0 := by rw [b20]; simp
  have q321 : g 3 2 1 = -1 := by rw [an, b12]; simp
  have q322 : g 3 2 2 = 0 := gd 3 2
  have q323 : g 3 2 3 = 0 := pz 3 2 3 (by decide)
  have q324 : g 3 2 4 = 0 := pz 3 2 4 (by decide)
  have q325 : g 3 2 5 = 0 := pz 3 2 5 (by decide)
  have q330 : g 3 3 0 = 0 := pz 3 3 0 (by decide)
  have q331 : g 3 3 1 = 0 := pz 3 3 1 (by decide)
  have q332 : g 3 3 2 = 0 := pz 3 3 2 (by decide)
  have q333 : g 3 3 3 = 0 := gd 3 3
  have q340 : g 3 4 0 = 0 := pz 3 4 0 (by decide)
  have q341 : g 3 4 1 = 0 := pz 3 4 1 (by decide)
  have q342 : g 3 4 2 = 0 := pz 3 4 2 (by decide)
  have q343 : g 3 4 3 = -g 3 3 4 := an 3 4 3
  have q344 : g 3 4 4 = 0 := gd 3 4
  have q350 : g 3 5 0 = 0 := pz 3 5 0 (by decide)
  have q351 : g 3 5 1 = 0 := pz 3 5 1 (by decide)
  have q352 : g 3 5 2 = 0 := pz 3 5 2 (by decide)
  have q353 : g 3 5 3 = -g 3 3 5 := an 3 5 3
  have q354 : g 3 5 4 = -g 3 4 5 := an 3 5 4
  have q355 : g 3 5 5 = 0 := gd 3 5
  have q400 : g 4 0 0 = 0 := gd 4 0
  have q401 : g 4 0 1 = 0 := by rw [b01]; simp
  have q402 : g 4 0 2 = -1 := by rw [an, b20]; simp
  have q403 : g 4 0 3 = 0 := pz 4 0 3 (by decide)
  have q404 : g 4 0 4 = 0 := pz 4 0 4 (by decide)
  have q405 : g 4 0 5 = 0 := pz 4 0 5 (by decide)
  have q410 : g 4 1 0 = 0 := by rw [an, b01]; simp
  have q411 : g 4 1 1 = 0 := gd 4 1
  have q412 : g 4 1 2 = 0 := by rw [b12]; simp
  have q413 : g 4 1 3 = 0 := pz 4 1 3 (by decide)
  have q414 : g 4 1 4 = 0 := pz 4 1 4 (by decide)
  have q415 : g 4 1 5 = 0 := pz 4 1 5 (by decide)
  have q420 : g 4 2 0 = 1 := by rw [b20]; simp
  have q421 : g 4 2 1 = 0 := by rw [an, b12]; simp
  have q422 : g 4 2 2 = 0 := gd 4 2
  have q423 : g 4 2 3 = 0 := pz 4 2 3 (by decide)
  have q424 : g 4 2 4 = 0 := pz 4 2 4 (by decide)
  have q425 : g 4 2 5 = 0 := pz 4 2 5 (by decide)
  have q430 : g 4 3 0 = 0 := pz 4 3 0 (by decide)
  have q431 : g 4 3 1 = 0 := pz 4 3 1 (by decide)
  have q432 : g 4 3 2 = 0 := pz 4 3 2 (by decide)
  have q433 : g 4 3 3 = 0 := gd 4 3
  have q440 : g 4 4 0 = 0 := pz 4 4 0 (by decide)
  have q441 : g 4 4 1 = 0 := pz 4 4 1 (by decide)
  have q442 : g 4 4 2 = 0 := pz 4 4 2 (by decide)
  have q443 : g 4 4 3 = -g 4 3 4 := an 4 4 3
  have q444 : g 4 4 4 = 0 := gd 4 4
  have q450 : g 4 5 0 = 0 := pz 4 5 0 (by decide)
  have q451 : g 4 5 1 = 0 := pz 4 5 1 (by decide)
  have q452 : g 4 5 2 = 0 := pz 4 5 2 (by decide)
  have q453 : g 4 5 3 = -g 4 3 5 := an 4 5 3
  have q454 : g 4 5 4 = -g 4 4 5 := an 4 5 4
  have q455 : g 4 5 5 = 0 := gd 4 5
  have q500 : g 5 0 0 = 0 := gd 5 0
  have q501 : g 5 0 1 = 1 := by rw [b01]; simp
  have q502 : g 5 0 2 = 0 := by rw [an, b20]; simp
  have q503 : g 5 0 3 = 0 := pz 5 0 3 (by decide)
  have q504 : g 5 0 4 = 0 := pz 5 0 4 (by decide)
  have q505 : g 5 0 5 = 0 := pz 5 0 5 (by decide)
  have q510 : g 5 1 0 = -1 := by rw [an, b01]; simp
  have q511 : g 5 1 1 = 0 := gd 5 1
  have q512 : g 5 1 2 = 0 := by rw [b12]; simp
  have q513 : g 5 1 3 = 0 := pz 5 1 3 (by decide)
  have q514 : g 5 1 4 = 0 := pz 5 1 4 (by decide)
  have q515 : g 5 1 5 = 0 := pz 5 1 5 (by decide)
  have q520 : g 5 2 0 = 0 := by rw [b20]; simp
  have q521 : g 5 2 1 = 0 := by rw [an, b12]; simp
  have q522 : g 5 2 2 = 0 := gd 5 2
  have q523 : g 5 2 3 = 0 := pz 5 2 3 (by decide)
  have q524 : g 5 2 4 = 0 := pz 5 2 4 (by decide)
  have q525 : g 5 2 5 = 0 := pz 5 2 5 (by decide)
  have q530 : g 5 3 0 = 0 := pz 5 3 0 (by decide)
  have q531 : g 5 3 1 = 0 := pz 5 3 1 (by decide)
  have q532 : g 5 3 2 = 0 := pz 5 3 2 (by decide)
  have q533 : g 5 3 3 = 0 := gd 5 3
  have q540 : g 5 4 0 = 0 := pz 5 4 0 (by decide)
  have q541 : g 5 4 1 = 0 := pz 5 4 1 (by decide)
  have q542 : g 5 4 2 = 0 := pz 5 4 2 (by decide)
  have q543 : g 5 4 3 = -g 5 3 4 := an 5 4 3
  have q544 : g 5 4 4 = 0 := gd 5 4
  have q550 : g 5 5 0 = 0 := pz 5 5 0 (by decide)
  have q551 : g 5 5 1 = 0 := pz 5 5 1 (by decide)
  have q552 : g 5 5 2 = 0 := pz 5 5 2 (by decide)
  have q553 : g 5 5 3 = -g 5 3 5 := an 5 5 3
  have q554 : g 5 5 4 = -g 5 4 5 := an 5 5 4
  have q555 : g 5 5 5 = 0 := gd 5 5
  have J3013 := jac 3 0 1 3
  rw [Fin.sum_univ_six] at J3013
  simp only [q001, q013, q101, q113, q201, q213, q300, q301, q303, q310, q311, q313, q320, q321, q323, q330, q331, q333, q340, q341, q343, q350, q351, q353, q401, q413, q430, q501, q513, q530] at J3013
  have J3014 := jac 3 0 1 4
  rw [Fin.sum_univ_six] at J3014
  simp only [q001, q014, q101, q114, q201, q214, q300, q301, q304, q310, q311, q314, q320, q321, q324, q330, q331, q340, q341, q344, q350, q351, q354, q401, q414, q440, q501, q514, q540] at J3014
  have J3015 := jac 3 0 1 5
  rw [Fin.sum_univ_six] at J3015
  simp only [q001, q015, q101, q115, q201, q215, q300, q301, q305, q310, q311, q315, q320, q321, q325, q330, q331, q340, q341, q350, q351, q355, q401, q415, q450, q501, q515, q550] at J3015
  have J3123 := jac 3 1 2 3
  rw [Fin.sum_univ_six] at J3123
  simp only [q012, q023, q112, q123, q212, q223, q301, q302, q303, q311, q312, q313, q321, q322, q323, q331, q332, q333, q341, q342, q343, q351, q352, q353, q412, q423, q431, q512, q523, q531] at J3123
  have J3124 := jac 3 1 2 4
  rw [Fin.sum_univ_six] at J3124
  simp only [q012, q024, q112, q124, q212, q224, q301, q302, q304, q311, q312, q314, q321, q322, q324, q331, q332, q341, q342, q344, q351, q352, q354, q412, q424, q441, q512, q524, q541] at J3124
  have J3125 := jac 3 1 2 5
  rw [Fin.sum_univ_six] at J3125
  simp only [q012, q025, q112, q125, q212, q225, q301, q302, q305, q311, q312, q315, q321, q322, q325, q331, q332, q341, q342, q351, q352, q355, q412, q425, q451, q512, q525, q551] at J3125
  have J3203 := jac 3 2 0 3
  rw [Fin.sum_univ_six] at J3203
  simp only [q003, q020, q103, q120, q203, q220, q300, q302, q303, q310, q312, q313, q320, q322, q323, q330, q332, q333, q340, q342, q343, q350, q352, q353, q403, q420, q432, q503, q520, q532] at J3203
  have J3204 := jac 3 2 0 4
  rw [Fin.sum_univ_six] at J3204
  simp only [q004, q020, q104, q120, q204, q220, q300, q302, q304, q310, q312, q314, q320, q322, q324, q330, q332, q340, q342, q344, q350, q352, q354, q404, q420, q442, q504, q520, q542] at J3204
  have J3205 := jac 3 2 0 5
  rw [Fin.sum_univ_six] at J3205
  simp only [q005, q020, q105, q120, q205, q220, q300, q302, q305, q310, q312, q315, q320, q322, q325, q330, q332, q340, q342, q350, q352, q355, q405, q420, q452, q505, q520, q552] at J3205
  have J4013 := jac 4 0 1 3
  rw [Fin.sum_univ_six] at J4013
  simp only [q001, q013, q101, q113, q201, q213, q301, q313, q330, q400, q401, q403, q410, q411, q413, q420, q421, q423, q430, q431, q433, q440, q441, q443, q450, q451, q453, q501, q513, q530] at J4013
  have J4014 := jac 4 0 1 4
  rw [Fin.sum_univ_six] at J4014
  simp only [q001, q014, q101, q114, q201, q214, q301, q314, q340, q400, q401, q404, q410, q411, q414, q420, q421, q424, q430, q431, q440, q441, q444, q450, q451, q454, q501, q514, q540] at J4014
  have J4015 := jac 4 0 1 5
  rw [Fin.sum_univ_six] at J4015
  simp only [q001, q015, q101, q115, q201, q215, q301, q315, q350, q400, q401, q405, q410, q411, q415, q420, q421, q425, q430, q431, q440, q441, q450, q451, q455, q501, q515, q550] at J4015
  have J4123 := jac 4 1 2 3
  rw [Fin.sum_univ_six] at J4123
  simp only [q012, q023, q112, q123, q212, q223, q312, q323, q331, q401, q402, q403, q411, q412, q413, q421, q422, q423, q431, q432, q433, q441, q442, q443, q451, q452, q453, q512, q523, q531] at J4123
  have J4124 := jac 4 1 2 4
  rw [Fin.sum_univ_six] at J4124
  simp only [q012, q024, q112, q124, q212, q224, q312, q324, q341, q401, q402, q404, q411, q412, q414, q421, q422, q424, q431, q432, q441, q442, q444, q451, q452, q454, q512, q524, q541] at J4124
  have J4125 := jac 4 1 2 5
  rw [Fin.sum_univ_six] at J4125
  simp only [q012, q025, q112, q125, q212, q225, q312, q325, q351, q401, q402, q405, q411, q412, q415, q421, q422, q425, q431, q432, q441, q442, q451, q452, q455, q512, q525, q551] at J4125
  have J4203 := jac 4 2 0 3
  rw [Fin.sum_univ_six] at J4203
  simp only [q003, q020, q103, q120, q203, q220, q303, q320, q332, q400, q402, q403, q410, q412, q413, q420, q422, q423, q430, q432, q433, q440, q442, q443, q450, q452, q453, q503, q520, q532] at J4203
  have J4204 := jac 4 2 0 4
  rw [Fin.sum_univ_six] at J4204
  simp only [q004, q020, q104, q120, q204, q220, q304, q320, q342, q400, q402, q404, q410, q412, q414, q420, q422, q424, q430, q432, q440, q442, q444, q450, q452, q454, q504, q520, q542] at J4204
  have J4205 := jac 4 2 0 5
  rw [Fin.sum_univ_six] at J4205
  simp only [q005, q020, q105, q120, q205, q220, q305, q320, q352, q400, q402, q405, q410, q412, q415, q420, q422, q425, q430, q432, q440, q442, q450, q452, q455, q505, q520, q552] at J4205
  have J5013 := jac 5 0 1 3
  rw [Fin.sum_univ_six] at J5013
  simp only [q001, q013, q101, q113, q201, q213, q301, q313, q330, q401, q413, q430, q500, q501, q503, q510, q511, q513, q520, q521, q523, q530, q531, q533, q540, q541, q543, q550, q551, q553] at J5013
  have J5014 := jac 5 0 1 4
  rw [Fin.sum_univ_six] at J5014
  simp only [q001, q014, q101, q114, q201, q214, q301, q314, q340, q401, q414, q440, q500, q501, q504, q510, q511, q514, q520, q521, q524, q530, q531, q540, q541, q544, q550, q551, q554] at J5014
  have J5015 := jac 5 0 1 5
  rw [Fin.sum_univ_six] at J5015
  simp only [q001, q015, q101, q115, q201, q215, q301, q315, q350, q401, q415, q450, q500, q501, q505, q510, q511, q515, q520, q521, q525, q530, q531, q540, q541, q550, q551, q555] at J5015
  have J5123 := jac 5 1 2 3
  rw [Fin.sum_univ_six] at J5123
  simp only [q012, q023, q112, q123, q212, q223, q312, q323, q331, q412, q423, q431, q501, q502, q503, q511, q512, q513, q521, q522, q523, q531, q532, q533, q541, q542, q543, q551, q552, q553] at J5123
  have J5124 := jac 5 1 2 4
  rw [Fin.sum_univ_six] at J5124
  simp only [q012, q024, q112, q124, q212, q224, q312, q324, q341, q412, q424, q441, q501, q502, q504, q511, q512, q514, q521, q522, q524, q531, q532, q541, q542, q544, q551, q552, q554] at J5124
  have J5125 := jac 5 1 2 5
  rw [Fin.sum_univ_six] at J5125
  simp only [q012, q025, q112, q125, q212, q225, q312, q325, q351, q412, q425, q451, q501, q502, q505, q511, q512, q515, q521, q522, q525, q531, q532, q541, q542, q551, q552, q555] at J5125
  have J5203 := jac 5 2 0 3
  rw [Fin.sum_univ_six] at J5203
  simp only [q003, q020, q103, q120, q203, q220, q303, q320, q332, q403, q420, q432, q500, q502, q503, q510, q512, q513, q520, q522, q523, q530, q532, q533, q540, q542, q543, q550, q552, q553] at J5203
  have J5204 := jac 5 2 0 4
  rw [Fin.sum_univ_six] at J5204
  simp only [q004, q020, q104, q120, q204, q220, q304, q320, q342, q404, q420, q442, q500, q502, q504, q510, q512, q514, q520, q522, q524, q530, q532, q540, q542, q544, q550, q552, q554] at J5204
  have J5205 := jac 5 2 0 5
  rw [Fin.sum_univ_six] at J5205
  simp only [q005, q020, q105, q120, q205, q220, q305, q320, q352, q405, q420, q452, q500, q502, q505, q510, q512, q515, q520, q522, q525, q530, q532, q540, q542, q550, q552, q555] at J5205
  have J0012 := jac 0 0 1 2
  rw [Fin.sum_univ_six] at J0012
  simp only [q000, q001, q002, q010, q011, q012, q020, q021, q022, q101, q112, q120, q201, q212, q220, q301, q312, q320, q401, q412, q420, q501, q512, q520] at J0012
  have J1012 := jac 1 0 1 2
  rw [Fin.sum_univ_six] at J1012
  simp only [q001, q012, q020, q100, q101, q102, q110, q111, q112, q120, q121, q122, q201, q212, q220, q301, q312, q320, q401, q412, q420, q501, q512, q520] at J1012
  have J2012 := jac 2 0 1 2
  rw [Fin.sum_univ_six] at J2012
  simp only [q001, q012, q020, q101, q112, q120, q200, q201, q202, q210, q211, q212, q220, q221, q222, q301, q312, q320, q401, q412, q420, q501, q512, q520] at J2012
  have U3 := un 3
  rw [Fin.sum_univ_six] at U3
  simp only [q003, q113, q223, q333, q443, q553] at U3
  have U4 := un 4
  rw [Fin.sum_univ_six] at U4
  simp only [q004, q114, q224, q444, q554] at U4
  have U5 := un 5
  rw [Fin.sum_univ_six] at U5
  simp only [q005, q115, q225, q555] at U5
  have n030 : g 0 3 0 = 0 := by linear_combination (-1/3)*J3123 + (1/3)*J4124 + (1/3)*J4203 + (1/3)*J5013 + (1/3)*J5125 + (1/3)*J0012
  have n031 : g 0 3 1 = 0 := by linear_combination (-1)*J4123
  have n032 : g 0 3 2 = 0 := by linear_combination (-1)*J5123
  have n040 : g 0 4 0 = -g 2 4 2 := by linear_combination (1)*J4204
  have n041 : g 0 4 1 = -g 0 5 2 := by linear_combination (1/3)*J3123 + (-1/3)*J4124 + (-1/3)*J4203 + (-1/3)*J5013 + (-1/3)*J5125 + (2/3)*J0012
  have n042 : g 0 4 2 = -g 1 3 2 := by linear_combination (-1)*J5124 + (-1)*J5203
  have n050 : g 0 5 0 = g 2 4 1 := by linear_combination (-1/3)*J3013 + (-1/3)*J3125 + (2/3)*J4014 + (2/3)*J4205 + (1/3)*J5015 + (-1/3)*J2012
  have n130 : g 1 3 0 = g 2 4 2 := by linear_combination (-2/3)*J3124 + (-2/3)*J3203 + (-1/3)*J4204 + (1/3)*J5014 + (1/3)*J5205 + (1/3)*J1012
  have n131 : g 1 3 1 = g 0 5 2 := by linear_combination (1/3)*J3123 + (-1/3)*J4124 + (-1/3)*J4203 + (2/3)*J5013 + (2/3)*J5125 + (-1/3)*J0012
  have n140 : g 1 4 0 = 0 := by linear_combination (-1)*J3204
  have n141 : g 1 4 1 = 0 := by linear_combination (1/3)*J3124 + (1/3)*J3203 + (-1/3)*J4204 + (1/3)*J5014 + (1/3)*J5205 + (1/3)*J1012
  have n142 : g 1 4 2 = 0 := by linear_combination (-1)*J5204
  have n150 : g 1 5 0 = -g 2 4 0 := by linear_combination (-1)*J3014 + (-1)*J3205
  have n151 : g 1 5 1 = -g 2 4 1 := by linear_combination (1/3)*J3013 + (1/3)*J3125 + (-2/3)*J4014 + (-2/3)*J4205 + (2/3)*J5015 + (1/3)*J2012
  have n152 : g 1 5 2 = -g 2 4 2 := by linear_combination (1/3)*J3124 + (1/3)*J3203 + (2/3)*J4204 + (-2/3)*J5014 + (-2/3)*J5205 + (1/3)*J1012
  have n230 : g 2 3 0 = -g 2 4 1 := by linear_combination (-1/3)*J3013 + (-1/3)*J3125 + (-1/3)*J4014 + (-1/3)*J4205 + (1/3)*J5015 + (2/3)*J2012
  have n231 : g 2 3 1 = -g 0 5 1 := by linear_combination (-1)*J4013 + (-1)*J4125
  have n232 : g 2 3 2 = -g 0 5 2 := by linear_combination (2/3)*J3123 + (1/3)*J4124 + (1/3)*J4203 + (-2/3)*J5013 + (-2/3)*J5125 + (1/3)*J0012
  have n250 : g 2 5 0 = 0 := by linear_combination (-1)*J3015
  have n251 : g 2 5 1 = 0 := by linear_combination (-1)*J4015
  have n252 : g 2 5 2 = 0 := by linear_combination (1/3)*J3013 + (1/3)*J3125 + (1/3)*J4014 + (1/3)*J4205 + (-1/3)*J5015 + (1/3)*J2012
  have n334 : g 3 3 4 = -g 2 4 2 := by linear_combination (2/3)*J3124 + (-1/3)*J3203 + (1/3)*J4204 + (-1/3)*J5014 + (-1/3)*J5205 + (-1/3)*J1012
  have n335 : g 3 3 5 = g 2 4 1 := by linear_combination (-2/3)*J3013 + (1/3)*J3125 + (1/3)*J4014 + (1/3)*J4205 + (-1/3)*J5015 + (-2/3)*J2012
  have n345 : g 3 4 5 = -g 2 4 0 := by linear_combination (-1)*J3014
  have n434 : g 4 3 4 = -g 0 5 2 := by linear_combination (1/3)*J3123 + (2/3)*J4124 + (-1/3)*J4203 + (-1/3)*J5013 + (-1/3)*J5125 + (2/3)*J0012
  have n435 : g 4 3 5 = g 0 5 1 := by linear_combination (1)*J4125
  have n445 : g 4 4 5 = -g 2 4 1 := by linear_combination (-1)*J4014
  have n534 : g 5 3 4 = -g 1 3 2 := by linear_combination (-1)*J5203
  have n535 : g 5 3 5 = g 0 5 2 := by linear_combination (1)*J5125
  have n545 : g 5 4 5 = -g 2 4 2 := by linear_combination (1/3)*J3124 + (1/3)*J3203 + (2/3)*J4204 + (-2/3)*J5014 + (1/3)*J5205 + (1/3)*J1012
  have r000 := q000
  have r001 := q001
  have r002 := q002
  have r003 : g 0 0 3 = 0 := by linear_combination q003 - n030
  have r004 : g 0 0 4 = g 2 4 2 := by linear_combination q004 - n040
  have r005 : g 0 0 5 = -g 2 4 1 := by linear_combination q005 - n050
  have r010 := q010
  have r011 := q011
  have r012 := q012
  have r013 : g 0 1 3 = 0 := by linear_combination q013 - n031
  have r014 : g 0 1 4 = g 0 5 2 := by linear_combination q014 - n041
  have r015 := q015
  have r020 := q020
  have r021 := q021
  have r022 := q022
  have r023 : g 0 2 3 = 0 := by linear_combination q023 - n032
  have r024 : g 0 2 4 = g 1 3 2 := by linear_combination q024 - n042
  have r025 := q025
  have r030 := n030
  have r031 := n031
  have r032 := n032
  have r033 := q033
  have r034 := q034
  have r035 := q035
  have r040 := n040
  have r041 := n041
  have r042 := n042
  have r043 := q043
  have r044 := q044
  have r045 := q045
  have r050 := n050
  have r053 := q053
  have r054 := q054
  have r055 := q055
  have r100 := q100
  have r101 := q101
  have r102 := q102
  have r103 : g 1 0 3 = -g 2 4 2 := by linear_combination q103 - n130
  have r104 : g 1 0 4 = 0 := by linear_combination q104 - n140
  have r105 : g 1 0 5 = g 2 4 0 := by linear_combination q105 - n150
  have r110 := q110
  have r111 := q111
  have r112 := q112
  have r113 : g 1 1 3 = -g 0 5 2 := by linear_combination q113 - n131
  have r114 : g 1 1 4 = 0 := by linear_combination q114 - n141
  have r115 : g 1 1 5 = g 2 4 1 := by linear_combination q115 - n151
  have r120 := q120
  have r121 := q121
  have r122 := q122
  have r123 := q123
  have r124 : g 1 2 4 = 0 := by linear_combination q124 - n142
  have r125 : g 1 2 5 = g 2 4 2 := by linear_combination q125 - n152
  have r130 := n130
  have r131 := n131
  have r133 := q133
  have r134 := q134
  have r135 := q135
  have r140 := n140
  have r141 := n141
  have r142 := n142
  have r143 := q143
  have r144 := q144
  have r145 := q145
  have r150 := n150
  have r151 := n151
  have r152 := n152
  have r153 := q153
  have r154 := q154
  have r155 := q155
  have r200 := q200
  have r201 := q201
  have r202 := q202
  have r203 : g 2 0 3 = g 2 4 1 := by linear_combination q203 - n230
  have r204 := q204
  have r205 : g 2 0 5 = 0 := by linear_combination q205 - n250
  have r210 := q210
  have r211 := q211
  have r212 := q212
  have r213 : g 2 1 3 = g 0 5 1 := by linear_combination q213 - n231
  have r214 := q214
  have r215 : g 2 1 5 = 0 := by linear_combination q215 - n251
  have r220 := q220
  have r221 := q221
  have r222 := q222
  have r223 : g 2 2 3 = g 0 5 2 := by linear_combination q223 - n232
  have r224 := q224
  have r225 : g 2 2 5 = 0 := by linear_combination q225 - n252
  have r230 := n230
  have r231 := n231
  have r232 := n232
  have r233 := q233
  have r234 := q234
  have r235 := q235
  have r243 := q243
  have r244 := q244
  have r245 := q245
  have r250 := n250
  have r251 := n251
  have r252 := n252
  have r253 := q253
  have r254 := q254
  have r255 := q255
  have r300 := q300
  have r301 := q301
  have r302 := q302
  have r303 := q303
  have r304 := q304
  have r305 := q305
  have r310 := q310
  have r311 := q311
  have r312 := q312
  have r313 := q313
  have r314 := q314
  have r315 := q315
  have r320 := q320
  have r321 := q321
  have r322 := q322
  have r323 := q323
  have r324 := q324
  have r325 := q325
  have r330 := q330
  have r331 := q331
  have r332 := q332
  have r333 := q333
  have r334 := n334
  have r335 := n335
  have r340 := q340
  have r341 := q341
  have r342 := q342
  have r343 : g 3 4 3 = g 2 4 2 := by linear_combination q343 - n334
  have r344 := q344
  have r345 := n345
  have r350 := q350
  have r351 := q351
  have r352 := q352
  have r353 : g 3 5 3 = -g 2 4 1 := by linear_combination q353 - n335
  have r354 : g 3 5 4 = g 2 4 0 := by linear_combination q354 - n345
  have r355 := q355
  have r400 := q400
  have r401 := q401
  have r402 := q402
  have r403 := q403
  have r404 := q404
  have r405 := q405
  have r410 := q410
  have r411 := q411
  have r412 := q412
  have r413 := q413
  have r414 := q414
  have r415 := q415
  have r420 := q420
  have r421 := q421
  have r422 := q422
  have r423 := q423
  have r424 := q424
  have r425 := q425
  have r430 := q430
  have r431 := q431
  have r432 := q432
  have r433 := q433
  have r434 := n434
  have r435 := n435
  have r440 := q440
  have r441 := q441
  have r442 := q442
  have r443 : g 4 4 3 = g 0 5 2 := by linear_combination q443 - n434
  have r444 := q444
  have r445 := n445
  have r450 := q450
  have r451 := q451
  have r452 := q452
  have r453 : g 4 5 3 = -g 0 5 1 := by linear_combination q453 - n435
  have r454 : g 4 5 4 = g 2 4 1 := by linear_combination q454 - n445
  have r455 := q455
  have r500 := q500
  have r501 := q501
  have r502 := q502
  have r503 := q503
  have r504 := q504
  have r505 := q505
  have r510 := q510
  have r511 := q511
  have r512 := q512
  have r513 := q513
  have r514 := q514
  have r515 := q515
  have r520 := q520
  have r521 := q521
  have r522 := q522
  have r523 := q523
  have r524 := q524
  have r525 := q525
  have r530 := q530
  have r531 := q531
  have r532 := q532
  have r533 := q533
  have r534 := n534
  have r535 := n535
  have r540 := q540
  have r541 := q541
  have r542 := q542
  have r543 : g 5 4 3 = g 1 3 2 := by linear_combination q543 - n534
  have r544 := q544
  have r545 := n545
  have r550 := q550
  have r551 := q551
  have r552 := q552
  have r553 : g 5 5 3 = -g 0 5 2 := by linear_combination q553 - n535
  have r554 : g 5 5 4 = g 2 4 2 := by linear_combination q554 - n545
  have r555 := q555
  have Z01 : g 2 4 1 = 0 := by
    have h := k01
    simp only [kill, Fin.sum_univ_six] at h
    simp only [r000, r001, r002, r003, r004, r005, r010, r011, r012, r013, r014, r015, r100, r101, r102, r103, r104, r105, r110, r111, r112, r113, r114, r115, r200, r201, r202, r203, r204, r205, r210, r211, r212, r213, r214, r215, r300, r301, r302, r303, r304, r305, r310, r311, r312, r313, r314, r315, r400, r401, r402, r403, r404, r405, r410, r411, r412, r413, r414, r415, r500, r501, r502, r503, r504, r505, r510, r511, r512, r513, r514, r515] at h
    linear_combination (1 / 4) * h
  have Z02 : g 2 4 2 = 0 := by
    have h := k02
    simp only [kill, Fin.sum_univ_six] at h
    simp only [r000, r001, r002, r003, r004, r005, r020, r021, r022, r023, r024, r025, r100, r101, r102, r103, r104, r105, r120, r121, r122, r123, r124, r125, r200, r201, r202, r203, r204, r205, r220, r221, r222, r223, r224, r225, r300, r301, r302, r303, r304, r305, r320, r321, r322, r323, r324, r325, r400, r401, r402, r403, r404, r405, r420, r421, r422, r423, r424, r425, r500, r501, r502, r503, r504, r505, r520, r521, r522, r523, r524, r525] at h
    linear_combination (1 / 4) * h
  have Z12 : g 0 5 2 = 0 := by
    have h := k12
    simp only [kill, Fin.sum_univ_six] at h
    simp only [r010, r011, r012, r013, r014, r015, r020, r021, r022, r023, r024, r025, r110, r111, r112, r113, r114, r115, r120, r121, r122, r123, r124, r125, r210, r211, r212, r213, r214, r215, r220, r221, r222, r223, r224, r225, r310, r311, r312, r313, r314, r315, r320, r321, r322, r323, r324, r325, r410, r411, r412, r413, r414, r415, r420, r421, r422, r423, r424, r425, r510, r511, r512, r513, r514, r515, r520, r521, r522, r523, r524, r525] at h
    linear_combination (1 / 4) * h
  refine ⟨g 2 4 0, g 0 5 1, g 1 3 2, ?_⟩
  funext a b c
  fin_cases a <;> fin_cases b <;> fin_cases c
  exacts [r000, r001, r002, r003, r004.trans (by rw [Z02]; simp [nf]), r005.trans (by rw [Z01]; simp [nf]), r010, r011, r012, r013, r014.trans (by rw [Z12]; simp [nf]), r015,
    r020, r021, r022, r023, r024, r025.trans (by rw [Z12]; simp [nf]), r030, r031, r032, r033, r034, r035,
    r040.trans (by rw [Z02]; simp [nf]), r041.trans (by rw [Z12]; simp [nf]), r042, r043, r044, r045, r050.trans (by rw [Z01]; simp [nf]), rfl, Z12, r053, r054, r055,
    r100, r101, r102, r103.trans (by rw [Z02]; simp [nf]), r104, r105, r110, r111, r112, r113.trans (by rw [Z12]; simp [nf]), r114, r115.trans (by rw [Z01]; simp [nf]),
    r120, r121, r122, r123, r124, r125.trans (by rw [Z02]; simp [nf]), r130.trans (by rw [Z02]; simp [nf]), r131.trans (by rw [Z12]; simp [nf]), rfl, r133, r134, r135,
    r140, r141, r142, r143, r144, r145, r150, r151.trans (by rw [Z01]; simp [nf]), r152.trans (by rw [Z02]; simp [nf]), r153, r154, r155,
    r200, r201, r202, r203.trans (by rw [Z01]; simp [nf]), r204, r205, r210, r211, r212, r213, r214.trans (by rw [Z01]; simp [nf]), r215,
    r220, r221, r222, r223.trans (by rw [Z12]; simp [nf]), r224.trans (by rw [Z02]; simp [nf]), r225, r230.trans (by rw [Z01]; simp [nf]), r231, r232.trans (by rw [Z12]; simp [nf]), r233, r234, r235,
    rfl, Z01, Z02, r243, r244, r245, r250, r251, r252, r253, r254, r255,
    r300, r301, r302, r303, r304, r305, r310, r311, r312, r313, r314, r315,
    r320, r321, r322, r323, r324, r325, r330, r331, r332, r333, r334.trans (by rw [Z02]; simp [nf]), r335.trans (by rw [Z01]; simp [nf]),
    r340, r341, r342, r343.trans (by rw [Z02]; simp [nf]), r344, r345, r350, r351, r352, r353.trans (by rw [Z01]; simp [nf]), r354, r355,
    r400, r401, r402, r403, r404, r405, r410, r411, r412, r413, r414, r415,
    r420, r421, r422, r423, r424, r425, r430, r431, r432, r433, r434.trans (by rw [Z12]; simp [nf]), r435,
    r440, r441, r442, r443.trans (by rw [Z12]; simp [nf]), r444, r445.trans (by rw [Z01]; simp [nf]), r450, r451, r452, r453, r454.trans (by rw [Z01]; simp [nf]), r455,
    r500, r501, r502, r503, r504, r505, r510, r511, r512, r513, r514, r515,
    r520, r521, r522, r523, r524, r525, r530, r531, r532, r533, r534, r535.trans (by rw [Z12]; simp [nf]),
    r540, r541, r542, r543, r544, r545.trans (by rw [Z02]; simp [nf]), r550, r551, r552, r553.trans (by rw [Z12]; simp [nf]), r554.trans (by rw [Z02]; simp [nf]), r555]

end QGdS
#print axioms QGdS.kill_nf
#print axioms QGdS.nf_of