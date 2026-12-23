import QGdSDualD

/-! # The T-dual configuration solves the O4 system: flux equations, tadpole; no central direction in `g₀` (Lemma 6) -/

namespace QGdS
open Finset
set_option maxHeartbeats 3000000

variable {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {H : Ten 6 3} {F : (q : ℕ) → Ten 6 q}
  {J : (q : ℕ) → Ten 6 q} {Λ t : ℝ}

theorem nc5 {a b c d e : Fin 6} (ha : a ≠ 5) (hb : b ≠ 5) (hc : c ≠ 5) (hd : d ≠ 5) (he : e ≠ 5) :
    ∀ i, (![a, b, c, d, e] : Fin 5 → Fin 6) i ≠ 5 := by
  intro i; fin_cases i; exacts [ha, hb, hc, hd, he]

/-- The end of the proof for `p = 4`, from any solution of the O4 system. -/
theorem Sys4.false {k : Fin 6} (s : Sys4 k f H F J Λ t) (hL : 0 < Λ)
    (hJ : ∃ v, Function.Injective v ∧ J 5 v ^ 2 = t ^ 2) : False := by
  have N := s.N_ne hL hJ
  have tr : ∀ {f : Fin 6 → Fin 6 → Fin 6 → ℝ} {R : Fin 6 → Fin 6 → ℝ} {k : Fin 6}, Orth R →
      (∀ b, R 0 b = if b = k then 1 else 0) → (∃ a b, f a k b ≠ 0) → ∃ a b, rotf R f a 0 b ≠ 0 := by
    intro f R k hR hk hN
    by_contra h'; push Not at h'
    obtain ⟨a, b, hab⟩ := hN
    exact hab (ne_rotate hR hk h' a b)
  obtain ⟨R, hR, hk⟩ := exists_orth ({0} : Finset (Fin 6)) (fun _ b => if b = k then (1 : ℝ) else 0)
    (by intro i hi j hj; rw [mem_singleton] at hi hj; subst hi hj; simp)
  have hk0 : ∀ b, R 0 b = if b = k then 1 else 0 := fun b => by rw [hk 0 (by simp)]
  have s0 := s.rotate hR (k' := 0) hk0
  have N0 := tr hR hk0 N
  obtain ⟨R1, hR1, e1, h1⟩ := s0.exists_nf1 hL N0
  have h1' : ∀ b, R1 0 b = if b = 0 then 1 else 0 := fun b => by rw [e1]; rfl
  have s1 := s0.rotate hR1 (k' := 0) h1'
  have N1 := tr hR1 h1' N0
  obtain ⟨R2, hR2, e2, h2, w23, w34, w35⟩ := s1.exists_nf2 h1 hL
  have h2' : ∀ b, R2 0 b = if b = 0 then 1 else 0 := fun b => by rw [e2]; rfl
  have s2 := s1.rotate hR2 (k' := 0) h2'
  have N2 := tr hR2 h2' N1
  obtain ⟨c1, c2⟩ := s2.N_col h2 hL w23 w34 w35
  obtain ⟨R3, hR3, e3, n1, n2, n3⟩ := s2.exists_nf3 h2 N2 c1 c2
  have h3' : ∀ b, R3 0 b = if b = 0 then 1 else 0 := fun b => by rw [e3]; rfl
  exact (s2.rotate hR3 (k' := 0) h3').final hL n1 n2 n3

/-- Sources of the dual configuration. -/
noncomputable def Jd (f : Fin 6 → Fin 6 → Fin 6 → ℝ) (H : Ten 6 3) (F : (q : ℕ) → Ten 6 q) : (q : ℕ) → Ten 6 q
  | 5 => fun v => dext (fd f H) (W4 F) v - wedge (Hd f H) (W2 F) v
  | _ => 0

namespace Sys5
variable (s : Sys5 {4, 5} f H F J Λ t) (hc : ∀ a b, f a 5 b = 0)
include s hc

/-! ## The `H` equation -/

theorem dKB_nc {i j} (hi : i ≠ 5) (hj : j ≠ 5) :
    -(1 / 2) * ∑ a, ∑ b, fd f H i a b * Hd f H ![a, b, j] + 1 / 2 * ip (W2 F) (i2 (W4 F) i j)
      = -(1 / 2) * ∑ a, ∑ b, f i a b * H ![a, b, j] + 1 / 2 * ∑ b, F 1 ![b] * F 3 ![i, j, b]
        + 1 / 2 * ip (F 3) (i2 (F 5) i j) := by
  have X : ∑ a, ∑ b, fd f H i a b * Hd f H ![a, b, j] = ∑ a, ∑ b, f i a b * H ![a, b, j] := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [fd_n hi]
    by_cases ha : a = 5
    · rw [ha, hc]; ring
    by_cases hb : b = 5
    · rw [hb, s.hc' hc]; ring
    rw [s.Hdn ha hb hj]
  have Y := ip_nc s.altW2 (alt_i2 s.altW4 i j) s.altQ (alt_i2 s.altP i j) 5 (fun v hv => by
    rw [s.W2ncv hv]
    show _ * W4 F (Fin.cons i (Fin.cons j v)) = _
    rw [s.W4nc (ncc hi (ncc hj hv))]; rfl)
  have z : cip (fun u : Fin 2 → Fin 6 => F 3 (Fin.cons 5 u))
      (i2 (fun u : Fin 4 → Fin 6 => F 5 (Fin.cons 5 u)) i j) 5 5 = 0 := cip_z _ _ s.F3_55
  have w : cip (W2 F) (i2 (W4 F) i j) 5 5 = ∑ b, F 1 ![b] * F 3 ![i, j, b] := by
    rw [cip2']
    refine sum_congr rfl fun b _ => ?_
    rw [s.W25]
    show -F 1 ![b] * W4 F ![i, j, 5, b] = _
    by_cases hb : b = 5
    · rw [hb, s.F1_5]; ring
    · rw [s.altW4.s4b, s.W4_5 hi hj hb]; ring
  have e : ip (fun u : Fin 2 → Fin 6 => F 3 (Fin.cons 5 u))
      (i2 (fun u : Fin 4 → Fin 6 => F 5 (Fin.cons 5 u)) i j) = ip (F 3) (i2 (F 5) i j) := by
    rw [ip_cut (s.E.altF 3) (alt_i2 (s.E.altF 5) i j) 5 (fun v hv => by
      show _ * F 5 (Fin.cons i (Fin.cons j v)) = 0
      rw [s.F5nc _ (ncc hi (ncc hj hv)), mul_zero])]
    unfold ip cip
    refine congrArg₂ (· * ·) rfl (sum_congr rfl fun u _ => congrArg₂ (· * ·) rfl ?_)
    exact (mv3 (s.E.altF 5) i j 5 u).symm
  rw [X, Y, z, w, e]; ring

theorem dKB5 {i} (hi : i ≠ 5) :
    -(1 / 2) * ∑ a, ∑ b, fd f H i a b * Hd f H ![a, b, 5] + 1 / 2 * ip (W2 F) (i2 (W4 F) i 5)
      - (-(1 / 2) * ∑ a, ∑ b, fd f H 5 a b * Hd f H ![a, b, i] + 1 / 2 * ip (W2 F) (i2 (W4 F) 5 i)) = 0 := by
  have T1 : ∑ a, ∑ b, fd f H i a b * Hd f H ![a, b, 5] = ∑ a, ∑ b, f 5 a b * f i a b :=
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [fd_n hi, s.Hd__5 hc]; ring
  have T2 : ∑ a, ∑ b, fd f H 5 a b * Hd f H ![a, b, i] = ∑ a, ∑ b, H ![5, a, b] * H ![i, a, b] := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [s.fd_5]
    by_cases ha : a = 5
    · rw [ha, s.H55]; ring
    by_cases hb : b = 5
    · rw [hb, s.H5_5]; ring
    rw [s.Hdn ha hb hi, s.E.altH.s3b a b i, s.E.altH.s3a a i b]; ring
  have k := ip_nc s.altW2 (alt_i2 s.altW4 5 i) s.altQ (alt_smul (-1) ((s.E.altF 3).contract i)) 5
    (fun v hv => by
      rw [s.W2ncv hv]
      show _ * W4 F (Fin.cons 5 (Fin.cons i v)) = _
      rw [s.W4c (ncc hi hv)]; ring)
  have z1 : cip (W2 F) (i2 (W4 F) 5 i) 5 5 = 0 := cip_z' _ _ (s.W4_5x5 i)
  have z2 : cip (fun u : Fin 2 → Fin 6 => F 3 (Fin.cons 5 u))
      (fun v : Fin 2 → Fin 6 => -1 * F 3 (Fin.cons i v)) 5 5 = 0 := cip_z _ _ s.F3_55
  have T3 : ip (W2 F) (i2 (W4 F) 5 i) = -cip (F 3) (F 3) 5 i := by
    have e : ip (fun u : Fin 2 → Fin 6 => F 3 (Fin.cons 5 u)) (fun v => F 3 (Fin.cons i v))
      = cip (F 3) (F 3) 5 i := rfl
    rw [k, z1, z2, ip_smul_r, e]; ring
  have h := s.ein 5 i
  rw [s.ric5 hc, if_neg (Ne.symm hi), cip1, s.F1_5, s.c5i hi, cip3] at h
  rw [T1, T2, i2_swap s.altW4 i 5, ip_smul_r, T3]; linarith

theorem dfluxB (B : Ten 6 2) (hB : Alt B) :
    ip (dext (fd f H) B) (Hd f H) + ∑ q ∈ range 5, ip (wedge B (Fd F q)) (Fd F (2 + q)) = 0 := by
  have S : ∑ q ∈ range 5, ip (wedge B (Fd F q)) (Fd F (2 + q)) = ip (wedge B (W2 F)) (W4 F : Ten 6 (2 + 2)) := by
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero,
      wz B (Fd_zero 0 (by decide) (by decide)), wz B (Fd_zero 1 (by decide) (by decide)),
      wz B (Fd_zero 3 (by decide) (by decide)), ip_wz _ (Fd_zero (2 + 4) (by decide) (by decide)),
      ip_zero_left, ip_zero_left, ip_zero_left]
    show 0 + 0 + 0 + ip (wedge B (W2 F)) (W4 F : Ten 6 (2 + 2)) + 0 + 0 = _
    ring
  have a1 : ip (dext (fd f H) B) (Hd f H) = _ := adj1 B s.altHd
  have a2 : ip (wedge B (W2 F)) (W4 F : Ten 6 (2 + 2)) = _ := ip_wedge_l B (W2 F) (G := W4 F) s.altW4
  have b2 : ∀ u : Fin 2 → Fin 6, ip (W2 F) (fun w => W4 F (Fin.append u w : Fin (2 + 2) → Fin 6))
      = ip (W2 F) (i2 (W4 F) (u 0) (u 1)) := by
    intro u; congr 1; funext w; refine congrArg (W4 F) (funext fun k => ?_)
    fin_cases k <;> rfl
  simp only [b2] at a2
  have K := sum_zero_of_asym (fun w : Fin 2 → Fin 6 =>
    -(1 / 2) * (∑ a, ∑ b, fd f H (w 0) a b * Hd f H ![a, b, w 1])
      + 1 / 2 * ip (W2 F) (i2 (W4 F) (w 0) (w 1)) + 0 * 0) (fun v => by
    rw [asym_two]
    show -(1 / 2) * (∑ a, ∑ b, fd f H (v 0) a b * Hd f H ![a, b, v 1])
      + 1 / 2 * ip (W2 F) (i2 (W4 F) (v 0) (v 1)) + 0 * 0
      - (-(1 / 2) * (∑ a, ∑ b, fd f H (v 1) a b * Hd f H ![a, b, v 0])
      + 1 / 2 * ip (W2 F) (i2 (W4 F) (v 1) (v 0)) + 0 * 0) = 0
    by_cases h0 : v 0 = 5
    · by_cases h1 : v 1 = 5
      · rw [h0, h1]; ring
      · rw [h0]; linarith [s.dKB5 hc h1]
    · by_cases h1 : v 1 = 5
      · rw [h1]; linarith [s.dKB5 hc h0]
      · linarith [s.dKB_nc hc h0 h1, s.dKB_nc hc h1 h0, s.KB (v 0) (v 1)]) hB
  rw [lin3 B (fun w => ∑ a, ∑ b, fd f H (w 0) a b * Hd f H ![a, b, w 1])
    (fun w => ip (W2 F) (i2 (W4 F) (w 0) (w 1))) (fun _ => 0)] at K
  have f2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [S, a1, a2, f2]; linarith

/-! ## The `F₂` equation -/

theorem dK0 (i) : -(1 / 2) * ∑ a, ∑ b, fd f H i a b * W2 F ![a, b]
    + ip (Hd f H) (fun u => W4 F (Fin.cons i u)) = 0 := by
  by_cases hi : i = 5
  · subst hi
    have X : ∑ a, ∑ b, fd f H 5 a b * W2 F ![a, b] = ∑ a, ∑ b, H ![5, a, b] * F 3 ![5, a, b] := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [s.fd_5]
      by_cases ha : a = 5
      · rw [ha, s.H55]; ring
      by_cases hb : b = 5
      · rw [hb, s.H5_5]; ring
      rw [s.W2nc ha hb]
    have k := ip_nc s.altHd (s.altW4.contract 5) s.E.altH (alt_smul (-1) (s.E.altF 3)) 5
      (fun v hv => by rw [s.Hdnc hv, s.W4c hv]; ring)
    have z : cip (Hd f H) (fun u : Fin 3 → Fin 6 => W4 F (Fin.cons 5 u)) 5 5 = 0 := cip_z' _ _ s.W4_55
    have z0 : ip H (F 3) = 0 := s.E.fluxC0
    rw [X, k, z, ip_smul_r, z0, cip_smul_r, cip3']; ring
  · have X : ∑ a, ∑ b, fd f H i a b * W2 F ![a, b] = ∑ a, ∑ b, f i a b * F 3 ![a, b, 5] := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [fd_n hi]
      by_cases ha : a = 5
      · rw [ha, hc]; ring
      by_cases hb : b = 5
      · rw [hb, s.hc' hc]; ring
      rw [s.W2nc ha hb, (s.E.altF 3).s3b a b 5, (s.E.altF 3).s3a a 5 b]; ring
    have k := ip_nc s.altHd (s.altW4.contract i) s.E.altH (alt_i2 (s.E.altF 5) 5 i) 5
      (fun v hv => by rw [s.Hdnc hv, s.W4nc (ncc hi hv)]; rfl)
    have z : cip H (i2 (F 5) 5 i) 5 5 = 0 := cip_z' _ _ (s.F5_5x5 i)
    have w : cip (Hd f H) (fun u : Fin 3 → Fin 6 => W4 F (Fin.cons i u)) 5 5
        = 1 / 2 * ∑ a, ∑ b, f 5 a b * F 3 ![a, b, i] := by
      rw [cip3']; congr 1
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [s.Hd5 hc]
      show f 5 a b * W4 F ![i, 5, a, b] = _
      by_cases ha : a = 5
      · rw [ha, hc]; ring
      by_cases hb : b = 5
      · rw [hb, s.hc' hc]; ring
      rw [s.W4_5 hi ha hb, (s.E.altF 3).s3b a b i, (s.E.altF 3).s3a a i b]; ring
    have h := s.K1 i 5
    rw [i2_swap (s.E.altF 5) i 5, ip_smul_r] at h
    rw [X, k, z, w]; linarith

theorem dfluxC0 (C : Ten 6 1) (hC : Alt C) :
    ip (dext (fd f H) C) (W2 F : Ten 6 (2 + 0)) - ip (wedge (Hd f H) C) (W4 F : Ten 6 (3 + 1)) = 0 := by
  have a1 : ip (dext (fd f H) C) (W2 F : Ten 6 (2 + 0)) = _ := adj0 C s.altW2
  have a2 : ip (wedge (Hd f H) C) (W4 F : Ten 6 (3 + 1)) = _ := ip_wedge_r (Hd f H) C (G := W4 F) s.altW4
  have b2 : ∀ w : Fin 1 → Fin 6, ip (Hd f H) (fun u => W4 F (Fin.append u w : Fin (3 + 1) → Fin 6))
      = -ip (Hd f H) (fun u => W4 F (Fin.cons (w 0) u)) := by
    intro w
    have e : (fun u : Fin 3 → Fin 6 => W4 F (Fin.append u w : Fin (3 + 1) → Fin 6))
        = fun u => (-1) * W4 F (Fin.cons (w 0) u) := by
      funext u
      have : w = ![w 0] := by funext k; fin_cases k; rfl
      rw [this, app31 s.altW4]; simp
    rw [e, ip_smul_r]; ring
  simp only [b2] at a2
  have K := sum_zero_of_asym (fun w : Fin 1 → Fin 6 =>
    -(1 / 2) * (∑ a, ∑ b, fd f H (w 0) a b * W2 F ![a, b])
      + 1 * ip (Hd f H) (fun u => W4 F (Fin.cons (w 0) u)) + 0 * 0) (fun v => by
    rw [asym_one]
    show -(1 / 2) * (∑ a, ∑ b, fd f H (v 0) a b * W2 F ![a, b])
      + 1 * ip (Hd f H) (fun u => W4 F (Fin.cons (v 0) u)) + 0 * 0 = 0
    linarith [s.dK0 hc (v 0)]) hC
  rw [lin3 C (fun w => ∑ a, ∑ b, fd f H (w 0) a b * W2 F ![a, b])
    (fun w => ip (Hd f H) (fun u => W4 F (Fin.cons (w 0) u))) (fun _ => 0)] at K
  have f1 : ((Nat.factorial 1 : ℕ) : ℝ) = 1 := by norm_num [Nat.factorial]
  rw [a1, a2, f1]
  simp only [mul_neg, sum_neg_distrib]; linarith

/-! ## The `F₄` equation -/

theorem dZ5 {i j} (hi : i ≠ 5) (hj : j ≠ 5) :
    ∑ a, ∑ b, fd f H i a b * W4 F ![a, b, j, 5] - ∑ a, ∑ b, fd f H j a b * W4 F ![a, b, i, 5]
      + ∑ a, ∑ b, fd f H 5 a b * W4 F ![a, b, i, j] = 0 := by
  have M : ∀ {i j}, i ≠ 5 → j ≠ 5 → ∑ a, ∑ b, fd f H i a b * W4 F ![a, b, j, 5]
      = ∑ a, ∑ b, f i a b * F 3 ![a, b, j] := by
    intro i j hi hj
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [fd_n hi]
    by_cases ha : a = 5
    · rw [ha, hc]; ring
    by_cases hb : b = 5
    · rw [hb, s.hc' hc]; ring
    rw [s.W4__5 ha hb hj]
  have M5 : ∑ a, ∑ b, fd f H 5 a b * W4 F ![a, b, i, j] = 2 * ip H (i2 (F 5) i j) := by
    rw [ip_cut s.E.altH (alt_i2 (s.E.altF 5) i j) 5 (fun v hv => by
      show _ * F 5 (Fin.cons i (Fin.cons j v)) = 0
      rw [s.F5nc _ (ncc hi (ncc hj hv)), mul_zero]), cip3', ← mul_assoc]
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [s.fd_5]
    by_cases ha : a = 5
    · rw [ha, s.H55]; ring
    by_cases hb : b = 5
    · rw [hb, s.H5_5]; ring
    rw [s.W4n ha hb hi hj]
    refine congrArg₂ (· * ·) rfl ?_
    have h := app32 (s.E.altF 5) ![5, a, b] i j
    refine Eq.trans ?_ h
    refine congrArg (F 5) (funext fun k => ?_)
    fin_cases k <;> rfl
  have h := s.K1 i j
  rw [i2_swap (s.E.altF 5) j i, ip_smul_r] at h
  rw [M hi hj, M hj hi, M5]; linarith

theorem dZnc {i j l} (hi : i ≠ 5) (hj : j ≠ 5) (hl : l ≠ 5) :
    ∑ a, ∑ b, fd f H i a b * W4 F ![a, b, j, l] - ∑ a, ∑ b, fd f H j a b * W4 F ![a, b, i, l]
      + ∑ a, ∑ b, fd f H l a b * W4 F ![a, b, i, j] = 0 := by
  have g := s.E.altF 5
  have M : ∀ {i j l}, i ≠ 5 → j ≠ 5 → l ≠ 5 → ∑ a, ∑ b, fd f H i a b * W4 F ![a, b, j, l]
      = ∑ a, ∑ b, f i a b * F 5 ![a, b, 5, j, l] := by
    intro i j l hi hj hl
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [fd_n hi]
    by_cases ha : a = 5
    · rw [ha, hc]; ring
    by_cases hb : b = 5
    · rw [hb, s.hc' hc]; ring
    rw [s.W4n ha hb hj hl, s5b g a b 5 j l, s5a g a 5 b j l]; ring
  have k := s.K3 5 i j l
  have z : ∑ a, ∑ b, f 5 a b * F 5 ![a, b, i, j, l] = 0 := by
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    by_cases ha : a = 5
    · rw [ha, hc]; ring
    by_cases hb : b = 5
    · rw [hb, s.hc' hc]; ring
    rw [s.F5nc _ (nc5 ha hb hi hj hl), mul_zero]
  have e1 : ∑ a, ∑ b, f j a b * F 5 ![a, b, i, 5, l] = -∑ a, ∑ b, f j a b * F 5 ![a, b, 5, i, l] := by
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [s5c g a b i 5 l]; ring
  have e2 : ∑ a, ∑ b, f l a b * F 5 ![a, b, i, j, 5] = ∑ a, ∑ b, f l a b * F 5 ![a, b, 5, i, j] :=
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [s5d g a b i j 5, s5c g a b i 5 j]; ring
  rw [z, e1, e2] at k
  rw [M hi hj hl, M hj hi hl, M hl hi hj]; linarith

theorem dfluxC2 (C : Ten 6 3) (hC : Alt C) : ip (dext (fd f H) C) (W4 F : Ten 6 (2 + 2)) = 0 := by
  have a1 : ip (dext (fd f H) C) (W4 F : Ten 6 (2 + 2)) = _ := adj2 C s.altW4
  set M : Fin 6 → Fin 6 → Fin 6 → ℝ := fun i j l => ∑ a, ∑ b, fd f H i a b * W4 F ![a, b, j, l] with hM
  have sw : ∀ i j l, M i j l = -M i l j := by
    intro i j l
    simp only [hM, ← sum_neg_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [s.altW4.s4c a b j l]; ring
  have Z5 : ∀ {i j}, i ≠ 5 → j ≠ 5 → M i j 5 - M j i 5 + M 5 i j = 0 := fun hi hj => s.dZ5 hc hi hj
  have Z : ∀ i j l, M i j l - M j i l + M l i j = 0 := by
    intro i j l
    by_cases hi : i = 5 <;> by_cases hj : j = 5 <;> by_cases hl : l = 5
    · subst hi hj hl; linarith [sw 5 5 5]
    · rw [hi, hj]; linarith [sw l 5 5]
    · rw [hi, hl]; linarith [sw j 5 5, sw 5 5 j]
    · rw [hi]; linarith [Z5 hj hl, sw j 5 l, sw l 5 j]
    · rw [hj, hl]; linarith [sw i 5 5]
    · rw [hj]; linarith [Z5 hi hl, sw i 5 l, sw l 5 i, sw 5 i l]
    · rw [hl]; exact Z5 hi hj
    · exact s.dZnc hc hi hj hl
  have K := sum_zero_of_asym (fun w : Fin 3 → Fin 6 => M (w 0) (w 1) (w 2)) (fun v => by
    rw [asym_three]
    show M (v 0) (v 1) (v 2) - M (v 0) (v 2) (v 1) - M (v 1) (v 0) (v 2) + M (v 1) (v 2) (v 0)
      - M (v 2) (v 1) (v 0) + M (v 2) (v 0) (v 1) = 0
    linarith [Z (v 0) (v 1) (v 2), sw (v 0) (v 2) (v 1), sw (v 1) (v 2) (v 0), sw (v 2) (v 1) (v 0)]) hC
  rw [a1]
  have K' : ∑ w, C w * ∑ a, ∑ b, fd f H (w 0) a b * W4 F ![a, b, w 1, w 2] = 0 := K
  rw [K', mul_zero]

/-! ## The tadpole and the parities -/

theorem dJ5 : dext (fd f H) (W4 F) ![5, 0, 1, 2, 3] - wedge (Hd f H) (W2 F) ![5, 0, 1, 2, 3]
    = J 4 ![0, 1, 2, 3] := by
  have D : ∀ a b c d, c ≠ 5 → d ≠ 5 → ∑ u, fd f H u a b * W4 F ![u, 5, c, d]
      = ∑ u, f u a b * F 3 ![u, c, d] - f 5 a b * F 3 ![5, c, d] := by
    intro a b c d hc5 hd
    rw [sum_except 5 (fun u => fd f H u a b * W4 F ![u, 5, c, d]) (fun u => f u a b * F 3 ![u, c, d])
      (fun u hu => by rw [fd_n hu, s.W4_5 hu hc5 hd]),
      s.altW4.eq_zero (v := ![5, 5, c, d]) (i := 0) (j := 1) (by decide) rfl]; ring
  have e := s.b3 0 1 2 3
  rw [dextA4 (s.fd_anti hc) s.altW4, wedgeA32 s.altHd s.altW2]
  simp only [s.fd_2 hc, zero_mul, sum_const_zero]
  simp only [sum_add_distrib, sum_sub_distrib] at e
  rw [D _ _ _ _ (by decide) (by decide), D _ _ _ _ (by decide) (by decide), D _ _ _ _ (by decide) (by decide),
    D _ _ _ _ (by decide) (by decide), D _ _ _ _ (by decide) (by decide), D _ _ _ _ (by decide) (by decide),
    s.Hd5 hc, s.Hd5 hc, s.Hd5 hc, s.Hd5 hc, s.Hd5 hc, s.Hd5 hc, s.W25, s.W25, s.W25, s.W25,
    s.W2nc (by decide) (by decide), s.W2nc (by decide) (by decide), s.W2nc (by decide) (by decide),
    s.W2nc (by decide) (by decide), s.W2nc (by decide) (by decide), s.W2nc (by decide) (by decide),
    s.Hdn (by decide) (by decide) (by decide), s.Hdn (by decide) (by decide) (by decide),
    s.Hdn (by decide) (by decide) (by decide), s.Hdn (by decide) (by decide) (by decide)]
  linear_combination e

theorem dpf (a b c) (h : Odd (legs {4} ![a, b, c])) : fd f H a b c = 0 := by
  by_cases hb : b = 5
  · rw [hb]; exact s.fd_2 hc a c
  by_cases h3 : c = 5
  · rw [h3]; exact s.fd_3 hc a b
  by_cases ha : a = 5
  · rw [ha] at h ⊢
    rw [s.fd_5]; refine s.pH _ ?_
    have l1 := legs_cons {4} 5 ![b, c]; have l2 := legs_cons {4, 5} 5 ![b, c]
    rw [if_neg (by decide), legs45 (nc2 hb h3)] at l1
    rw [if_pos (by decide)] at l2
    have l1' : legs {4} ![5, b, c] = 1 + legs {4, 5} ![b, c] := l1
    have l2' : legs {4, 5} ![5, b, c] = 0 + legs {4, 5} ![b, c] := l2
    rw [l1'] at h; rw [l2']; rw [Nat.odd_iff] at h ⊢; omega
  · rw [fd_n ha]; exact s.pf _ _ _ (by rwa [← legs45 (nc3 ha hb h3)])

/-- **T-duality**: the dual data solve the O4 system along `e_4`. -/
theorem dual : Sys4 4 (fd f H) (Hd f H) (Fd F) (Jd f H F) Λ t := by
  have z : ∀ q, q ≠ 2 → q ≠ 4 → Fd F q = 0 := Fd_zero
  have l0 : ∀ {m} (u : Fin m → Fin 6), legs {4, 5} (Fin.cons 5 u : Fin (m + 1) → Fin 6) = legs {4, 5} u :=
    fun u => by rw [legs_cons, if_pos (by decide), zero_add]
  have N : ∑ q ∈ range 7, nsq (Fd F q) = nsq (W2 F) + nsq (W4 F) := by
    simp only [sum_range_succ, sum_range_zero, z 0 (by decide) (by decide), z 1 (by decide) (by decide),
      z 3 (by decide) (by decide), z 5 (by decide) (by decide), z 6 (by decide) (by decide), nsq_zero]
    show 0 + 0 + 0 + nsq (W2 F) + 0 + nsq (W4 F) + 0 + 0 = _
    ring
  have zc : ∀ m x y, m + 1 ≠ 2 → m + 1 ≠ 4 → cip (Fd F (m + 1)) (Fd F (m + 1)) x y = 0 := fun m x y h h' =>
    cip_z _ _ fun u => by rw [z _ h h']; rfl
  have C : ∀ x y, ∑ m ∈ range 6, cip (Fd F (m + 1)) (Fd F (m + 1)) x y
      = cip (W2 F) (W2 F) x y + cip (W4 F) (W4 F) x y := by
    intro x y
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_zero, zc 0 x y (by decide) (by decide), zc 2 x y (by decide) (by decide),
      zc 4 x y (by decide) (by decide), zc 5 x y (by decide) (by decide)]
    show 0 + 0 + cip (W2 F) (W2 F) x y + 0 + cip (W4 F) (W4 F) x y + 0 + 0 = _
    ring
  refine ⟨⟨s.fd_anti hc, s.fd_jac hc, s.fd_unim hc, s.altHd, s.altFd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    s.Hd_closed hc, s.dfluxB hc, ?_, ?_⟩, fun v => rfl, s.dpf hc, ?_, ?_, ?_, z 0 (by decide) (by decide),
    z 6 (by decide) (by decide), fun q hq => z q (by rintro rfl; exact absurd hq (by decide))
      (by rintro rfl; exact absurd hq (by decide))⟩
  · rw [N]; exact s.dL1 hc
  · have h := s.dL2 hc
    simp only [sum_range_succ, sum_range_zero, z 0 (by decide) (by decide), z 1 (by decide) (by decide),
      z 3 (by decide) (by decide), z 5 (by decide) (by decide), z 6 (by decide) (by decide), nsq_zero]
    push_cast
    show 0 = t + 2 * nsq (Hd f H) - (0 + (5 - 0) * 0 + (5 - 1) * 0 + (5 - 2) * nsq (W2 F) + (5 - 3) * 0
      + (5 - 4) * nsq (W4 F) + (5 - 5) * 0 + (5 - 6) * 0)
    linarith
  · intro x y
    rw [N, C]
    by_cases hx : x = 5
    · by_cases hy : y = 5
      · rw [hx, hy, s.dE55 hc, if_pos rfl, if_neg (by decide)]; ring
      · rw [hx, s.dE5 hc hy, if_neg (Ne.symm hy), if_neg (fun h => absurd h.1 (by decide))]; ring
    · by_cases hy : y = 5
      · rw [hy, ric_symm, cip_symm (Hd f H), cip_symm (W2 F), cip_symm (W4 F), s.dE5 hc hx, if_neg hx,
          if_neg (fun h => absurd h.2 (by decide))]; ring
      · rw [s.dExy hc hx hy]
        by_cases hxy : x = y
        · subst hxy
          by_cases h4 : x = 4
          · simp only [h4, and_self, if_true]; ring
          · simp only [h4, and_self, if_true, if_false]; ring
        · rw [if_neg hxy, if_neg hxy, if_neg (fun h => hxy (h.1.trans h.2.symm))]; ring
  · intro v; rw [dz (z 1 (by decide) (by decide))]; rfl
  · intro v
    rw [wz _ (z 0 (by decide) (by decide))]
    show dext (fd f H) (W2 F) v - 0 = 0
    rw [s.W2_closed hc]; ring
  · intro v
    rw [wz _ (z 1 (by decide) (by decide)), dz (z 3 (by decide) (by decide))]
    show (0 : ℝ) - 0 = 0; ring
  · intro v; rfl
  · intro v
    rw [wz _ (z 3 (by decide) (by decide)), dz (z 5 (by decide) (by decide))]
    show (0 : ℝ) - 0 = 0; ring
  · exact ip_wz _ (z 3 (by decide) (by decide))
  · intro m C hC
    rcases m with _ | _ | _ | m
    · exact s.dfluxC0 hc C hC
    · rw [ip_wz _ (z (2 + 1) (by decide) (by decide)), ip_wz _ (z (3 + (1 + 1)) (by decide) (by decide))]; ring
    · rw [ip_wz (wedge (Hd f H) C) (z (3 + (2 + 1)) (by decide) (by decide)), sub_zero]
      exact s.dfluxC2 hc C hC
    · rw [ip_wz _ (z (2 + (m + 3)) (by omega) (by omega)),
        ip_wz _ (z (3 + (m + 3 + 1)) (by omega) (by omega))]; ring
  · refine par5 s.altHd (fun v h ho => ?_) (fun u h ho => ?_)
    · rw [s.Hdnc h]; exact s.pH v ho
    · rw [s.Hdc hc]; refine s.pf _ _ _ ?_
      have e : (![5, u 0, u 1] : Fin 3 → Fin 6) = Fin.cons 5 u := by funext k; fin_cases k <;> rfl
      rw [e, l0]; rw [Nat.odd_iff] at ho ⊢; omega
  · refine par5 s.altW2 (fun v h ho => ?_) (fun u h ho => ?_)
    · show W2 F v = 0; rw [s.W2ncv h]; exact s.p3 _ (by rw [l0]; exact ho)
    · show W2 F (Fin.cons 5 u) = 0; rw [s.W2c, s.p1 u (by rw [Nat.odd_iff] at ho ⊢; omega), neg_zero]
  · refine par5 s.altW4 (fun v h ho => ?_) (fun u h ho => ?_)
    · show W4 F v = 0; rw [s.W4nc h]; exact s.p5 _ (by rw [l0]; exact ho)
    · show W4 F (Fin.cons 5 u) = 0; rw [s.W4c h, s.p3 u (by rw [Nat.odd_iff] at ho ⊢; omega), neg_zero]

/-- **Lemma 6** in an adapted frame: `e_5 ∈ g₀` is not central. -/
theorem no_central5 (hL : 0 < Λ) : False := by
  refine (s.dual hc).false hL ⟨![5, 0, 1, 2, 3], by decide, ?_⟩
  show (dext (fd f H) (W4 F) ![5, 0, 1, 2, 3] - wedge (Hd f H) (W2 F) ![5, 0, 1, 2, 3]) ^ 2 = t ^ 2
  have aJ : Alt (J 4) := by
    have : J 4 = fun v => dext f (F 3) v - wedge H (F 1) v := funext fun v => (s.E.bi3 v).symm
    rw [this]; exact alt_sub (Alt.dext f (F 3)) (Alt.wedge H (F 1))
  rw [s.dJ5 hc, ← s.J4n, top4 aJ s.J4]

end Sys5
end QGdS
#print axioms QGdS.Sys5.dual
#print axioms QGdS.Sys5.no_central5
