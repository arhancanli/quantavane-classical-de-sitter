import QGdSA5C
import QGdSA5D

/-! # Theorem 4, type IIA: `d = 5` -/

namespace QGdS
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

section
variable {n m : ℕ}

theorem orth_of_bij {g : Fin n → Fin n} (hg : Function.Bijective g) :
    Orth (fun a b => if b = g a then (1 : ℝ) else 0) := by
  refine ⟨fun b x => ?_, fun a b => ?_⟩
  · show ∑ a, (if b = g a then (1 : ℝ) else 0) * (if x = g a then 1 else 0) = _
    rw [hg.sum_comp (fun y => (if b = y then (1 : ℝ) else 0) * (if x = y then 1 else 0)),
      sum_eq_single b (fun y _ hy => by rw [if_neg (Ne.symm hy), zero_mul]) (by simp), if_pos rfl, one_mul]
    by_cases h : b = x
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  · show ∑ y, (if y = g a then (1 : ℝ) else 0) * (if y = g b then 1 else 0) = _
    rw [sum_eq_single (g a) (fun y _ hy => by rw [if_neg hy, zero_mul]) (by simp), if_pos rfl, one_mul]
    by_cases h : a = b
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (fun e => h (hg.1 e))]

theorem dext_lin (f : Fin n → Fin n → Fin n → ℝ) (A B : Ten n (m + 1)) (a b : ℝ) (v) :
    dext f (fun u => a * A u + b * B u) v = a * dext f A v + b * dext f B v := by
  have h : (fun w : Fin (2 + m) → Fin n => ∑ x, f x (w (Fin.castAdd m 0)) (w (Fin.castAdd m 1)) *
      (a * A (Fin.cons x (w ∘ Fin.natAdd 2)) + b * B (Fin.cons x (w ∘ Fin.natAdd 2))))
      = fun w => a * (∑ x, f x (w (Fin.castAdd m 0)) (w (Fin.castAdd m 1)) * A (Fin.cons x (w ∘ Fin.natAdd 2)))
        + b * (∑ x, f x (w (Fin.castAdd m 0)) (w (Fin.castAdd m 1)) * B (Fin.cons x (w ∘ Fin.natAdd 2))) := by
    funext w
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have k : ∀ S T : Ten n (2 + m), asym (fun w => a * S w + b * T w) v = a * asym S v + b * asym T v := by
    intro S T
    unfold asym
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  unfold dext
  rw [h, k]; ring

/-- The number of legs of `vol_{⊥K}` outside `I`. -/
theorem pv_legs {I K : Finset (Fin n)} {k : ℕ} (h : (Kᶜ).card = k) {u : Fin k → Fin n}
    (hu : legs I u ≠ (Kᶜ ∩ Iᶜ).card) : perpVol K k u = 0 := by
  rcases Torus.pv_cases h u with ⟨σ, rfl⟩ | ⟨i, hi⟩ | ⟨i, j, hij, e⟩
  · exact absurd ((legs_comp I _ σ).trans (legs_enum I K h)) hu
  · exact perpVol_zero hi
  · exact (perpVol_alt K k).eq_zero hij e
end

/-- A frame adapted to two disjoint pairs of directions. -/
theorem exists_adapted {I K : Finset (Fin 5)} (hI : I.card = 2) (hK : K.card = 2) (hd : Disjoint I K) :
    ∃ g : Fin 5 → Fin 5, Function.Bijective g ∧ (∀ a, a ∈ ({3, 4} : Finset (Fin 5)) ↔ g a ∈ I) ∧
      ∀ a, a ∈ ({0, 1} : Finset (Fin 5)) ↔ g a ∈ K := by
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hI
  obtain ⟨k, l, hkl, rfl⟩ := card_eq_two.1 hK
  have hik : i ≠ k := fun h => (disjoint_left.1 hd) (by simp : i ∈ _) (by simp [h])
  have hil : i ≠ l := fun h => (disjoint_left.1 hd) (by simp : i ∈ _) (by simp [h])
  have hjk : j ≠ k := fun h => (disjoint_left.1 hd) (by simp : j ∈ _) (by simp [h])
  have hjl : j ≠ l := fun h => (disjoint_left.1 hd) (by simp : j ∈ _) (by simp [h])
  obtain ⟨m, hm⟩ : ∃ m, m ∉ (({i, j} : Finset (Fin 5)) ∪ {k, l}) := by
    by_contra h; push Not at h
    have h5 : (univ : Finset (Fin 5)).card ≤ (({i, j} : Finset (Fin 5)) ∪ {k, l}).card :=
      card_le_card fun x _ => h x
    have := card_union_le ({i, j} : Finset (Fin 5)) {k, l}
    rw [hI, hK] at this
    rw [card_univ, Fintype.card_fin] at h5; omega
  simp only [mem_union, mem_insert, mem_singleton, not_or] at hm
  obtain ⟨⟨hmi, hmj⟩, hmk, hml⟩ := hm
  have five : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  let g : Fin 5 → Fin 5 := ![k, l, m, i, j]
  have g0 : g 0 = k := rfl
  have g1 : g 1 = l := rfl
  have g2 : g 2 = m := rfl
  have g3 : g 3 = i := rfl
  have g4 : g 4 = j := rfl
  refine ⟨g, Finite.injective_iff_bijective.1 fun a b h => ?_, fun a => ?_, fun a => ?_⟩
  · rcases five a with rfl | rfl | rfl | rfl | rfl <;> rcases five b with rfl | rfl | rfl | rfl | rfl <;>
      simp only [g0, g1, g2, g3, g4] at h <;>
      first
      | rfl
      | exact absurd h hij | exact absurd h.symm hij | exact absurd h hkl | exact absurd h.symm hkl
      | exact absurd h hik | exact absurd h.symm hik | exact absurd h hil | exact absurd h.symm hil
      | exact absurd h hjk | exact absurd h.symm hjk | exact absurd h hjl | exact absurd h.symm hjl
      | exact absurd h hmi | exact absurd h.symm hmi | exact absurd h hmj | exact absurd h.symm hmj
      | exact absurd h hmk | exact absurd h.symm hmk | exact absurd h hml | exact absurd h.symm hml
  · rcases five a with rfl | rfl | rfl | rfl | rfl <;> simp only [g0, g1, g2, g3, g4, mem_insert, mem_singleton] <;>
      simp [hik.symm, hjk.symm, hil.symm, hjl.symm, hmi, hmj]
  · rcases five a with rfl | rfl | rfl | rfl | rfl <;> simp only [g0, g1, g2, g3, g4, mem_insert, mem_singleton] <;>
      simp [hik, hjk, hil, hjl, hmk, hml]

theorem adapted_block {g : Fin 5 → Fin 5} {I I' : Finset (Fin 5)} (h : ∀ a, a ∈ I' ↔ g a ∈ I) (a b) :
    (a ∈ I' ↔ b ∈ I) ∨ (fun a b => if b = g a then (1 : ℝ) else 0) a b = 0 := by
  by_cases hb : b = g a
  · left; rw [hb]; exact h a
  · right; exact if_neg hb

/-! ## Combinatorics of the source sets -/
theorem two_sets : ∀ I K : Finset (Fin 5), (Iᶜ).card = 3 → (Kᶜ).card = 3 → K ≠ I → Odd (Kᶜ ∩ Iᶜ).card →
    I.card = 2 ∧ K.card = 2 ∧ Disjoint I K ∧ (Kᶜ ∩ Iᶜ).card = 1 := by decide

theorem third_set : ∀ I : Finset (Fin 5), I.card = 2 → ∀ K : Finset (Fin 5), K.card = 2 → Disjoint I K →
    ∀ L : Finset (Fin 5), (Lᶜ).card = 3 → Odd (Lᶜ ∩ Iᶜ).card → Odd (Lᶜ ∩ Kᶜ).card → L = I ∨ L = K := by decide

namespace Config
variable {D : Config 5}

/-- The projection of an O6 set `I` excludes 6-branes along `K` if `K^⊥` meets `I^⊥` in an even number of
directions, and 4-branes. -/
theorem Core.o6_par (C : D.Core) {I : Finset (Fin 5)} (hI : (Iᶜ).card = 3) (hO : D.O I) :
    (∀ u, Odd (legs I u + 1) → D.H u = 0) ∧ (∀ u, Odd (legs I u + 1) → D.F 2 u = 0) ∧
    (∀ u, Odd (legs I u + 0) → D.F 4 u = 0) ∧ D.t ∅ = 0 ∧
    ∀ K, (Kᶜ).card = 3 → ¬ Odd (Kᶜ ∩ Iᶜ).card → D.t K = 0 := by
  have pH := C.parH hO
  have p2 := C.parF hO hI 2 1 0 1 (by norm_num) (by norm_num)
  have p4 := C.parF hO hI 4 0 (-1) 1 (by norm_num) (by norm_num)
  have h5 : ((∅ : Finset (Fin 5))ᶜ).card = 5 := by decide
  refine ⟨pH, p2, p4, C.t_zero h5 ?_, fun K hK hn => C.t_zero hK ?_⟩
  · have hl : legs I (((∅ : Finset (Fin 5))ᶜ).orderEmbOfFin h5) = 3 := by
      rw [legs_enum]; clear * - hI; revert I; decide
    rw [← C.bi4, dext_par (C.projf I hO) p4 _ (by rw [hl]; decide), wedge_par pH p2 _ (by rw [hl]; decide),
      sub_zero]
  · have hl : legs I ((Kᶜ).orderEmbOfFin hK) = (Kᶜ ∩ Iᶜ).card := legs_enum I K hK
    have ho : Odd ((Kᶜ ∩ Iᶜ).card + 1) := by
      rw [Nat.not_odd_iff_even] at hn; exact hn.add_one
    have p0 : ∀ u : Fin 0 → Fin 5, Odd (legs I u + 0) → D.F 0 u = 0 := fun u h => by
      exact absurd h (by simp [legs])
    rw [← C.bi2, dext_par (C.projf I hO) p2 _ (by rw [hl]; exact ho), wedge_par pH p0 _ (by rw [hl]; exact ho),
      sub_zero]

/-- An O4-plane set with `t > 0` is impossible. -/
theorem Core.no_O4 (C : D.Core) (hA : ∀ q, Odd q → D.F q = 0) (hL : 0 < D.Λ) : ¬ 0 < D.t ∅ := by
  intro ht
  have h5 : ((∅ : Finset (Fin 5))ᶜ).card = 5 := by decide
  have hO : D.O ∅ := by by_contra h'; linarith [C.dbrane _ h']
  have f0 : D.f = fun _ _ _ => 0 := by
    funext a b c
    exact C.projf ∅ hO a b c (by
      have : legs (∅ : Finset (Fin 5)) ![a, b, c] = 3 := by simp [legs]
      rw [this]; decide)
  have F0 : D.F 0 = 0 := by
    funext v; exact C.parF hO h5 0 1 2 3 (by norm_num) (by norm_num) v (by simp [legs])
  have F4 : D.F 4 = 0 := by
    funext v
    refine C.parF hO h5 4 1 0 2 (by norm_num) (by norm_num) v ?_
    have : legs (∅ : Finset (Fin 5)) v = 4 := by simp [legs]
    rw [this]; decide
  have F6 : D.F 6 = 0 := (C.altF 6).eq_zero_of_lt (by norm_num)
  have hE : ∀ K : Finset (Fin 5), (Kᶜ).card = 5 → K = ∅ := by decide
  have t0 : ∀ K, K ≠ ∅ → D.t K = 0 := by
    intro K hK
    by_cases h3 : (Kᶜ).card = 3
    · refine C.t_zero h3 ?_
      rw [← C.bi2, f0, F0, dext_f0, wedge_zero]; simp
    · exact C.iia_t (by norm_num) hA K h3 (fun h => hK (hE K h))
  have L1 := C.L1; have L2 := C.L2
  unfold Config.F2 at L1
  rw [sum_eq_single ∅ (fun K _ hK => t0 K hK) (by simp)] at L1
  rw [sum_eq_single ∅ (fun K _ hK => by rw [t0 K hK, mul_zero]) (by simp), h5] at L2
  simp only [sum_range_succ, sum_range_zero, hA 1 (by decide), hA 3 (by decide), hA 5 (by decide), F0, F4, F6,
    nsq_zero] at L1 L2
  push_cast at L1 L2
  have b : D.t ∅ ^ 2 = D.src 5 _ ^ 2 := C.t_sq h5
  have W := wedge_sq_le D.H (D.F 2) (v := ((∅ : Finset (Fin 5))ᶜ).orderEmbOfFin h5)
    (((∅ : Finset (Fin 5))ᶜ).orderEmbOfFin h5).injective
  rw [← C.bi4, F4] at b
  rw [show (dext D.f (0 : Ten 5 4)) = 0 from dext_zero D.f] at b
  have b' : D.t ∅ ^ 2 = wedge D.H (D.F 2) (((∅ : Finset (Fin 5))ᶜ).orderEmbOfFin h5) ^ 2 := by
    rw [b]; show (0 - _) ^ 2 = _; ring
  rw [← b'] at W
  have e1 : nsq (D.F 2) = 2 * D.Λ + nsq D.H := by linarith
  have e2 : D.t ∅ = 6 * D.Λ + nsq D.H := by linarith
  rw [e1, e2] at W
  nlinarith [mul_nonneg (nsq_nonneg D.H) hL.le, mul_pos hL hL]

/-- `d = 5`, type IIA. -/
theorem IsSolution.five_iia (hD : D.IsSolution) (hA : ∀ q, Odd q → D.F q = 0)
    (hc : D.Closed ∨ ∃ K₁ K₂, ∀ K, (Kᶜ).card = 3 → D.t K ≠ 0 → K = K₁ ∨ K = K₂) : ¬ 0 < D.Λ := by
  intro hL
  have C := hD.toCore
  have hE : ∀ K : Finset (Fin 5), (Kᶜ).card = 5 → K = ∅ := by decide
  have t0 : ∀ K, (Kᶜ).card ≠ 3 → (Kᶜ).card ≠ 5 → D.t K = 0 := fun K => C.iia_t (by norm_num) hA K
  -- an O6 set is present
  obtain ⟨I, hI, hpos⟩ : ∃ I, (Iᶜ).card = 3 ∧ 0 < D.t I := by
    by_contra h; push Not at h
    have : ∑ K, D.t K ≤ 0 := by
      refine sum_nonpos fun K _ => ?_
      by_cases h3 : (Kᶜ).card = 3
      · exact h K h3
      by_cases h5 : (Kᶜ).card = 5
      · rw [hE K h5]; exact not_lt.1 (C.no_O4 hA hL)
      · exact (t0 K h3 h5).le
    have h1 := C.L1
    have hF : 0 ≤ D.F2 := sum_nonneg fun q _ => nsq_nonneg _
    linarith
  have hO : D.O I := by by_contra h'; linarith [C.dbrane _ h']
  obtain ⟨pH, p2, p4, tE, pK⟩ := C.o6_par hI hO
  have t3 : ∀ K, (Kᶜ).card ≠ 3 → D.t K = 0 := by
    intro K h3
    by_cases h5 : (Kᶜ).card = 5
    · rw [hE K h5]; exact tE
    · exact t0 K h3 h5
  have E := hD.eqs
  have U : ∑ K, (6 - ((Kᶜ).card : ℝ)) * D.t K = 3 * ∑ K, D.t K := by
    rw [Config.Core.weight_sum t3]; norm_num
  rw [U] at E
  by_cases h2 : ∃ K, K ≠ I ∧ D.O K ∧ D.t K ≠ 0
  · -- case (ii)
    obtain ⟨K, hKI, hOK, hK0⟩ := h2
    have hK : (Kᶜ).card = 3 := by by_contra h; exact hK0 (t3 K h)
    have hodd : Odd (Kᶜ ∩ Iᶜ).card := by by_contra h; exact hK0 (pK K hK h)
    obtain ⟨cI, cK, hd, -⟩ := two_sets I K hI hK hKI hodd
    obtain ⟨qH, q2, q4, -, qK⟩ := C.o6_par hK hOK
    have tz : ∀ L, L ≠ I ∧ L ≠ K → D.t L = 0 := by
      rintro L ⟨h1, h2⟩
      by_contra h0
      have hL3 : (Lᶜ).card = 3 := by by_contra h; exact h0 (t3 L h)
      have o1 : Odd (Lᶜ ∩ Iᶜ).card := by by_contra h; exact h0 (pK L hL3 h)
      have o2 : Odd (Lᶜ ∩ Kᶜ).card := by by_contra h; exact h0 (qK L hL3 h)
      rcases third_set I cI K cK hd L hL3 o1 o2 with h | h
      exacts [h1 h, h2 h]
    have T : ∑ L, D.t L = D.t I + D.t K := Fintype.sum_eq_add I K hKI.symm tz
    rw [T] at E
    have s : SysC I K D.f D.H D.F D.src D.Λ (D.t I) (D.t K) := by
      refine ⟨⟨?_, hA⟩, C.projf I hO, pH, p2, p4, C.projf K hOK, qH, q2, q4⟩
      convert E using 1
      funext x y
      have S : ∑ L, (if x ∈ L then D.t L else 0) = (if x ∈ I then D.t I else 0) + (if x ∈ K then D.t K else 0) :=
        Fintype.sum_eq_add I K hKI.symm (fun L hL => by rw [tz L hL, ite_self])
      rw [S]
    obtain ⟨g, hg, g1, g2⟩ := exists_adapted cI cK hd
    exact (s.rotate (orth_of_bij hg) (I' := {3, 4}) (K' := {0, 1}) (adapted_block g1) (adapted_block g2)).false hL
  · -- case (i)
    push Not at h2
    set t' : Finset (Fin 5) → ℝ := fun K => if K = I then 0 else D.t K with ht'
    have nz : ∀ K, t' K ≠ 0 → K ≠ I ∧ D.t K ≠ 0 ∧ (Kᶜ).card = 3 ∧ (Kᶜ ∩ Iᶜ).card = 1 := by
      intro K h
      have h1 : K ≠ I := fun e => h (if_pos e)
      have h0 : D.t K ≠ 0 := by rw [ht'] at h; simpa only [if_neg h1] using h
      have h3 : (Kᶜ).card = 3 := by by_contra h; exact h0 (t3 K h)
      have ho : Odd (Kᶜ ∩ Iᶜ).card := by by_contra h; exact h0 (pK K h3 h)
      exact ⟨h1, h0, h3, (two_sets I K hI h3 h1 ho).2.2.2⟩
    have t'K : ∀ K, K ≠ I → t' K = D.t K := fun K h => if_neg h
    have sp : ∀ φ : Finset (Fin 5) → ℝ, ∑ K, φ K * D.t K = φ I * D.t I + ∑ K, φ K * t' K := by
      intro φ
      have : ∀ K, φ K * D.t K = (if K = I then φ I * D.t I else 0) + φ K * t' K := by
        intro K
        by_cases h : K = I
        · rw [if_pos h, h, show t' I = 0 from if_pos rfl]; ring
        · rw [if_neg h, t'K K h]; ring
      rw [sum_congr rfl fun K _ => this K, sum_add_distrib, sum_ite_eq']; simp
    have T : ∑ K, D.t K = D.t I + ∑ K, t' K := by simpa using sp fun _ => 1
    rw [T] at E
    have B : E6 D.f D.H D.F (fun x y => (if x = y then (if x ∈ I then D.t I else 0) else 0)
        + ∑ K, t' K * ((if x = y then 1 else 0) - cip (perpVol K 3) (perpVol K 3) x y)) D.src D.Λ
        (D.t I + ∑ K, t' K) := by
      refine ⟨?_, hA⟩
      convert E using 1
      funext x y
      have k : ∀ K, t' K * ((if x = y then 1 else 0) - cip (perpVol K 3) (perpVol K 3) x y)
          = if x = y then (if x ∈ K then 1 else 0) * t' K else 0 := by
        intro K
        by_cases h : t' K = 0
        · rw [h]; simp
        · rw [Torus.cip_pv (nz K h).2.2.1]
          by_cases hxy : x = y
          · by_cases hx : x ∈ K
            · simp [hxy, hxy ▸ hx]
            · simp [hxy, hxy ▸ hx]
          · simp [hxy]
      rw [sum_congr rfl fun K _ => k K]
      by_cases hxy : x = y
      · simp only [if_pos hxy]
        have := sp fun K => if x ∈ K then 1 else 0
        simp only [ite_mul, one_mul, zero_mul] at this ⊢
        exact this.symm
      · simp only [if_neg hxy]; simp
    have s : SysA I D.f D.H D.F D.src D.Λ (D.t I) t' (fun K => perpVol K 3) (perpVol I 3) := by
      refine ⟨B, C.projf I hO, pH, p2, p4, fun K => ?_, fun K => perpVol_alt K 3, fun K h u hu => ?_,
        fun K h => Torus.nsq_pv (nz K h).2.2.1, perpVol_alt I 3, fun u hu => ?_, ?_⟩
      · by_cases h : t' K = 0
        · exact h.le
        · obtain ⟨h1, h0, -, -⟩ := nz K h
          rw [t'K K h1]
          exact C.dbrane K fun h' => h0 (h2 K h1 h')
      · exact pv_legs (nz K h).2.2.1 (by rw [(nz K h).2.2.2]; exact hu)
      · exact pv_legs hI (by rw [inter_self, hI]; exact hu)
      · rcases hc with hcl | ⟨K₁, K₂, h12⟩
        · refine fun K => ⟨0, fun u => ?_⟩
          rw [zero_mul]
          by_cases h : t' K = 0
          · rw [h, zero_mul]
          · have : dext D.f (perpVol K 3) u = 0 := hcl K 2 (nz K h).2.2.1 (nz K h).2.1 u
            rw [this, mul_zero]
        · intro K
          by_cases h : t' K = 0
          · exact ⟨0, fun u => by rw [h, zero_mul, zero_mul]⟩
          obtain ⟨h1, h0, h3, -⟩ := nz K h
          have tz : ∀ L, L ≠ I ∧ L ≠ K → D.t L = 0 := by
            rintro L ⟨l1, l2⟩
            by_contra hL0
            have hL3 : (Lᶜ).card = 3 := by by_contra h; exact hL0 (t3 L h)
            rcases h12 I hI hpos.ne' with a | a <;> rcases h12 K h3 h0 with b | b <;>
              rcases h12 L hL3 hL0 with c | c <;>
              first
              | exact h1 (b.trans a.symm) | exact l1 (c.trans a.symm) | exact l2 (c.trans b.symm)
          have J : D.src 3 = fun u => (D.ε I * D.t I) * perpVol I 3 u + (D.ε K * D.t K) * perpVol K 3 u := by
            funext u
            exact Fintype.sum_eq_add I K h1.symm (fun L hL => by rw [tz L hL]; ring)
          refine ⟨-(D.ε K * D.ε I * D.t I), fun u => ?_⟩
          have e : u = ![u 0, u 1, u 2, u 3] := by funext i; fin_cases i <;> rfl
          have q : dext D.f (D.src 3) u = 0 := by rw [e]; exact B.dJ3 _ _ _ _
          have q' : dext D.f (D.src 3) u = (D.ε I * D.t I) * dext D.f (perpVol I 3) u
              + (D.ε K * D.t K) * dext D.f (perpVol K 3) u := by
            rw [J]; exact dext_lin D.f (perpVol I 3) (perpVol K 3) _ _ u
          rw [t'K K h1]
          show D.t K * dext D.f (perpVol K 3) u = _
          linear_combination D.ε K * (q'.symm.trans q) - D.t K * dext D.f (perpVol K 3) u * C.sign K
    -- a frame with the planes along `e_3, e_4`
    have cI : I.card = 2 := by clear * - hI; revert I; decide
    obtain ⟨K, hKs, cK⟩ := exists_subset_card_eq (show 2 ≤ (Iᶜ).card by omega)
    have hd : Disjoint I K := disjoint_left.2 fun x hx hK => mem_compl.1 (hKs hK) hx
    obtain ⟨g, hg, g1, -⟩ := exists_adapted cI cK hd
    exact (s.rotate (orth_of_bij hg) (I' := {3, 4}) (adapted_block g1)).false hL

end Config

/-- **Theorem 4, type IIA.** Type II supergravity on a five-dimensional group manifold with constant fluxes and
smeared sources: no solution with `d = 5`, `Λ > 0` and even fluxes, if (b) the current of each contributing
source set is closed, or (a) at most two sets of 6-branes contribute. Sets of all other dimensions are allowed
in the hypotheses. -/
theorem no_deSitter_d5_IIA {D : Config 5} (hD : D.IsSolution) (hA : ∀ q, Odd q → D.F q = 0)
    (hc : D.Closed ∨ ∃ K₁ K₂, ∀ K, (Kᶜ).card = 3 → D.t K ≠ 0 → K = K₁ ∨ K = K₂) : ¬ 0 < D.Λ :=
  hD.five_iia hA hc

end QGdS
#print axioms QGdS.no_deSitter_d5_IIA
