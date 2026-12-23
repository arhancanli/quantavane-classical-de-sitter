import QGdSA5E

/-! # Theorem 4 (`d = 5`), both types in one statement, and non-vacuity for O6-planes -/

namespace QGdS
open Finset

/-- Hypothesis (a) of Theorem 4, in a weaker form than the source configurations of the tables: at most two sets
of 6-branes and at most one set of 7-branes contribute (`#Kᶜ = 9 - p_K`). Sets of all other dimensions are free. -/
def Config.FewSets (D : Config 5) : Prop :=
  (∃ K₁ K₂, ∀ K, (Kᶜ).card = 3 → D.t K ≠ 0 → K = K₁ ∨ K = K₂) ∧
    ∀ I J, (Iᶜ).card = 2 → (Jᶜ).card = 2 → D.t I ≠ 0 → D.t J ≠ 0 → I = J

/-- **Theorem 4.** Type II supergravity on a five-dimensional group manifold with constant fluxes and orthogonal
smeared sources: there is no solution with `d = 5` and `Λ > 0` if (b) the current of each contributing source set
is closed, or (a) at most two sets of 6-branes and at most one set of 7-branes contribute. -/
theorem no_deSitter_d5 {D : Config 5} (hD : D.IsSolution) (hc : D.Closed ∨ D.FewSets) : ¬ 0 < D.Λ := by
  rcases hD.type with hA | hB
  · exact no_deSitter_d5_IIA hD hA (hc.imp_right fun h => h.1)
  · exact no_deSitter_d5_IIB hD.toCore hB (hc.imp_right fun h => h.2)

/-- The hypotheses are not contradictory: a solution with `d = 5`, `Λ = 0`, O6-planes and non-zero `H`, that
satisfies (a). -/
theorem minkowski_O6_d5 : ∃ D : Config 5, D.IsSolution ∧ D.O {3, 4} ∧ D.t {3, 4} = 1 ∧ D.FewSets ∧
    D.H ≠ 0 ∧ D.Λ = 0 := by
  obtain ⟨D, h1, h2, h3, h4, h5, -, h6⟩ :=
    exists_minkowski_torus ({3, 4} : Finset (Fin 5)) (by decide) (by decide)
  refine ⟨D, h1, h2, h3, ⟨⟨{3, 4}, {3, 4}, fun K _ hK => Or.inl (by_contra fun h => hK (h4 K h))⟩,
    fun I J hI _ hI0 _ => absurd (h4 I (by rintro rfl; revert hI; decide)) hI0⟩, fun h => ?_, h6⟩
  rw [h, nsq_zero] at h5
  exact zero_ne_one h5

end QGdS
#print axioms QGdS.no_deSitter_d5
#print axioms QGdS.minkowski_O6_d5
