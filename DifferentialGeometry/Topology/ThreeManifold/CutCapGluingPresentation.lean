module

public import DifferentialGeometry.Topology.ThreeManifold.CutCapNoTubeReduction

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

def cutComponentGluing : Prop :=
  ∀ (C : ConnectedComponents M.Carrier), E.cutIndices C ≠ ∅ →
    ∀ (L : List (ConnectedClosedOrientedManifold.{u} 3)), E.CompleteEnumeration C L →
      ∃ K : List (ConnectedClosedOrientedManifold.{u} 3),
        (∀ F ∈ K, isSphereTwoTimesCircleFactor F) ∧
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (M.component C).toClosedOrientedManifold
          (finiteConnectedSum (L ++ K)).toClosedOrientedManifold)

def cutCapSummandCountDetermined : Prop :=
  ∀ (C : ConnectedComponents M.Carrier)
    (L K : List (ConnectedClosedOrientedManifold.{u} 3)),
    E.CompleteEnumeration C L →
    (∀ F ∈ K, isSphereTwoTimesCircleFactor F) →
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (L ++ K)).toClosedOrientedManifold) →
    K.length = (E.cutIndices C).card + 1 - L.length

theorem cutComponentGluing_of_cutComponentRealization (h : E.cutComponentRealization) :
    E.cutComponentGluing := by
  intro C hC L hL
  obtain ⟨K, -, hKfac, hdiff⟩ := h C hC L hL
  exact ⟨K, hKfac, hdiff⟩

theorem cutComponentRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
    (hglue : E.cutComponentGluing) (hcount : E.cutCapSummandCountDetermined) :
    E.cutComponentRealization := by
  intro C hC L hL
  obtain ⟨K, hKfac, hdiff⟩ := hglue C hC L hL
  exact ⟨K, hcount C L K hL hKfac hdiff, hKfac, hdiff⟩

theorem componentConnectedSumDecomposition_of_noTubeRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
    (hr : E.NoTubeRealization) (hglue : E.cutComponentGluing)
    (hcount : E.cutCapSummandCountDetermined) :
    E.componentConnectedSumDecomposition :=
  E.componentConnectedSumDecomposition_iff_noTubeRealization_and_cutComponentRealization.mpr
    ⟨hr, E.cutComponentRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
      hglue hcount⟩

theorem incidenceCycleRank_add_length_of_completeEnumeration
    {C : ConnectedComponents M.Carrier}
    {L : List (ConnectedClosedOrientedManifold.{u} 3)} (hL : E.CompleteEnumeration C L) :
    E.incidenceCycleRank C + L.length = (E.cutIndices C).card + 1 := by
  rw [← E.ncard_associatedFactors_eq_length hL]
  exact E.incidenceCycleRank_add_ncard_associatedFactors C

end SphericalCutCapTransition

namespace FiniteCutCapTrace

variable (T : FiniteCutCapTrace.{u})

theorem componentConnectedSumDecomposition_of_noTubeRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
    (hr : ∀ i : Fin T.eventCount, (T.transition i).NoTubeRealization)
    (hglue : ∀ i : Fin T.eventCount, (T.transition i).cutComponentGluing)
    (hcount : ∀ i : Fin T.eventCount, (T.transition i).cutCapSummandCountDetermined) :
    ∀ i : Fin T.eventCount, (T.transition i).componentConnectedSumDecomposition :=
  fun i => (T.transition i).componentConnectedSumDecomposition_of_noTubeRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
    (hr i) (hglue i) (hcount i)

end FiniteCutCapTrace

end DifferentialGeometry.Topology

end

section CutCapIndexCoverage

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem cutIndices_ne_empty_iff_exists_tube_mem_componentSet
    (C : ConnectedComponents M.Carrier) :
    E.cutIndices C ≠ ∅ ↔
      ∃ a : E.tubes.Index,
        ∃ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Icc (-2 : ℝ) 2,
          E.tubes.tube a z ∈ ClosedOrientedManifold.componentSet M C := by
  rw [← Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (E.mem_cutIndices_iff_exists_tube_mem_componentSet C a).mp ha⟩
  · rintro ⟨a, z, hz⟩
    exact ⟨a, (E.mem_cutIndices_iff_exists_tube_mem_componentSet C a).mpr ⟨z, hz⟩⟩

theorem forall_cutIndices_ne_empty_iff_forall_exists_tube_mem_componentSet :
    (∀ C : ConnectedComponents M.Carrier, E.cutIndices C ≠ ∅) ↔
      ∀ C : ConnectedComponents M.Carrier,
        ∃ a : E.tubes.Index,
          ∃ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Icc (-2 : ℝ) 2,
            E.tubes.tube a z ∈ ClosedOrientedManifold.componentSet M C :=
  forall_congr' fun C => E.cutIndices_ne_empty_iff_exists_tube_mem_componentSet C

theorem not_isEmpty_index_of_forall_cutIndices_ne_empty
    (h : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C ≠ ∅) :
    Nonempty E.tubes.Index := by
  obtain ⟨x⟩ := E.source_nonempty
  obtain ⟨a, -⟩ := Finset.nonempty_iff_ne_empty.mpr (h (ConnectedComponents.mk x))
  exact ⟨a⟩

theorem ncard_associatedFactors_eq_one_of_cutIndices_eq_empty
    (C : ConnectedComponents M.Carrier) (hC : E.cutIndices C = ∅) :
    (E.associatedFactors C).ncard = 1 := by
  obtain ⟨b, hb⟩ := SimpleGraph.exists_nat_add_card_eq_card_add_one_of_ends (E.cutEnds C)
    (by simpa [cutIncidenceGraph] using E.cutIncidenceGraph_connected C)
  have hcard : (E.cutIndices C).card = 0 := by rw [hC]; simp
  have hb' : b + (E.associatedFactors C).ncard = 1 := by
    rw [Nat.card_coe_set_eq, Fintype.card_coe, hcard] at hb
    simpa using hb
  have hpos : 0 < (E.associatedFactors C).ncard :=
    (Set.ncard_pos (E.associatedFactors_finite C)).mpr (E.associatedFactors_nonempty C)
  omega

theorem cutIndices_ne_empty_of_two_le_ncard_associatedFactors
    (C : ConnectedComponents M.Carrier) (h : 2 ≤ (E.associatedFactors C).ncard) :
    E.cutIndices C ≠ ∅ :=
  fun hC => absurd (E.ncard_associatedFactors_eq_one_of_cutIndices_eq_empty C hC) (by omega)

theorem componentConnectedSumDecomposition_of_forall_cutIndices_ne_empty
    (h : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C ≠ ∅)
    (hglue : E.cutComponentGluing) (hcount : E.cutCapSummandCountDetermined) :
    E.componentConnectedSumDecomposition :=
  (E.componentConnectedSumDecomposition_iff_cutComponentRealization_of_cutIndices_ne_empty h).mpr
    (E.cutComponentRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined hglue hcount)

end SphericalCutCapTransition

end DifferentialGeometry.Topology

end
end CutCapIndexCoverage
