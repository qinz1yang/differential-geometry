module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventRetainedInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

theorem cap_image_or_regularCrossing (hold : E.old = E.transition.trace.retainedCore)
    (q : Q.Carrier) :
    (∃ (b : E.transition.trace.tubes.Boundary) (x : Topology.Manifold.ThreeBall),
        E.transition.trace.presentation (E.transition.trace.capping.cap b x) = Sum.inl q) ∨
      ∃ p : P.Carrier, E.RegularCrossing p q := by
  classical
  by_cases hcap : ∃ (b : E.transition.trace.tubes.Boundary) (x : Topology.Manifold.ThreeBall),
      E.transition.trace.presentation (E.transition.trace.capping.cap b x) = Sum.inl q
  · exact Or.inl hcap
  right
  refine E.exists_regularCrossing_of_mem_interior_oldOutput q ?_
  have : CompactSpace Topology.Manifold.ThreeBall := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let T := E.transition.trace
  let g : Q.Carrier → E.capped.Carrier := fun q' => T.presentation.symm (Sum.inl q')
  have hg : Continuous g := T.presentation.symm.continuous.comp continuous_inl
  let C : Set E.capped.Carrier := ⋃ b : T.tubes.Boundary, range (T.capping.cap b)
  have hC : IsClosed C :=
    isClosed_iUnion_of_finite fun b => (isCompact_range (T.capping.cap b).continuous).isClosed
  have hqV : q ∈ g ⁻¹' Cᶜ := by
    intro hq
    obtain ⟨b, x, hx⟩ := mem_iUnion.1 hq
    exact hcap ⟨b, x, by rw [hx]; exact T.presentation.apply_symm_apply _⟩
  refine mem_interior.2 ⟨g ⁻¹' Cᶜ, ?_, hC.isOpen_compl.preimage hg, hqV⟩
  intro q' hq'
  have hmem : g q' ∈ range T.capping.coreInclusion ∪ C := by
    rw [T.capping.exhaustive]
    exact mem_univ _
  rcases hmem with ⟨c, hc⟩ | hC'
  · have hpres : T.presentation (T.capping.coreInclusion c) = Sum.inl q' := by
      rw [hc]
      exact T.presentation.apply_symm_apply _
    have hcold : c ∈ E.old := by
      rw [hold]
      exact ⟨q', hpres⟩
    refine ⟨⟨c, hcold⟩, ?_⟩
    have h2 := E.oldOutput_eq ⟨c, hcold⟩
    exact (Sum.inl_injective (h2.symm.trans hpres))
  · exact absurd hC' hq'

end MetricCutCapEvent

end DifferentialGeometry.RicciFlow.Surgery.Topology
