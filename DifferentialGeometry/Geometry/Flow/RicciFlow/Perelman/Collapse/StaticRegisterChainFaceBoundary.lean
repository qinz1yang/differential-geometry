module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.StaticRegisterChainFacesCore

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (hK : 5 ≤ K)

theorem frontier_M₂ :
    frontier (S.stagesAtZ B hT hεr A).cut.M₂ =
      (S.slimPieces3 B hT hεr A hK).residualBoundary := by
  have hHomeo : IsHomeomorph (M.ψ : M.X → W.Carrier) :=
    ⟨M.ψ.continuous, M.ψ.toHomeomorph.isOpenMap, EquivLike.bijective M.ψ⟩
  rw [S.cut_M₂_eq_image B hT hεr A (S.zeroDomainExit hεr),
    ← IsHomeomorph.image_frontier (f := (M.ψ : M.X → W.Carrier)) hHomeo _,
    (S.M₂_frontier_facts B hT hεr).1, image_union]
  ext z
  constructor
  · rintro (⟨x, ⟨hxM, hxS⟩, rfl⟩ | ⟨x, ⟨hxS, hxM⟩, rfl⟩)
    · obtain ⟨F, -, hF⟩ := S.zeroPart_fwd B hT hεr A hK hxM hxS
      exact mem_iUnion.2 ⟨F, hF⟩
    · obtain ⟨en, hen⟩ := S.newPart_fwd B hT hεr A hK hxS hxM
      exact mem_iUnion.2 ⟨Sum.inr en, hen⟩
  · intro hz
    obtain ⟨F, hF⟩ := mem_iUnion.1 hz
    obtain ⟨x, rfl⟩ := M.ψ.toEquiv.surjective z
    rcases F with F | en
    · obtain ⟨hxM, hxS⟩ := S.zeroPart_bwd B hT hεr A hK F hF
      exact Or.inl ⟨x, ⟨hxM, hxS⟩, rfl⟩
    · obtain ⟨hxS, hxM⟩ := S.newPart_bwd B hT hεr A hK en hF
      exact Or.inr ⟨x, ⟨hxS, hxM⟩, rfl⟩

theorem slim_M₂ :
    (S.stagesAtZ B hT hεr A).cut.slimSet ∩ (S.stagesAtZ B hT hεr A).cut.M₂ =
      ⋃ e : (S.slimPieces3 B hT hεr A hK).NewEnd,
        (S.slimPieces3 B hT hεr A hK).endSet e.1 := by
  rw [S.cut_slimSet_eq_image B hT hεr A (S.zeroDomainExit hεr),
    S.cut_M₂_eq_image B hT hεr A (S.zeroDomainExit hεr),
    ← image_inter (f := (M.ψ : M.X → W.Carrier)) M.ψ.injective,
    (S.goodCut B hT hεr).slimSet_eq, (S.M₂_frontier_facts B hT hεr).2]
  ext z
  constructor
  · rintro ⟨x, ⟨hxS, hxM⟩, rfl⟩
    obtain ⟨en, hen⟩ := S.newPart_fwd B hT hεr A hK hxS hxM
    exact mem_iUnion.2 ⟨en, hen⟩
  · intro hz
    obtain ⟨en, hen⟩ := mem_iUnion.1 hz
    obtain ⟨x, rfl⟩ := M.ψ.toEquiv.surjective z
    obtain ⟨hxS, hxM⟩ := S.newPart_bwd B hT hεr A hK en hen
    exact ⟨x, ⟨hxS, hxM⟩, rfl⟩

theorem slimEnd_subset_M₂ (e : (S.slimPieces3 B hT hεr A hK).NewEnd) :
    (S.slimPieces3 B hT hεr A hK).endSet e.1 ⊆ (S.stagesAtZ B hT hεr A).cut.M₂ := by
  intro z hz
  have h : z ∈ (S.stagesAtZ B hT hεr A).cut.slimSet ∩
      (S.stagesAtZ B hT hεr A).cut.M₂ := by
    rw [S.slim_M₂ B hT hεr A hK]
    exact mem_iUnion.2 ⟨e, hz⟩
  exact h.2

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
