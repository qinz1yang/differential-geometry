module

public import DifferentialGeometry.Topology.Manifold.ClosedSolidTorusOrientation
public import DifferentialGeometry.Topology.Manifold.BoundaryCircleFlow
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DiskOrientedIsotopy
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DiskBundleTorus

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance diskChartsEdgeTorus : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothEdgeTorus : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

theorem exists_solidTorus_of_edgeCirclePiece {W : CompactCarrier.{u}} (P : EdgeCirclePiece W) :
    Nonempty (solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, 𝓡∂ 3⟯
      P.piece.Piece) := by
  obtain ⟨Φ, hΦ, hΦ0, hΦadd, hΦp⟩ := DifferentialGeometry.Topology.Manifold.exists_circleLiftFlow_of_boundary_submersion P.proj
    P.proj_smooth P.proj_submersion P.boundary_submersion
  let o : ManifoldOrientation (𝓡∂ 2) (ClosedCell 2) 2 :=
    DifferentialGeometry.Topology.Manifold.closedDiskPositiveOrientation
  obtain ⟨μ, hμ, hμo⟩ := exists_monodromy_preservesOrientation P.piece.pullbackOrientation P.proj
    P.proj_smooth Φ hΦ hΦ0 hΦadd hΦp P.fibre P.fibre_embedding P.fibre_range o
  obtain ⟨K, hK, hKi, ε, hε, hlo, hhi⟩ :=
    exists_diskIsotopy_from_refl_of_preservesOrientation o μ.symm
      (Diffeomorph.preservesOrientation_symm hμo)
  refine nonempty_solidTorus_diffeomorph_of_liftFlow P.proj P.proj_smooth Φ hΦ hΦadd hΦp P.fibre
    P.fibre_embedding P.fibre_range K hK hKi hε hlo (fun t x ht => ?_)
  rw [hhi t x ht, ← hμ, Diffeomorph.apply_symm_apply]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
