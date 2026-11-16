module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.SlimExitChoice
public import DifferentialGeometry.Geometry.Collapse.SlimEndFunctionFibre
public import DifferentialGeometry.Geometry.Collapse.SlimEndCoordinates

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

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

theorem slimEnd_coord
    (en : (slimPiecesOfExits (S.slimExitAt2 B hT hεr A hK).exit
      (S.slimExitAt2 B hT hεr A hK).disjoint).NewEnd) :
    ∃ (Ne : Set S.blockSpace) (e : S.blockSpace → ℝ), IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
      (∀ y ∈ ((slimPiecesOfExits (S.slimExitAt2 B hT hεr A hK).exit
          (S.slimExitAt2 B hT hεr A hK).disjoint).residualNear (.inr en) : Set W.Carrier),
        S.chain.slimMap (M.ψ.symm y) ∈ Ne) ∧
      ∀ y ∈ ((slimPiecesOfExits (S.slimExitAt2 B hT hεr A hK).exit
          (S.slimExitAt2 B hT hεr A hK).disjoint).residualNear (.inr en) : Set W.Carrier),
        (slimPiecesOfExits (S.slimExitAt2 B hT hεr A hK).exit
          (S.slimExitAt2 B hT hεr A hK).disjoint).residualFn (.inr en) y =
          e (S.chain.slimMap (M.ψ.symm y)) := by
  obtain ⟨harc, hloop⟩ := S.slimExitOf2_rel2 B hT hεr (S.zeroDomainExit hεr)
    (S.stagesAtZ B hT hεr A) hK
  have hcov := exit_cover_of_rel (S.chain.slimD₃ hεr) (S.stagesAtZ B hT hεr A).comp
    (S.slimExitAt2 B hT hεr A hK) _ _ harc hloop en.1.1.1
  refine slimPieceExit_endCoord (fun y => S.chain.slimMap (M.ψ.symm y))
    ((S.slimExitAt2 B hT hεr A hK).exit en.1.1.1) ?_ en.1.1.2 en.1.2 en.2
  rcases hcov with ⟨k, ⟨a, ha, -, -, hend⟩ | ⟨a, ha, -, -, hend⟩⟩ |
    ⟨j, ⟨l, hl, -⟩ | ⟨l, hl, -⟩⟩
  exacts [Or.inl ⟨a, ha, hend⟩, Or.inr (Or.inl ⟨a, ha, hend⟩),
    Or.inr (Or.inr (Or.inl ⟨l, hl⟩)), Or.inr (Or.inr (Or.inr ⟨l, hl⟩))]

theorem slimEnd_fibreConst
    (en : (slimPiecesOfExits (S.slimExitAt2 B hT hεr A hK).exit
      (S.slimExitAt2 B hT hεr A hK).disjoint).NewEnd) {y y' : W.Carrier}
    (hy : y ∈ ((slimPiecesOfExits (S.slimExitAt2 B hT hεr A hK).exit
      (S.slimExitAt2 B hT hεr A hK).disjoint).residualNear (.inr en) : Set W.Carrier))
    (hy' : y' ∈ ((slimPiecesOfExits (S.slimExitAt2 B hT hεr A hK).exit
      (S.slimExitAt2 B hT hεr A hK).disjoint).residualNear (.inr en) : Set W.Carrier))
    (hE : S.chain.toChain.E (M.ψ.symm y) = S.chain.toChain.E (M.ψ.symm y')) :
    (slimPiecesOfExits (S.slimExitAt2 B hT hεr A hK).exit
      (S.slimExitAt2 B hT hεr A hK).disjoint).residualFn (.inr en) y =
    (slimPiecesOfExits (S.slimExitAt2 B hT hεr A hK).exit
      (S.slimExitAt2 B hT hεr A hK).disjoint).residualFn (.inr en) y' := by
  obtain ⟨Ne, e, -, -, -, hfe⟩ := S.slimEnd_coord B hT hεr A hK en
  refine endFn_fibreConst_of_coord (f := fun y => S.chain.slimMap (M.ψ.symm y))
    hfe hy hy' ?_
  unfold StageChainWithPlanes.slimMap
  rw [hE]

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
