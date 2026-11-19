module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.ClosedRowsOfSlimExitAt3
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.StaticRegisterChainLocalFacesHorizontal

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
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
  (edge : EdgeCutExitWithCharts (S.stagesAtZ B hT hεr A))
  (final : CircleCutExitWithCharts (S.stagesAtZ B hT hεr A))

def cornerDescentAtSlimExit
    (Rw : CutRows (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut)
    (hRw : Rw = (S.stagesAtZ B hT hεr A).rows
      (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final)
    (F : JunctionFaceFacts (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut Rw)
    (G : JunctionRimFacts (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut Rw)
    (e : Rw.edge.EdgeEnd) : CornerDescent F G e :=
  let hN := exists_cornerPatch F G e
  cornerDescentOfFibreConst F G e hN.choose hN.choose_spec.1 hN.choose_spec.2
    (fun x y hx hxy => S.cornerT_const_on_fibre B hT hεr A (S.zeroDomainExit hεr) Rw x y
      (hN.choose_spec.2 x hx).1 (hN.choose_spec.2 y (by rw [hxy]; exact hx)).1 hxy)
    (fun x y hx hxy => by
      subst hRw
      exact S.hconstH_atExit3 B hT hεr A hK edge final (F.horizontal e) x y
        (hN.choose_spec.2 x hx).2 (hN.choose_spec.2 y (by rw [hxy]; exact hx)).2 hxy)
    (by
      obtain ⟨_, p, hp, rfl⟩ := Rw.fibre_nonempty (G.rimBase e.1)
      exact ⟨p, hp⟩)

theorem closed_rows_of_slim_corner_descent (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))
    (faces : JunctionFaceExitWithCharts (S.stagesAtZ B hT hεr A)
      (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr)
        (S.slimExitAt3 B hT hεr A hK))
      (S.edgeExitAtZ B hT hNb hcw hεr A Htail)
      (S.finalExitAtZ B hT hNb hcw hεr A Htail
        (S.cut_M₃_eq_circleRegion B hT hεr A (S.zeroDomainExit hεr) hNb hcw)))
    (rims : JunctionRimFacts (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut
      ((S.stagesAtZ B hT hεr A).rows
        (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr)
          (S.slimExitAt3 B hT hεr A hK))
        (S.edgeExitAtZ B hT hNb hcw hεr A Htail)
        (S.finalExitAtZ B hT hNb hcw hεr A Htail
          (S.cut_M₃_eq_circleRegion B hT hεr A (S.zeroDomainExit hεr) hNb hcw))))
    (hrank : ∀ e, ∃ K : CornerRank faces.facts rims e, Nonempty (CornerDescended K)) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B hT hεr) Rw ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) :=
  S.closed_rows_of_slim_exit_three B hT hNb hcw hεr A Htail hK faces rims
    (fun e => S.cornerDescentAtSlimExit B hT hεr A hK _ _ _ rfl faces.facts rims e) hrank

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
