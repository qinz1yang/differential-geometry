module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.StaticRegisterChainSlimCornerDescent
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCornerRankPrim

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

abbrev rows3At (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr)) :
    CutRows (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut :=
  (S.stagesAtZ B hT hεr A).rows
    (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr) (S.slimExitAt3 B hT hεr A hK))
    (S.edgeExitAtZ B hT hNb hcw hεr A Htail)
    (S.finalExitAtZ B hT hNb hcw hεr A Htail
      (S.cut_M₃_eq_circleRegion B hT hεr A (S.zeroDomainExit hεr) hNb hcw))

theorem closed_rows_gate_prim3 (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))
    (faces : JunctionFaceExitWithCharts (S.stagesAtZ B hT hεr A)
      (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr)
        (S.slimExitAt3 B hT hεr A hK))
      (S.edgeExitAtZ B hT hNb hcw hεr A Htail)
      (S.finalExitAtZ B hT hNb hcw hεr A Htail
        (S.cut_M₃_eq_circleRegion B hT hεr A (S.zeroDomainExit hεr) hNb hcw)))
    (rims : JunctionRimFacts (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut
      (S.rows3At B hT hεr A hK hNb hcw Htail))
    (hprim : ∀ e : (S.rows3At B hT hεr A hK hNb hcw Htail).edge.EdgeEnd,
      ∃ (b : (S.rows3At B hT hεr A hK hNb hcw Htail).edge.Base → ℝ)
        (U : TopologicalSpace.Opens (S.rows3At B hT hεr A hK hNb hcw Htail).edge.Base),
        e.1 ∈ U ∧ ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e.1 ≠ 0 ∧
        (S.rows3At B hT hεr A hK hNb hcw Htail).edge.cbase ∩ U =
          {c | c ∈ U ∧ 0 ≤ b c} ∧
        ∃ N' : Set W.Carrier, IsOpen N' ∧
          (S.rows3At B hT hεr A hK hNb hcw Htail).edge.rim e.1 ⊆ N' ∧ ∀ x ∈ N',
          ∃ hx : x ∈ (S.rows3At B hT hεr A hK hNb hcw Htail).edge.source,
            (S.rows3At B hT hεr A hK hNb hcw Htail).slimPieces.residualFn
              (faces.facts.horizontal e) x =
              b ((S.rows3At B hT hεr A hK hNb hcw Htail).edge.proj ⟨x, hx⟩)) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B hT hεr) Rw ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) :=
  S.closed_rows_of_slim_corner_descent B hT hεr A hK hNb hcw Htail faces rims fun e => by
    obtain ⟨b, U, heU, hb, hbreg, hCU, hN⟩ := hprim e
    exact CutRows.cornerRankDescended_of_prim
      (S.zero_piece_boundary_slim_relInt B hT hεr A (S.zeroDomainExit hεr)) e
      (S.cornerDescentAtSlimExit B hT hεr A hK _ _ _ rfl faces.facts rims e) b U heU hb hbreg hCU hN

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
