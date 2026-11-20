module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimFixedKappaCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RankOneTerminalBounded

public section

open DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature.DimensionThree

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

section FixedKappa

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  terminalTrichotomyInhabited terminalTrichotomyLocallyPathConnected
  terminalTrichotomySemilocallySimplyConnected

theorem exists_fixed_kappa_compactness
    (X : PointedFlowSeq.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel))
    (hD : X.D = ancientTimeInterval) {κ : ℝ}
    (hsource : ∀ i, KLim (I := Topology.Manifold.ThreeSpaceModel) κ (X.term i))
    (hbase : ∀ i, PointedFlowScalarAtBase (I := Topology.Manifold.ThreeSpaceModel) (X.term i) 1) :
    ∃ (L : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := Topology.Manifold.ThreeSpaceModel) X (L.atTime (I := Topology.Manifold.ThreeSpaceModel) 0) phi,
        KLim (I := Topology.Manifold.ThreeSpaceModel) κ L ∧ PointedFlowScalarAtBase (I := Topology.Manifold.ThreeSpaceModel) L 1 ∧
        (∀ t : ℝ, t ≤ 0 →
          ∃ C : MetricConvergenceData (I := Topology.Manifold.ThreeSpaceModel) (Phi.atTime (L := L) t),
            ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData
              (I := Topology.Manifold.ThreeSpaceModel) (Phi.atTime (L := L) t) k) ∧
        (∀ a b : ℝ, a ≤ b → b ≤ 0 → ∀ K : Set L.M, IsCompact K →
          ∀ order : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
            Nonempty (Geometry.Metric.Comparison.MetricComparisonOn
              (fun t => L.S.base.metric t) (fun t => (X.term (phi i)).S.base.metric t)
              (Phi.map i) K (Icc a b) order ε)) ∧
        IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) κ L := by
  obtain ⟨L, phi, hphi, Phi, hKL, hbaseL, hconv, hcmp, himp⟩ :=
    exists_fixed_kappa_compactness_of_rankOne X hD hsource hbase
  refine ⟨L, phi, hphi, Phi, hKL, hbaseL, hconv, hcmp, himp ?_⟩
  intro P
  exact hKL.rankOne_terminal_scalar_bddAbove finrank_euclideanSpace_fin P

end FixedKappa

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
