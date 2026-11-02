import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimThreeBounded
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PreliminaryCompactness
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Geometry.Neck.ModelWitness

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

attribute [local instance] terminalTrichotomyInhabited
  terminalTrichotomyLocallyPathConnected
  terminalTrichotomySemilocallySimplyConnected

private local instance fixedKappaCompactnessC1 {D : RealTimeInterval}
    (F : PointedFlowData.{u, 0, 0} (I := ThreeSpaceModel) D) : IsManifold ThreeSpaceModel 1 F.M :=
  IsManifold.of_le (I := ThreeSpaceModel) (M := F.M) (n := ∞) (by decide)

theorem exists_fixed_kappa_compactness_of_rankOne
    (X : PointedFlowSeq.{u, 0, 0} (I := ThreeSpaceModel))
    (hD : X.D = ancientTimeInterval) {κ : ℝ}
    (hsource : ∀ i, KLim (I := ThreeSpaceModel) κ (X.term i))
    (hbase : ∀ i, PointedFlowScalarAtBase (I := ThreeSpaceModel) (X.term i) 1) :
    ∃ (L : PointedFlowData.{u, 0, 0} (I := ThreeSpaceModel) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := ThreeSpaceModel) X (L.atTime (I := ThreeSpaceModel) 0) phi,
        KLim (I := ThreeSpaceModel) κ L ∧ PointedFlowScalarAtBase (I := ThreeSpaceModel) L 1 ∧
        (∀ t : ℝ, t ≤ 0 →
          ∃ C : MetricConvergenceData (I := ThreeSpaceModel) (Phi.atTime (L := L) t),
            ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData
              (I := ThreeSpaceModel) (Phi.atTime (L := L) t) k) ∧
        (∀ a b : ℝ, a ≤ b → b ≤ 0 → ∀ K : Set L.M, IsCompact K →
          ∀ order : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
            Nonempty (MetricComparisonOn
              (fun t => L.S.base.metric t) (fun t => (X.term (phi i)).S.base.metric t)
              (Phi.map i) K (Icc a b) order ε)) ∧
        ((∀ _P : TerminalSurfaceProduct (I := ThreeSpaceModel) (L.S.base.metric 0),
            BddAbove (Set.range (L.S.scalar 0))) →
          IsAncientKappaSolution (I := ThreeSpaceModel) κ L) := by
  obtain ⟨L, phi, hphi, Phi, hL, hbaseL, hcanonical, hmixed⟩ :=
    exists_preliminary_klim_compactness X hD hsource hbase
  refine ⟨L, phi, hphi, Phi, hL, hbaseL, hcanonical, hmixed, fun hrankOne => ?_⟩
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  exact hL.isAncientKappaSolution_of_rankOne L hdim hrankOne

theorem klim_pointedLimit_noncompact {X : PointedFlowSeq.{u, 0, 0} (I := ThreeSpaceModel)}
    {L : PointedFlowData.{u, 0, 0} (I := ThreeSpaceModel) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := ThreeSpaceModel) X (L.atTime (I := ThreeSpaceModel) 0) phi)
    (hconnected : ∀ i : ℕ, ConnectedSpace (X.term i).M)
    (hnoncompact : ∀ i : ℕ, NoncompactSpace (X.term i).M) :
    NoncompactSpace L.M :=
  pointedLimit_noncompact_of_connected_noncompact_sources
    (Phi.atTime (L := L) 0) (fun k => hconnected (phi k)) (fun k => hnoncompact (phi k))

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
