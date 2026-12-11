module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.NoncompactLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimThreeBounded
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NormalizedKLimHarnackLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedMixedComparison

public section

section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem exists_preliminary_klim_compactness
    (X : PointedFlowSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel))
    (hD : X.D = DifferentialGeometry.Geometry.Neck.ancientTimeInterval) {κ : ℝ}
    (hsource : ∀ i, KLim (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) κ (X.term i))
    (hbase : ∀ i, PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i) 1) :
    ∃ (L : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0) phi,
        KLim (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) κ L ∧ PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) L 1 ∧
        (∀ t : ℝ, t ≤ 0 →
          ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (Phi.atTime (L := L) t),
            ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
              (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (Phi.atTime (L := L) t) k) ∧
        ∀ a b : ℝ, a ≤ b → b ≤ 0 → ∀ K : Set L.M, IsCompact K →
          ∀ order : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
            Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn
              (fun t => L.S.metric t) (fun t => (X.term (phi i)).S.metric t)
              (Phi.map i) K (Icc a b) order ε) := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  obtain ⟨L, phi, hphi, Phi, hL, hbaseL, hconv⟩ :=
    exists_normalized_klim_canonical_harnack_limit X hD hdim hsource hbase
  have hcanonical (t : ℝ) (ht : t ≤ 0) :=
    hconv t (by rw [hL.carrier_eq]; exact ht)
  refine ⟨L, phi, hphi, Phi, hL, hbaseL, hcanonical, ?_⟩
  intro a b hab hb K hK order ε hε
  exact eventually_pointed_mixed_comparison Phi hsource hbase hL hcanonical
    hab hb K hK order ε hε

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
end

open DifferentialGeometry.Geometry.Curvature.DimensionThree

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

attribute [local instance] terminalTrichotomyInhabited
  terminalTrichotomyLocallyPathConnected
  terminalTrichotomySemilocallySimplyConnected

theorem exists_fixed_kappa_compactness_of_rankOne
    (X : PointedFlowSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel))
    (hD : X.D = DifferentialGeometry.Geometry.Neck.ancientTimeInterval) {κ : ℝ}
    (hsource : ∀ i, KLim (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) κ (X.term i))
    (hbase : ∀ i, PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term i) 1) :
    ∃ (L : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0) phi,
        KLim (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) κ L ∧ PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) L 1 ∧
        (∀ t : ℝ, t ≤ 0 →
          ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (Phi.atTime (L := L) t),
            ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
              (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (Phi.atTime (L := L) t) k) ∧
        (∀ a b : ℝ, a ≤ b → b ≤ 0 → ∀ K : Set L.M, IsCompact K →
          ∀ order : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
            Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn
              (fun t => L.S.metric t) (fun t => (X.term (phi i)).S.metric t)
              (Phi.map i) K (Icc a b) order ε)) ∧
        ((∀ _P : TerminalSurfaceProduct (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (L.S.metric 0),
            BddAbove (Set.range (L.S.scalar 0))) →
          IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) κ L) := by
  obtain ⟨L, phi, hphi, Phi, hL, hbaseL, hcanonical, hmixed⟩ :=
    exists_preliminary_klim_compactness X hD hsource hbase
  refine ⟨L, phi, hphi, Phi, hL, hbaseL, hcanonical, hmixed, fun hrankOne => ?_⟩
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  exact hL.isAncientKappaSolution_of_rankOne L hdim hrankOne

theorem klim_pointedLimit_noncompact {X : PointedFlowSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)}
    {L : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0) phi)
    (hconnected : ∀ i : ℕ, ConnectedSpace (X.term i).M)
    (hnoncompact : ∀ i : ℕ, NoncompactSpace (X.term i).M) :
    NoncompactSpace L.M :=
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedLimit_noncompact_of_connected_noncompact_sources
    (Phi.atTime (L := L) 0) (fun k => hconnected (phi k)) (fun k => hnoncompact (phi k))

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
