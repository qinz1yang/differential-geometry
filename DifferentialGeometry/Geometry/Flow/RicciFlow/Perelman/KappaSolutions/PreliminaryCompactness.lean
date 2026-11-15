module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NormalizedKLimHarnackLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedMixedComparison

@[expose] public section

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

theorem exists_preliminary_klim_compactness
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
        ∀ a b : ℝ, a ≤ b → b ≤ 0 → ∀ K : Set L.M, IsCompact K →
          ∀ order : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
            Nonempty (Geometry.Metric.Comparison.MetricComparisonOn
              (fun t => L.S.base.metric t) (fun t => (X.term (phi i)).S.base.metric t)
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
