module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimThreeDimensionalBounded
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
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

def ancientPointedFlowSeq
    (X : ℕ → PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    PointedFlowSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) where
  D := DifferentialGeometry.Geometry.Neck.ancientTimeInterval
  term := X

def ancientFlowSequence
    (X : ℕ → PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    Compactness.Foundations.FlowSequence.{u} where
  interval := fun _ => DifferentialGeometry.Geometry.Neck.ancientTimeInterval
  term := X

@[simp] theorem ancientFlowSequence_atTime_zero
    (X : ℕ → PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    (ancientFlowSequence X).atTime 0 = (ancientPointedFlowSeq X).atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 :=
  rfl

theorem exists_ancientKappa_fixed_kappa_compactness {kappa : ℝ}
    (X : ℕ → PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hX : ∀ i, IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa (X i))
    (hbase : ∀ i, PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X i) 1) :
    ∃ (L : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (ancientPointedFlowSeq X)
        (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0) phi,
        IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa L ∧
        PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) L 1 ∧
        KLim (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa L ∧
        (∀ t : ℝ, t ≤ 0 →
          ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
            (Phi.atTime (X := ancientPointedFlowSeq X) (L := L) t),
            ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
              (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (Phi.atTime (X := ancientPointedFlowSeq X) (L := L) t) k) ∧
        (∀ a b : ℝ, a ≤ b → b ≤ 0 → ∀ K : Set L.M, IsCompact K →
          ∀ order : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
            Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn
              (fun t => L.S.metric t) (fun t => (X (phi i)).S.metric t)
              (Phi.map i) K (Icc a b) order ε)) := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  obtain ⟨L, phi, hphi, Phi, hKL, hbaseL, hconv, hcmp, hanc⟩ :=
    exists_fixed_kappa_compactness (ancientPointedFlowSeq X) rfl
      (fun i => ancientKappaThree_toKLim (X i) (hX i) hdim) hbase
  exact ⟨L, phi, hphi, Phi, hanc, hbaseL, hKL, hconv, hcmp⟩

theorem exists_ancientKappa_fixed_kappa_convergesOn {kappa : ℝ}
    (X : ℕ → PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hX : ∀ i, IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa (X i))
    (hbase : ∀ i, PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X i) 1) :
    ∃ (L : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (f : ℕ → ℕ),
      StrictMono f ∧ IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa L ∧
        PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) L 1 ∧
        ∃ F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((ancientFlowSequence X).atTime 0)
          (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0) f, Compactness.Limits.ConvergesOn F L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval := by
  obtain ⟨L, phi, hphi, Phi, hanc, hbaseL, _, _, hcmp⟩ :=
    exists_ancientKappa_fixed_kappa_compactness X hX hbase
  refine ⟨L, phi, hphi, hanc, hbaseL,
    Phi.atTime (X := ancientPointedFlowSeq X) (L := L) 0, ?_⟩
  intro K hK a b hab hsub order eps heps
  have hb0 : b ≤ 0 := by
    have hb := hsub (Set.right_mem_Icc.mpr hab)
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, Set.mem_Iic] using hb
  obtain ⟨k0, hk0⟩ := Phi.source_subset hK
  filter_upwards [hcmp a b hab hb0 K hK order eps heps,
    eventually_ge_atTop k0] with i hi hik
  exact ⟨hsub, hk0 i hik, hi⟩

theorem ancientKappa_fixed_kappa_compactness_of_capture {kappa : ℝ}
    (X : ℕ → PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hX : ∀ i, IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa (X i))
    (hbase : ∀ i, PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X i) 1)
    (hcapture : ∀ (L : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
      (f : ℕ → ℕ) (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
        ((ancientFlowSequence X).atTime 0) (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0) f),
      IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa L → Compactness.Limits.ConvergesOn F L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval →
        DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceCapture F) :
    ∃ (L : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (f : ℕ → ℕ),
      StrictMono f ∧ IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa L ∧
        PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) L 1 ∧
        ∃ F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((ancientFlowSequence X).atTime 0)
          (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0) f, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceCapture F ∧ Compactness.Limits.ConvergesOn F L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval := by
  obtain ⟨L, f, hf, hanc, hbaseL, F, hconv⟩ :=
    exists_ancientKappa_fixed_kappa_convergesOn X hX hbase
  exact ⟨L, f, hf, hanc, hbaseL, F, hcapture L f F hanc hconv, hconv⟩


end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
