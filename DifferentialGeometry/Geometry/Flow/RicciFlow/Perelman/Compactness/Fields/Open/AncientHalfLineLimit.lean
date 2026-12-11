module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientLimitScalarBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.AncientHalfLineLimit

public section

section
set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature
open Perelman.CanonicalNeighborhood
open Perelman.KappaSolutions

universe u

attribute [local instance] Foundations.PointedFlowData.topology Foundations.PointedFlowData.charted
  Foundations.PointedFlowData.smooth Foundations.PointedFlowData.t2 Foundations.PointedFlowData.sigmaCompact
  Foundations.PointedFlowData.t2TangentBundle Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {X : Foundations.PointedFlowSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
  {phi : ℕ → ℕ} (Phi : Foundations.PointedCGHMaps X P phi)
  {R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M} {bf : BumpFamily Phi}
  {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}

theorem pointedFlow_isAncientKappaSolution
    (co : HalfLineMetricConvergenceData Phi R bf hsrc)
    (hD : X.D = Neck.ancientTimeInterval) {kappa : ℝ}
    (hsource : ∀ i, IsAncientKappaSolution kappa (X.term i))
    (hconnected : ConnectedSpace P.M)
    (hcomplete : ∀ s ≤ (0 : ℝ), Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf s } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel))
    {B : ℝ} (hbound : ∀ x : P.M, metricScalarAt (co.gInf 0) x ≤ B)
    (hnonflat : ∃ x : P.M, metricScalarAt (co.gInf 0) x ≠ 0) :
    IsAncientKappaSolution kappa
      (co.pointedFlow (htgt := htgt) Phi (hD ▸ rfl) (hD ▸ Subset.rfl)) := by
  let G := co.pointedFlow (htgt := htgt) Phi (hD ▸ rfl) (hD ▸ Subset.rfl)
  let Psi : Foundations.PointedCGHMaps X (G.atTime 0) (phi ∘ co.φ) := {
    partialDiffeomorph i := Phi.partialDiffeomorph (co.φ i)
    source_exhausts := (Phi.compSubseq co.φ co.strictMono).source_exhausts
    base_mem i := Phi.base_mem (co.φ i)
    basepoint_map i := Phi.basepoint_map (co.φ i) }
  apply isAncientKappaSolution_of_pointed_limit_of_terminal_scalar_bound X hD G Psi
    (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) hsource hconnected
    (fun t ht => hcomplete t (by simpa only [hD, Neck.ancientTimeInterval_carrier, mem_Iic] using ht))
    ?_ hbound hnonflat
  intro t ht
  obtain ⟨C, hC, _href⟩ := co.exists_canonicalMetricConvergenceData Phi
    (show t ≤ 0 by simpa only [hD, Neck.ancientTimeInterval_carrier, mem_Iic] using ht)
  exact ⟨C, hC⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

end

end
