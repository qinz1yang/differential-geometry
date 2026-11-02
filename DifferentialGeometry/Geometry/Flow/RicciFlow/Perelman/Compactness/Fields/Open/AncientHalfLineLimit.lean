import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.ClosedHalfLineSolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientLimitScalarBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.AncientHalfLineLimit
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Geometry.Neck.ModelWitness

section
set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature
open Perelman.CanonicalNeighborhood Perelman.CanonicalNeighborhood.FiniteHorn
open Perelman.KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : PointedFlowSeq.{u, 0, 0} ThreeSpaceModel} {P : PointedRiemannianManifold.{u, 0, 0} ThreeSpaceModel}
  {phi : ℕ → ℕ} (Phi : PointedCGHMaps X P phi)
  {R : SmoothRiemannianMetric ThreeSpaceModel P.M} {bf : BumpFamily Phi}
  {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}

theorem HalfLineMetricConvergenceData.pointedFlow_isAncientKappaSolution
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (hD : X.D = ancientTimeInterval) {kappa : ℝ}
    (hsource : ∀ i, IsAncientKappaSolution kappa (X.term i))
    (hconnected : ConnectedSpace P.M)
    (hcomplete : ∀ s ≤ (0 : ℝ), MetricComplete
      ({ P with metric := co.gInf s } : PointedRiemannianManifold ThreeSpaceModel))
    {B : ℝ} (hbound : ∀ x : P.M, metricScalarAt (co.gInf 0) x ≤ B)
    (hnonflat : ∃ x : P.M, metricScalarAt (co.gInf 0) x ≠ 0) :
    IsAncientKappaSolution kappa
      (co.pointedFlow Phi (hD ▸ rfl) (hD ▸ Subset.rfl)) := by
  let G := co.pointedFlow Phi (hD ▸ rfl) (hD ▸ Subset.rfl)
  let Psi : PointedCGHMaps X (G.atTime 0) (phi ∘ co.φ) := {
    partialDiffeomorph i := Phi.partialDiffeomorph (co.φ i)
    source_exhausts := (Phi.compSubseq co.φ co.strictMono).source_exhausts
    base_mem i := Phi.base_mem (co.φ i)
    basepoint_map i := Phi.basepoint_map (co.φ i) }
  apply isAncientKappaSolution_of_pointed_limit_of_terminal_scalar_bound X hD G Psi
    (by simp [Surgery.Topology.ThreeSpace]) hsource hconnected
    (fun t ht => hcomplete t (by simpa only [hD, ancientTimeInterval_carrier, mem_Iic] using ht))
    ?_ hbound hnonflat
  intro t ht
  obtain ⟨C, hC, _href⟩ := co.exists_canonicalMetricConvergenceData Phi
    (show t ≤ 0 by simpa only [hD, ancientTimeInterval_carrier, mem_Iic] using ht)
  exact ⟨C, hC⟩

end DifferentialGeometry.CheegerGromovCompactness

end

end
