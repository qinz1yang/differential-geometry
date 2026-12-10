module

public import DifferentialGeometry.Geometry.Curvature.SphericalCover
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.DimensionThree.PositiveRicci.Hamilton
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CompactAncientPositive
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

open DifferentialGeometry.Geometry.Curvature.DimensionThree

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem exists_spherical_cover_of_compact_ancientKappa
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) [CompactSpace F.M] :
    (∃ p : DifferentialGeometry.Topology.SphereThree → F.M,
      IsCoveringMap p ∧ Function.Surjective p ∧ IsLocalDiffeomorph (𝓡 3) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ p) ∧
      ∀ x : F.M, Finite (FundamentalGroup F.M x) := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hpos := ancientKappa_curvatureOperatorPositive_of_compact F hF hdim
  have hric : positiveRicciMetric (F.S.metric 0) := by
    intro x v hv
    rw [metricRicciAt_apply_eq_ricciTensor]
    apply DifferentialGeometry.Geometry.Comparison.BonnetMyers.ricci_pos_of_sec
      (F.S.metric 0) x (by rw [hdim]; norm_num) ?_ hv
    intro a b ha hb hab
    apply (curvatureOperatorPositiveAt_iff_sectional (F.S.metric 0) x hdim).mp (hpos 0 le_rfl x)
    rw [hab, zero_pow (by norm_num), sub_zero]
    exact mul_pos ((F.S.metric 0).pos x a ha) ((F.S.metric 0).pos x b hb)
  exact DifferentialGeometry.Geometry.exists_spherical_cover_of_admits_positive_ricci
    ⟨inferInstance, hF.connected, inferInstance, hdim⟩ ⟨F.S.metric 0, hric⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
