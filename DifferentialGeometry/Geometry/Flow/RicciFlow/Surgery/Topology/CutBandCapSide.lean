module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalStrictBounds
public import DifferentialGeometry.Topology.ThreeManifold.CapCoreAbsorption
public import DifferentialGeometry.Topology.ThreeManifold.CapFrontier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.BallSource
public import DifferentialGeometry.Topology.ThreeManifold.ProjectiveCapSphereFilling
public import DifferentialGeometry.Topology.ThreeManifold.SphereInsideBall
public import Mathlib.Topology.Order.ProjIcc
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBall
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.ClosedThreeBall
public import DifferentialGeometry.Topology.Attachment.CappingComponents
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier
public import DifferentialGeometry.Geometry.Metric.Distance.Boundary
public import DifferentialGeometry.Topology.Connected.CoverBySides
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CapTopology.PuncturedCapClassification
public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapRegionStructure
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MiddleSphereSliceSmoothEmbedding
public import DifferentialGeometry.Topology.Connected.BoundaryCollarComponent
public import DifferentialGeometry.Topology.ThreeManifold.CapCoverClassification
public import DifferentialGeometry.Topology.ThreeManifold.SphericalCappingBridge
public import DifferentialGeometry.Geometry.Neck.SpatialLevelEmbedding
import all Mathlib.Data.Nat.Find

@[expose] public section

noncomputable section
open Set Manifold
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.TubeSystem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [T2Space M] (T : TubeSystem M)


theorem exists_capCore_in_cutCore_of_spatialNeck_center_close
    [IsManifold Manifold.ThreeSpaceModel ∞ M]
    {J : RealTimeInterval} {S : SolutionOn (I := Manifold.ThreeSpaceModel) (M := M) J}
    {eps epsc t : ℝ} {x p : M} {U : Set M} (cap : LocalCap S epsc x t U)
    (hdepth : ∀ y ∈ cap.tube,
      10000 / Real.sqrt (S.scalar t x) ≤ Geometry.Metric.metricDistance (S.base.metric t) x y)
    (nk : Geometry.Neck.SpatialNeck (S.base.metric t) eps p) (a : T.Index)
    (hmap : ∀ q : TubeDomain, q.2.val ∈ Icc (-1 : ℝ) 1 →
      T.tube a q = nk.map (q.1, q.2.val))
    (hclose : riemannianEDistOf (S.base.metric t) x p +
      ENNReal.ofReal (7 * Real.sqrt (1 + eps) / Real.sqrt (metricScalarAt (S.base.metric t) p)) <
        ENNReal.ofReal (10000 / Real.sqrt (S.scalar t x)))
    (hanchor : ∀ j : T.Index, j ≠ a → ∃ z ∈ T.removedBand j, z ∉ interior cap.core.carrier) :
    ∃ (side : Bool) (K : Set M), Nonempty (Geometry.Neck.CapCore K) ∧ K ⊆ interior cap.core.carrier ∧
      frontier K = range (T.boundarySphere (a, side)) ∧ K ⊆ T.core := by
  have hinside := T.closedBand_subset_cap_core_interior_of_spatialNeck_center_close
    cap hdepth nk a hmap hclose
  have hsmall : (1 : ℝ) < eps⁻¹ :=
    (one_lt_inv₀ nk.eps_pos).mpr (nk.eps_small.trans (by norm_num))
  have hsmooth : ∀ side : Bool, IsSmoothEmbedding SphereModel Manifold.ThreeSpaceModel ∞ (T.boundarySphere (a, side)) := by
    intro side
    have heq : (T.boundarySphere (a, side) : Sphere 2 → M) =
        fun z => nk.map (z, (boundaryLevel side).val) := by
      funext z
      exact hmap (z, boundaryLevel side) (by cases side <;> norm_num [boundaryLevel])
    rw [heq]
    apply nk.isSmoothEmbedding_level
    cases side <;> simpa only [boundaryLevel, Bool.false_eq_true, ite_false, ite_true,
      abs_neg, abs_one] using hsmall
  exact DifferentialGeometry.Topology.ThreeManifold.TubeSystem.exists_capCore_in_cutCore_of_boundary_spheres_subset T a cap.coreModel hsmooth
    (T.central_and_boundary_spheres_subset_of_closedBand_subset a hinside).2 hanchor


section

variable [IsManifold Manifold.ThreeSpaceModel ∞ M]

theorem exists_capCore_component_of_spatialNeck_center_close
    {J : RealTimeInterval} {S : SolutionOn (I := Manifold.ThreeSpaceModel) (M := M) J}
    {eps epsc t : ℝ} {x p : M} {U : Set M} (cap : LocalCap S epsc x t U)
    (hdepth : ∀ y ∈ cap.tube,
      10000 / Real.sqrt (S.scalar t x) ≤ Geometry.Metric.metricDistance (S.base.metric t) x y)
    (nk : Geometry.Neck.SpatialNeck (S.base.metric t) eps p) (a : T.Index)
    (hmap : ∀ q : TubeDomain, q.2.val ∈ Icc (-1 : ℝ) 1 →
      T.tube a q = nk.map (q.1, q.2.val))
    (hclose : riemannianEDistOf (S.base.metric t) x p +
      ENNReal.ofReal (7 * Real.sqrt (1 + eps) / Real.sqrt (metricScalarAt (S.base.metric t) p)) <
        ENNReal.ofReal (10000 / Real.sqrt (S.scalar t x)))
    (hanchor : ∀ j : T.Index, j ≠ a → ∃ z ∈ T.removedBand j, z ∉ interior cap.core.carrier) :
    ∃ (side : Bool) (K : Set M), Nonempty (Geometry.Neck.CapCore K) ∧ K ⊆ interior cap.core.carrier ∧
      frontier K = range (T.boundarySphere (a, side)) ∧ K ⊆ T.core ∧
      ∀ z : T.core, z.val ∈ K → connectedComponent z = (Subtype.val : T.core → M) ⁻¹' K := by
  obtain ⟨side, K, hK, hKU, hfront, hcore⟩ :=
    T.exists_capCore_in_cutCore_of_spatialNeck_center_close cap hdepth nk a hmap hclose hanchor
  exact ⟨side, K, hK, hKU, hfront, hcore, fun z hz =>
    DifferentialGeometry.Topology.ThreeManifold.TubeSystem.connectedComponent_eq_preimage_of_capCore_of_spatialNeck T hK.some hcore (a, side)
      hfront nk hmap z hz⟩

variable [SigmaCompactSpace M]

theorem exists_capCore_discarded_component_of_spatialNeck_center_close
    {J : RealTimeInterval} {S : SolutionOn (I := Manifold.ThreeSpaceModel) (M := M) J}
    {eps epsc C1 C2 t : ℝ} {x p : M}
    (W : CanonicalWitness S epsc C1 C2 x t)
    (cap : LocalCap S epsc x t W.domain.carrier)
    (hdepth : ∀ y ∈ cap.tube,
      10000 / Real.sqrt (S.scalar t x) ≤ Geometry.Metric.metricDistance (S.base.metric t) x y)
    (nk : Geometry.Neck.SpatialNeck (S.base.metric t) eps p) (a : T.Index)
    (hmap : ∀ q : TubeDomain, q.2.val ∈ Icc (-1 : ℝ) 1 →
      T.tube a q = nk.map (q.1, q.2.val))
    (hclose : riemannianEDistOf (S.base.metric t) x p +
      ENNReal.ofReal (7 * Real.sqrt (1 + eps) / Real.sqrt (metricScalarAt (S.base.metric t) p)) <
        ENNReal.ofReal (10000 / Real.sqrt (S.scalar t x)))
    (hanchor : ∀ j : T.Index, j ≠ a → ∃ z ∈ T.removedBand j, z ∉ interior cap.core.carrier)
    (R : Set (ConnectedComponents T.core))
    (hlow : ∀ c ∈ R, ∃ z : T.core, ConnectedComponents.mk z = c ∧
      C2 * S.scalar t z.val < S.scalar t x) :
    ∃ (side : Bool) (K : Set M), Nonempty (Geometry.Neck.CapCore K) ∧ K ⊆ interior cap.core.carrier ∧
      frontier K = range (T.boundarySphere (a, side)) ∧ K ⊆ T.core ∧
      (∀ z : T.core, z.val ∈ K →
        connectedComponent z = (Subtype.val : T.core → M) ⁻¹' K) ∧
      ∀ z : T.core, z.val ∈ K → ConnectedComponents.mk z ∉ R := by
  obtain ⟨side, K, hK, hKU, hfront, hcore, hcomponent⟩ :=
    T.exists_capCore_component_of_spatialNeck_center_close cap hdepth nk a hmap hclose hanchor
  refine ⟨side, K, hK, hKU, hfront, hcore, hcomponent, ?_⟩
  intro z hz hret
  obtain ⟨y, hy, hscalar⟩ := hlow _ hret
  have hyz : y ∈ connectedComponent z := ConnectedComponents.coe_eq_coe'.mp hy
  have hyK : y.val ∈ K := by
    change y ∈ (Subtype.val : T.core → M) ⁻¹' K
    rw [← hcomponent z hz]
    exact hyz
  have hyU : y.val ∈ W.domain.carrier :=
    interior_subset (cap.core_inside (interior_subset (hKU hyK)))
  have hC2 : 0 < C2 := zero_lt_one.trans_le W.one_le_comparison_constant
  have hbound := mul_le_mul_of_nonneg_left (W.scalar_bounds y.val hyU).1 hC2.le
  rw [← mul_assoc, mul_inv_cancel₀ hC2.ne', one_mul] at hbound
  exact hscalar.not_ge hbound

end

end DifferentialGeometry.RicciFlow.Surgery.Topology.TubeSystem
