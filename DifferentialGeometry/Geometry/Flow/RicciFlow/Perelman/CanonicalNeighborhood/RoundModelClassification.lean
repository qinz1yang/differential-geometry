module

public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonReflexive
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RoundBackwardSpaceForm
public import DifferentialGeometry.Geometry.Metric.Product.ScalarCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.Descent

public section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff ENNReal Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open _root_.MeasureTheory
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

universe u

variable (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Neck.ancientTimeInterval)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

private theorem connectedSpace_of_shrinkingSphericalSpaceFormFlow
    (hround : IsShrinkingSphericalSpaceFormFlow (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F) : ConnectedSpace F.M := by
  obtain ⟨_T, _hT, Dq, e, _hmetric⟩ := hround
  have hsurj : Function.Surjective Dq.proj := fun y =>
    ⟨_, (Dq.sectionAt y).proj_localSection ⟨y, (Dq.sectionAt y).mem_baseNeighborhood⟩⟩
  have hsphere : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    refine isConnected_iff_connectedSpace.mp ?_
    refine isConnected_sphere (E := EuclideanSpace ℝ (Fin 4)) ?_ 0 (r := 1) (by norm_num)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := hsphere
  let _ : ConnectedSpace Dq.Q := hsurj.connectedSpace Dq.proj_smooth.continuous
  exact e.symm.surjective.connectedSpace e.symm.continuous

theorem roundComponent_of_shrinkingSphericalSpaceFormFlow
    (hround : IsShrinkingSphericalSpaceFormFlow (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F)
    {t : ℝ} (ht : t ≤ 0) (x : F.M) {eps : ℝ} (heps : 0 < eps) :
    Nonempty (RoundComponent (M := F.M) F.S eps x t Set.univ) := by
  obtain ⟨T, hT, Dq, e, hmetric⟩ := hround
  have ha : 0 < 4 * (T - t) := by
    have : 0 < T - t := by linarith
    linarith
  have hsurj : Function.Surjective Dq.proj := fun y =>
    ⟨_, (Dq.sectionAt y).proj_localSection ⟨y, (Dq.sectionAt y).mem_baseNeighborhood⟩⟩
  have hsphere : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    refine isConnected_iff_connectedSpace.mp ?_
    refine isConnected_sphere (E := EuclideanSpace ℝ (Fin 4)) ?_ 0 (r := 1) (by norm_num)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := hsphere
  let _ : CompactSpace Dq.Q := hsurj.compactSpace Dq.proj_smooth.continuous
  let _ : ConnectedSpace Dq.Q := hsurj.connectedSpace Dq.proj_smooth.continuous
  let _ : CompactSpace F.M := e.symm.surjective.compactSpace e.symm.continuous
  let _ : ConnectedSpace F.M := e.symm.surjective.connectedSpace e.symm.continuous
  let c : ℝ := Classical.choose Dq.gQuot_constPosSec
  have hcspec := Classical.choose_spec Dq.gQuot_constPosSec
  have hc : 0 < c := hcspec.1
  have hsec : ∀ (y : Dq.Q) (X Y : TangentSpace (𝓡 3) y),
      metricRm04StandardAt (I := 𝓡 3) Dq.gQuot y X Y Y X =
        c * (Dq.gQuot.inner y X X * Dq.gQuot.inner y Y Y
          - Dq.gQuot.inner y X Y * Dq.gQuot.inner y X Y) := hcspec.2
  have hscalar : ∀ y : Dq.Q, metricScalarAt (I := 𝓡 3) Dq.gQuot y = 6 * c :=
    fun y => RoundSphereQuotient.gQuot_metricScalarAt_eq_six_mul Dq hsec y
  have hm : F.S.metric t =
      scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (4 * (T - t)) ha (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross Dq.gQuot e) :=
    hmetric t ht
  have hscalar_t : ∀ y : F.M,
      metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric t) y = (4 * (T - t))⁻¹ * (6 * c) := by
    intro y
    rw [hm,
      DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric,
      DifferentialGeometry.Geometry.Metric.Convergence.Naturality.metricScalar_cross (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (J := 𝓡 3) Dq.gQuot e y, hscalar (e y)]
  have hscalarBase : ∀ y : F.M, F.S.scalar t y = (4 * (T - t))⁻¹ * (6 * c) := hscalar_t
  have hQ : 0 < F.S.scalar t x := by
    rw [hscalarBase x]
    positivity
  have hQa : F.S.scalar t x * (4 * (T - t)) = 6 * c := by
    rw [hscalarBase x, mul_right_comm ((4 * (T - t))⁻¹) (6 * c) (4 * (T - t)),
      inv_mul_cancel₀ (by positivity : (4 * (T - t)) ≠ 0), one_mul]
  refine ⟨{
    Z := F.M
    topology := F.topology
    charted := F.charted
    smooth := F.smooth
    t2 := F.t2
    compact := inferInstance
    connected := inferInstance
    metric := scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.scalar t x) hQ (F.S.metric t)
    p := x
    scalar_one := ?scalar_one
    constant_curvature := ?constant_curvature
    map := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.M
    source_eq := rfl
    target_eq := rfl
    center_eq := rfl
    Q_pos := hQ
    comparison := DifferentialGeometry.Geometry.Metric.Convergence.metricComparisonOnRefl
      (fun _ => scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.scalar t x) hQ (F.S.metric t))
      Set.univ {0} (⌈eps⁻¹⌉₊) heps
    metric_bounds := ?metric_bounds }⟩
  case scalar_one =>
    intro z
    rw [DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric, hscalar_t z]
    have hne : (4 * (T - t)) ≠ 0 := by positivity
    have hval : (4 * (T - t))⁻¹ * (6 * c) = F.S.scalar t x := by
      rw [← hQa, mul_comm (F.S.scalar t x) (4 * (T - t)), ← mul_assoc,
        inv_mul_cancel₀ hne, one_mul]
    rw [hval, inv_mul_cancel₀ hQ.ne']
  case constant_curvature =>
    intro z v w
    have hvec : (fun i : Fin 4 => ![v, w, w, v] i) = vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) v w w v := by
      funext i
      fin_cases i <;> simp [vec4]
    have hS : metricRm04StandardAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := F.M) (F.S.metric t) z v w w v =
        (4 * (T - t)) * (c *
          ((DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross Dq.gQuot e).inner z v v *
              (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross Dq.gQuot e).inner z w w -
            (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross Dq.gQuot e).inner z v w *
              (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross Dq.gQuot e).inner z v w)) := by
      rw [hm, DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (4 * (T - t)) ha
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross Dq.gQuot e) z v w w v,
        metricRm04Standard_pullbackCross (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (J := 𝓡 3) Dq.gQuot e z v w w v,
        hsec (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (𝓡 3) (e : F.M → Dq.Q) z v)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (𝓡 3) (e : F.M → Dq.Q) z w),
        ← DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (J := 𝓡 3) Dq.gQuot e z v v,
        ← DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (J := 𝓡 3) Dq.gQuot e z w w,
        ← DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (J := 𝓡 3) Dq.gQuot e z v w]
    rw [hvec, ← metricRm04StandardAt_apply,
      DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.scalar t x) hQ (F.S.metric t) z v w w v, hS]
    simp only [scaleMetric_inner]
    rw [hm]
    simp only [scaleMetric_inner]
    have hcEq : c = F.S.scalar t x * (4 * (T - t)) / 6 := by
      rw [hQa]; ring
    rw [hcEq]
    ring
  case metric_bounds =>
    intro z v
    have hmap : ((↑(DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F.M).toPartialEquiv) : F.M → F.M) = id := by
      funext y
      rfl
    have hQSm : (scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.scalar t x) hQ (F.S.metric t)).inner z v v =
        F.S.scalar t x * (F.S.metric t).inner z v v :=
      scaleMetric_inner (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.scalar t x) hQ (F.S.metric t) z v v
    have hnn : 0 ≤ (F.S.metric t).inner z v v :=
      Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (F.S.metric t) z v
    have hnonneg : 0 ≤ F.S.scalar t x * (F.S.metric t).inner z v v := mul_nonneg hQ.le hnn
    rw [hmap]
    simp only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq]
    rw [hQSm]
    constructor <;> linarith

theorem canonicalAlternative_round_of_shrinkingSphericalSpaceFormFlow
    (hround : IsShrinkingSphericalSpaceFormFlow (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F)
    {t : ℝ} (ht : t ≤ 0) (x : F.M) {eps C : ℝ} (heps : 0 < eps) :
    Nonempty (CanonicalAlternative (M := F.M) F.S Neck.ancientTimeInterval eps C x t Set.univ) := by
  have hconn : ConnectedSpace F.M := connectedSpace_of_shrinkingSphericalSpaceFormFlow F hround
  let _ : ConnectedSpace F.M := hconn
  obtain ⟨R⟩ := roundComponent_of_shrinkingSphericalSpaceFormFlow F hround ht x heps
  exact ⟨CanonicalAlternative.round (by simp) R⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
