module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalInnerRadius
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalStrictBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ComparisonCurvatureBounds

public section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem CanonicalWitness.eventually_ancient_curvature_bounds_of_comparisons
    (P : ℕ → PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℕ → ℝ} (hP : ∀ i, IsAncientKappaSolution (kappa i) (P i))
    (L : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime 0)) {phi : ℕ → ℕ}
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (P i).atTime 0⟩ (L.atTime 0) phi)
    (hcmp : ∀ A : Set L.M, IsCompact A → ∀ᶠ i in atTop,
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (P (phi i)).S.metric
        (F.map i) A {0} 2 (1 / 4)))
    {eps C1 C2 : ℝ} (K : CanonicalWitness L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps C1 C2 L.basepoint 0)
    (hscalar : L.S.scalar 0 L.basepoint = 1) :
    ∀ᶠ i in atTop, ∀ t : ℝ, t ≤ 0 → ∀ y ∈
      riemannianClosedBallOf ((P (phi i)).S.metric 0) (P (phi i)).basepoint 2,
      (P (phi i)).rmNormSq t y ≤ (18 * sourceCurvatureBound 3 C2) ^ 2 := by
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace ThreeSpace L.M := L.charted
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ L.M := L.smooth
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 L.M := IsManifold.of_le (n := ∞) (by decide)
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hC2 : 0 < C2 := zero_lt_one.trans_le K.one_le_comparison_constant
  have hc : RiemannianMetricComplete (L.S.metric 0) :=
    ⟨DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (L.atTime 0) hcomplete⟩
  let B := riemannianClosedBallOf (L.S.metric 0) L.basepoint 9
  have hBc : IsCompact B := hc.closedEBall_isCompact L.basepoint 9
  have hBK : B ⊆ K.domain.carrier := K.closedBall_nine_subset_of_scalar_one hscalar
  obtain ⟨i0, hi0⟩ := F.source_subset hBc
  have hsrc : ∀ᶠ i in atTop, B ⊆ (F.partialDiffeomorph i).source :=
    eventually_atTop.2 ⟨i0, hi0⟩
  filter_upwards [hsrc, hcmp B hBc] with i hsource hcomparison
  obtain ⟨cmp⟩ := hcomparison
  let Q := P (phi i)
  let _ : TopologicalSpace Q.M := Q.topology
  let _ : ChartedSpace ThreeSpace Q.M := Q.charted
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Q.M := Q.smooth
  let _ : T2Space Q.M := Q.t2
  let _ : SigmaCompactSpace Q.M := Q.sigmaCompact
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 Q.M := IsManifold.of_le (n := ∞) (by decide)
  have hlow : ∀ z ∈ B, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      (L.S.metric 0).inner z v v ≤ (2 : ℝ) ^ 2 *
        (Q.S.metric 0).inner (F.map i z)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.map i) z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.map i) z v) := by
    intro z hz v
    have hh := (cmp.equivalence 0 (by simp) z hz v).1
    rw [cmp.pullback_eq 0 z hz (fun _ => v)] at hh
    change (1 - (1 / 4 : ℝ)) * (L.S.metric 0).inner z v v ≤
      (Q.S.metric 0).inner (F.map i z)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.map i) z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.map i) z v) at hh
    have ha : 0 ≤ (L.S.metric 0).inner z v v :=
      DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (L.S.metric 0) z v
    linarith only [hh, ha]
  have hcapture := Geometry.Metric.Comparison.closedBall_subset_image_of_metric_lower
    (L.S.metric 0) (Q.S.metric 0) (F.partialDiffeomorph i)
    L.basepoint (R := 9) (L := 2) (r := 2) (by norm_num) (by norm_num)
    (by norm_num) hBc hsource hlow
  have hbase : F.partialDiffeomorph i L.basepoint = Q.basepoint := F.basepoint_map i
  rw [hbase] at hcapture
  intro t ht y hy
  obtain ⟨z, hz, rfl⟩ := hcapture hy
  have hrm : normSq0S (L.S.metric 0) z 4 (metricRm04At (L.S.metric 0) z) ≤ C2 ^ 2 := by
    have hh := K.rm_bound z (hBK hz)
    rw [hscalar, mul_one] at hh
    exact Analysis.le_sq_of_sqrt_le (normSq0S_nonneg _ _ _ _) hh
  have hnorm := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.rmNormSq_le_on_closedBall
    (N := L.M) (M := Q.M) (L.S.metric 0) hc L.basepoint
    (by norm_num : (0 : ℝ) < 9) (h := L.S.metric)
    (g := Q.S.metric) (F := F.partialDiffeomorph i) cmp
    (by norm_num) le_rfl le_rfl hC2.le (by simp : (0 : ℝ) ∈ ({0} : Set ℝ))
    (hsource hz) hz hrm
  have hroot := Real.sqrt_le_sqrt hnorm
  rw [Real.sqrt_sq (sourceCurvatureBound_pos 3 hC2.le).le] at hroot
  have hs := scalar_abs_le_rm (Q.S.metric 0) (F.partialDiffeomorph i z)
  change |Q.S.scalar 0 (F.partialDiffeomorph i z)| ≤
    (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 *
      Real.sqrt (Q.rmNormSq 0 (F.partialDiffeomorph i z)) at hs
  rw [hdim] at hs
  norm_num only at hs
  have hterminal : Q.S.scalar 0 (F.partialDiffeomorph i z) ≤
      9 * sourceCurvatureBound 3 C2 := by
    exact (le_abs_self _).trans (hs.trans (mul_le_mul_of_nonneg_left hroot (by norm_num)))
  have hlim := KappaSolutions.ancientKappaThree_toKLim Q (hP (phi i))
    hdim
  have hh := hlim.rmNormSq_le_of_terminal_scalar_le Q
    hdim ht (F.partialDiffeomorph i z) hterminal
  nlinarith only [hh, sq_nonneg (sourceCurvatureBound 3 C2)]

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
