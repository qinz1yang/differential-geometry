module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalStrictBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointDerivatives
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ScalarComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCanonicalDomain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedWitnessTransport

open DifferentialGeometry.Topology.Homotopy.LoopModel

public section

set_option autoImplicit false
noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology


namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.abs_ricciTensor_le_of_rmNormSq_le
    {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N) (z : N) {K : ℝ} (hK : 0 ≤ K)
    (hrm : normSq0S g z 4 (metricRm04At g z) ≤ K ^ 2)
    (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z) :
    |ricciTensor g z v w| ≤ (3 * K) * Real.sqrt (g.inner z v v) * Real.sqrt (g.inner z w w) := by
  have hKr (a b c : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z) :
      Real.sqrt (g.inner z (riemannOp (cov := leviCivitaConnection g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative g) z a b c)
        (riemannOp (cov := leviCivitaConnection g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative g) z a b c)) ≤
        K * Real.sqrt (g.inner z a a) * Real.sqrt (g.inner z b b) * Real.sqrt (g.inner z c c) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ K ^ 2 * g.inner z a a * g.inner z b b * g.inner z c c :=
        riemannOp_normSq_le_of_rmNormSq_le g z hrm a b c
      _ = _ := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg g z a),
          Real.sq_sqrt (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg g z b), Real.sq_sqrt (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg g z c)]
  have hh := DifferentialGeometry.Geometry.Metric.Convergence.Curvature.abs_ricciTensor_le_of_riemannOp_le g hKr v w
  simpa only [show Module.finrank ℝ ThreeSpace = 3 from by simp [ThreeSpace], Nat.cast_ofNat] using hh

theorem WindowedModelWitness.scalar_sub_le_of_model_curvature_bound
    {delta kappa K : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t) (hK : 0 ≤ K)
    {s : ℝ} (hs : s ∈ Icc (-modelDepth delta) 0) {y : W.model.M}
    (hy : y ∈ riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint (modelRadius delta))
    (hrm : W.model.rmNormSq s y ≤ K ^ 2) :
    |metricScalarAt (rescaledMetric S t (S.scalar t x) W.scalar_pos s) (W.embedding y) -
      W.model.S.scalar s y| ≤ scalarComparisonC 3 delta (3 * K) := by
  let F := W.embedding
  let h := fun r => W.model.S.metric r
  let ghat := rescaledMetric S t (S.scalar t x) W.scalar_pos
  have hysrc : y ∈ F.source := W.buffered_ball
    (riemannianClosedBallOf_mono (h 0) W.model.basepoint (by linarith) hy)
  let y' : sourceOpen F := ⟨y, hysrc⟩
  let : SigmaCompactSpace (sourceOpen F) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (sourceOpen F).isOpen)
  have hcomplete : RiemannianMetricComplete (h 0) := by
    refine ⟨?_⟩
    exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (W.model.atTime 0)
      (W.model_ancient.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
  have hR : 0 < modelRadius delta := inv_pos.mpr (Real.sqrt_pos.mpr W.eps_pos)
  have horder : 2 ≤ modelOrder delta := by
    have hh := Nat.one_le_ceil_iff.mpr (inv_pos.mpr W.eps_pos)
    change 2 ≤ ⌈delta⁻¹⌉₊ + 1
    omega
  have hEq := W.comparison.metricUniformEquivalentOn W.eps_pos.le W.eps_lt_one hs
  have hJet1 := W.comparison.metricCovDerivOrderBoundOn (h 0) hcomplete W.model.basepoint hR
    hs (a := 1) le_rfl (by omega)
  have hJet2 := W.comparison.metricCovDerivOrderBoundOn (h 0) hcomplete W.model.basepoint hR
    hs (a := 2) (by omega) horder
  have hmodelnorm : normSq0S (witnessModelMetric F h s) y' 4
      (metricRm04At (witnessModelMetric F h s) y') ≤ K ^ 2 := by
    rw [witnessModelMetric, Geometry.Neck.rmNormSq_restrictOpen (h s) (sourceOpen F) y']
    exact hrm
  have hric := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.abs_ricciTensor_le_of_rmNormSq_le (witnessModelMetric F h s) y' hK hmodelnorm
  have hmain := DifferentialGeometry.Geometry.Metric.Convergence.Curvature.abs_metricScalarAt_sub_le_of_jetBounds (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    (witnessModelMetric F h s) (witnessPullbackMetric F ghat s) hEq hJet1 hJet2
    (show y' ∈ Subtype.val ⁻¹' riemannianClosedBallOf (h 0) W.model.basepoint (modelRadius delta)
      from hy) hric
  rw [witnessPullbackMetric, openPullbackMetric_scalar, witnessModelMetric,
    RicciRestriction.metricScalarAt_restrictOpen] at hmain
  simpa only [show Module.finrank ℝ ThreeSpace = 3 from by simp [ThreeSpace], Nat.cast_ofNat,
    scalarComparisonC, witnessRiemannC, F, h, ghat, y', DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar] using hmain

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.scalar_ratio_sub_one_le_of_error
    {a b m C delta : ℝ} (ha : a ≠ 0) (hm : 0 < m) (hC : 0 ≤ C) (hd : 0 ≤ delta)
    (hprod : 1 ≤ C * m) (herror : |a⁻¹ * b - m| ≤ 243 * (1 + 3 * C) * delta) :
    |b / (a * m) - 1| ≤ 243 * C * (1 + 3 * C) * delta := by
  have heq : b / (a * m) - 1 = (a⁻¹ * b - m) / m := by
    field_simp [ha, hm.ne']
  rw [heq, abs_div, abs_of_pos hm]
  apply (div_le_iff₀ hm).mpr
  calc
    _ ≤ 243 * (1 + 3 * C) * delta := herror
    _ ≤ (243 * (1 + 3 * C) * delta) * (C * m) :=
      le_mul_of_one_le_right (mul_nonneg (by positivity) hd) hprod
    _ = _ := by ring

theorem WindowedModelWitness.scalar_ratio_sub_one_le_on_canonical_domain
    {delta kappa eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t)
    (K : CanonicalWitness W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) eps C1 C2 W.model.basepoint 0)
    (hdelta : delta ≤ 1 / 4) (hbuffer : 2 * C1 ≤ modelRadius delta)
    {y : W.model.M} (hy : y ∈ K.domain.carrier) :
    |S.scalar t (W.embedding y) / (S.scalar t x * W.model.S.scalar 0 y) - 1| ≤
      243 * C2 * (1 + 3 * C2) * delta := by
  have hC2 : 0 < C2 := zero_lt_one.trans_le K.one_le_comparison_constant
  have hbase : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
  have hrm : W.model.rmNormSq 0 y ≤ C2 ^ 2 := by
    have hb := K.rm_bound y hy
    rw [hbase, mul_one] at hb
    change Real.sqrt (W.model.rmNormSq 0 y) ≤ C2 at hb
    calc
      W.model.rmNormSq 0 y = (Real.sqrt (W.model.rmNormSq 0 y)) ^ 2 :=
        (Real.sq_sqrt (pointedFlow_rmNormSq_nonneg W.model 0 y)).symm
      _ ≤ C2 ^ 2 := (sq_le_sq₀ (Real.sqrt_nonneg _) hC2.le).mpr hb
  have hcomp := W.scalar_sub_le_of_model_curvature_bound hC2.le
    (show (0 : ℝ) ∈ Icc (-modelDepth delta) 0 from
      ⟨neg_nonpos.mpr (inv_nonneg.mpr W.eps_pos.le), le_rfl⟩)
    (W.canonical_domain_subset_comparison_ball K hbuffer hy) hrm
  have hnorm : metricScalarAt (rescaledMetric S t (S.scalar t x) W.scalar_pos 0)
      (W.embedding y) = (S.scalar t x)⁻¹ * S.scalar t (W.embedding y) := by
    simp only [rescaledMetric, parabolicTime, zero_div, add_zero, metricScalarAt_scaleMetric,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar]
  rw [hnorm] at hcomp
  have hc := scalarComparisonC_le (n := 3) W.eps_pos.le hdelta
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hC2.le)
  norm_num only [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_mul, Nat.cast_add] at hc
  have hmod := K.scalar_bounds y hy
  rw [hbase, mul_one, mul_one] at hmod
  have hmodel : 0 < W.model.S.scalar 0 y := (inv_pos.mpr hC2).trans_le hmod.1
  have hprod : 1 ≤ C2 * W.model.S.scalar 0 y := by
    have hh := mul_le_mul_of_nonneg_left hmod.1 hC2.le
    rwa [mul_inv_cancel₀ hC2.ne'] at hh
  have herror : |(S.scalar t x)⁻¹ * S.scalar t (W.embedding y) - W.model.S.scalar 0 y| ≤
      243 * (1 + 3 * C2) * delta := by
    exact hcomp.trans (by nlinarith only [hc])
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.scalar_ratio_sub_one_le_of_error W.scalar_pos.ne' hmodel hC2.le W.eps_pos.le
    hprod herror

theorem WindowedModelWitness.scalar_bounds_on_canonical_domain
    {delta kappa eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t)
    (K : CanonicalWitness W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) eps C1 C2 W.model.basepoint 0)
    (hdelta : delta ≤ 1 / 4) (hbuffer : 2 * C1 ≤ modelRadius delta)
    (hsmall : 486 * C2 * (1 + 3 * C2) * delta ≤ 1)
    {y : W.model.M} (hy : y ∈ K.domain.carrier) :
    (2 * C2)⁻¹ * S.scalar t x ≤ S.scalar t (W.embedding y) ∧
      S.scalar t (W.embedding y) ≤ (2 * C2) * S.scalar t x := by
  have hC2 : 0 < C2 := zero_lt_one.trans_le K.one_le_comparison_constant
  have hbase : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
  have hmod := K.scalar_bounds y hy
  rw [hbase, mul_one, mul_one] at hmod
  have hmodel : 0 < W.model.S.scalar 0 y := (inv_pos.mpr hC2).trans_le hmod.1
  have hden : 0 < S.scalar t x * W.model.S.scalar 0 y := mul_pos W.scalar_pos hmodel
  have hratio := W.scalar_ratio_sub_one_le_on_canonical_domain K hdelta hbuffer hy
  have hhalf : |S.scalar t (W.embedding y) / (S.scalar t x * W.model.S.scalar 0 y) - 1| ≤
      1 / 2 := hratio.trans (by nlinarith [hsmall])
  have habs := abs_le.mp hhalf
  have hlo : (1 : ℝ) / 2 ≤ S.scalar t (W.embedding y) /
      (S.scalar t x * W.model.S.scalar 0 y) := by linarith
  have hhi : S.scalar t (W.embedding y) / (S.scalar t x * W.model.S.scalar 0 y) ≤ 2 := by
    linarith
  have hlower := (le_div_iff₀ hden).mp hlo
  have hupper := (div_le_iff₀ hden).mp hhi
  have hmodelLower := mul_le_mul_of_nonneg_left hmod.1 W.scalar_pos.le
  have hmodelUpper := mul_le_mul_of_nonneg_left hmod.2 W.scalar_pos.le
  have hinv : C2⁻¹ = 2 * (2 * C2)⁻¹ := by field_simp
  rw [hinv] at hmodelLower
  constructor <;> nlinarith

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
