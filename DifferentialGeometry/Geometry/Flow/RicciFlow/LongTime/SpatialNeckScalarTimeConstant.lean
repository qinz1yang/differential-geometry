module

public import DifferentialGeometry.Geometry.Curvature.Bounds.MetricDerivatives
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Pullback
public import DifferentialGeometry.Geometry.Metric.BilinearPerturbation
public import DifferentialGeometry.Geometry.Neck.SpatialNormalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarDerivativeBounds
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Restriction

public section

set_option autoImplicit false

noncomputable section

open Set Bundle Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime


universe u

private theorem exists_spatial_neck_curvature_constants :
    ∃ B0 B2 : ℝ, 0 < B0 ∧ 0 < B2 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
        (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (eps : ℝ) (x : M),
        Neck.SpatialNeck g eps x →
        curvDerivNorm 0 g x ≤ B0 * metricScalarAt g x ∧
        curvDerivNorm 2 g x ≤ B2 * metricScalarAt g x ^ 2 := by
  let U : TopologicalSpace.Opens Neck.StaticCap.NeckCylinder := Neck.StaticCap.neckBuffer (1 : ℝ)
  let _ : TopologicalSpace U := inferInstance
  let _ : IsManifold Neck.CylinderModel ∞ U := inferInstance
  let _ : IsManifold Neck.CylinderModel 1 U := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold Neck.CylinderModel 2 U := IsManifold.of_le (n := ∞) (by decide)
  let _ : T2Space U := inferInstance
  let _ : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) := inferInstance
  let _ : CompleteSpace (EuclideanSpace ℝ (Fin 2) × ℝ) := inferInstance
  let G : SmoothRiemannianMetric Neck.CylinderModel U :=
    DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen U
  let K : Set U := Neck.StaticCap.neckClosedTest (1 : ℝ)
  have hK : IsCompact K := Neck.isCompact_neckClosedTest 1
  obtain ⟨B0, hB0, hb0⟩ :=
    exists_pos_bound_intrinsic_curvature_derivative_on_compact_of_metric_jets
      G hK 0 2 (Real.sqrt 3 + 1) (by norm_num) (by positivity)
  obtain ⟨B2, hB2, hb2⟩ :=
    exists_pos_bound_intrinsic_curvature_derivative_on_compact_of_metric_jets
      G hK 2 2 (Real.sqrt 3 + 1) (by norm_num) (by positivity)
  refine ⟨B0, B2, hB0, hB2, ?_⟩
  intro M _ _ _ _ g eps x nk
  let Q := metricScalarAt g x
  have hQ : 0 < Q := nk.Q_pos
  have heps : eps ≤ 1 / 11 := nk.eps_small.le
  have hinv : (4 : ℝ) ≤ eps⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ nk.eps_pos).mpr
    calc
      4 * eps ≤ 4 * (1 / 11) := mul_le_mul_of_nonneg_left heps (by norm_num)
      _ ≤ 1 := by norm_num
  have hfit : (1 : ℝ)⁻¹ + 1 ≤ eps⁻¹ := by
    calc
      (1 : ℝ)⁻¹ + 1 = 2 := by norm_num
      _ ≤ 4 := by norm_num
      _ ≤ eps⁻¹ := hinv
  have h4 : 4 ≤ ⌈eps⁻¹⌉₊ := by
    exact_mod_cast hinv.trans (Nat.le_ceil eps⁻¹)
  obtain ⟨V, Phi, hPhi, hjets⟩ := nk.exists_neckBuffer_pullback_bound hfit
  let _ : T2Space V := inferInstance
  let P : SmoothRiemannianMetric Neck.CylinderModel U :=
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g.restrictOpen V) Phi
  let gN : SmoothRiemannianMetric Neck.CylinderModel U := scaleMetric Q hQ P
  let z : U := ⟨(nk.center, 0), by
    change -(1 : ℝ)⁻¹ - 1 < 0 ∧ 0 < (1 : ℝ)⁻¹ + 1
    norm_num⟩
  have hzK : z ∈ K := by
    change (0 : ℝ) ∈ Icc (-(1 : ℝ)⁻¹) (1 : ℝ)⁻¹
    norm_num
  have herr (a : ℕ) (ha : a ≤ 4) : Convergence.metricDerivNorm a gN G G z ≤ eps :=
    hjets a (ha.trans h4) z
  have hequiv (v : TangentSpace Neck.CylinderModel z) :
      (2 : ℝ)⁻¹ * G.inner z v v ≤ gN.inner z v v ∧
        gN.inner z v v ≤ 2 * G.inner z v v := by
    have hhalf : Convergence.metricDerivNorm 0 gN G G z ≤ 1 / 2 :=
      (herr 0 (by norm_num)).trans (heps.trans (by norm_num))
    obtain ⟨hl, hu⟩ := inner_bounds_of_metricDerivNorm_le G gN z hhalf v
    have hn := metric_inner_self_nonneg G z v
    have hcoef : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
    rw [hcoef] at hl
    exact ⟨hl, hu.trans (mul_le_mul_of_nonneg_right (by norm_num) hn)⟩
  have hcov (a : ℕ) (ha : a ≤ 4) :
      Convergence.CovariantDerivative.Bounds.metricCovDerivNorm a gN G z ≤ Real.sqrt 3 + 1 := by
    have hself : Convergence.CovariantDerivative.Bounds.metricCovDerivNorm a G G z ≤ Real.sqrt 3 := by
      cases a with
      | zero =>
        rw [metricCovDerivNorm_self_zero]
        simp [Module.finrank_prod]
      | succ a =>
        rw [Convergence.CovariantDerivative.covNorm_self_succ]
        exact Real.sqrt_nonneg _
    have herror : Convergence.metricDerivNorm a gN G G z ≤ 1 :=
      (herr a ha).trans (heps.trans (by norm_num))
    exact (Convergence.CovariantDerivative.covNorm_le_add a gN G G z).trans (add_le_add hself herror)
  have hnorm (j : ℕ) : curvDerivNorm j gN z =
      Real.sqrt (normSq0S gN z (4 + j) (Convergence.CovariantDerivative.iterCov gN 4 (metricRm04 gN) j z)) := by
    unfold curvDerivNorm curvDerivNormSq
    rw [curvCovDeriv_normSq_eq]
  have h0 : curvDerivNorm 0 gN z ≤ B0 := by
    exact (hnorm 0).trans_le
      (hb0 gN z hzK hequiv (fun a ha => hcov a (ha.trans (by decide))))
  have h2 : curvDerivNorm 2 gN z ≤ B2 := by
    exact (hnorm 2).trans_le (hb2 gN z hzK hequiv hcov)
  have hzmap : (Phi z : M) = x := (hPhi z).trans nk.center_eq
  have hpull (j : ℕ) : curvDerivNorm j P z = curvDerivNorm j g x := by
    calc
      curvDerivNorm j P z = curvDerivNorm j (g.restrictOpen V) (Phi z) := by
        apply DifferentialGeometry.Geometry.Curvature.curvatureDerivativeNorm_pullbackMetricCross
      _ = curvDerivNorm j g (Phi z) := by
        apply curvDerivNorm_restrictOpen
      _ = curvDerivNorm j g x := congrArg (curvDerivNorm j g) hzmap
  have htransport (j : ℕ) : curvDerivNorm j gN z =
      curvDerivNorm j g x / (Q * Real.sqrt Q ^ j) := by
    have hscale : curvDerivNorm j gN z =
        curvDerivNorm j P z / (Q * Real.sqrt Q ^ j) := by
      apply curvDerivNorm_scaleMetric
    exact hscale.trans (congrArg (fun r : ℝ => r / (Q * Real.sqrt Q ^ j)) (hpull j))
  rw [htransport 0, pow_zero, mul_one] at h0
  rw [htransport 2, Real.sq_sqrt hQ.le] at h2
  refine ⟨(div_le_iff₀ hQ).mp h0, ?_⟩
  have hh := (div_le_iff₀ (mul_pos hQ hQ)).mp h2
  simpa only [pow_two, mul_assoc] using hh

private theorem spatial_neck_scalar_coefficient (B0 B2 Q : ℝ) :
    3 ^ 6 * (B2 * Q ^ 2) + 2 * (3 ^ 4 * (B0 * Q) ^ 2) =
      (3 ^ 6 * B2 + 2 * 3 ^ 4 * B0 ^ 2) * Q ^ 2 := by
  ring

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.Geometry.Neck

universe u

theorem exists_spatial_neck_scalar_time_constant :
    ∃ Cneck : ℝ, 0 < Cneck ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        {D : Analysis.TimeInterval.RealTimeInterval} (S : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
        IsSolutionOn S D → ∀ t : ℝ, t ∈ D.regular → ∀ (x : M) (eps : ℝ),
        SpatialNeck (S.metric t) eps x →
          |derivWithin (fun r => S.scalar r x) (Iic t) t| ≤ Cneck * S.scalar t x ^ 2 := by
  obtain ⟨B0, B2, hB0, hB2, hbound⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.exists_spatial_neck_curvature_constants.{u}
  refine ⟨3 ^ 6 * B2 + 2 * 3 ^ 4 * B0 ^ 2, by positivity, ?_⟩
  intro M _ _ _ _ _ D S hS t ht x eps nk
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 2 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let Q := S.scalar t x
  have hQ : 0 < Q := nk.Q_pos
  obtain ⟨hR0, hR2⟩ := hbound M (S.metric t) eps x nk
  change curvDerivNorm 0 (S.metric t) x ≤ B0 * Q at hR0
  change curvDerivNorm 2 (S.metric t) x ≤ B2 * Q ^ 2 at hR2
  have hzero : curvDerivNormSq 0 (S.metric t) x ≤ (B0 * Q) ^ 2 := by
    have hR0' : Real.sqrt (curvDerivNormSq 0 (S.metric t) x) ≤ B0 * Q := by
      simpa only [curvDerivNorm] using hR0
    have hnn : 0 ≤ curvDerivNormSq 0 (S.metric t) x := by
      simpa [curvDerivNormSq] using
        normSq0S_nonneg (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) (S.metric t) x (0 + 4)
          (curvCovDeriv (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) (S.metric t) 0 x)
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hB0.le hQ.le)).mpr hR0'
    rwa [Real.sq_sqrt hnn] at hsq
  have hsecond : curvDerivNormSq 2 (S.metric t) x ≤ (B2 * Q ^ 2) ^ 2 := by
    have hR2' : Real.sqrt (curvDerivNormSq 2 (S.metric t) x) ≤ B2 * Q ^ 2 := by
      simpa only [curvDerivNorm] using hR2
    have hnn : 0 ≤ curvDerivNormSq 2 (S.metric t) x := by
      simpa [curvDerivNormSq] using
        normSq0S_nonneg (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) (S.metric t) x (2 + 4)
          (curvCovDeriv (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) (S.metric t) 2 x)
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _)
      (mul_nonneg hB2.le (sq_nonneg Q))).mpr hR2'
    rwa [Real.sq_sqrt hnn] at hsq
  have hsd := abs_deriv_scalar_le_of_curvature_jets S hS ht x
    (B₀ := (B0 * Q) ^ 2) (B₂ := (B2 * Q ^ 2) ^ 2) hzero hsecond
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  rw [hdim] at hsd
  have hevol := scalar_curvature_evolution S hS ⟨t, ht⟩ x
  have hd := (hevol.hasDerivAt (D.regular_mem_nhds ht)).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Iic t)
  have hdWithinDeriv : derivWithin (fun r => S.scalar r x) (Iic t) t =
      deriv (fun s => S.scalar s x) t := by
    rw [hd]
    exact (hevol.hasDerivAt (D.regular_mem_nhds ht)).deriv.symm
  calc
    |derivWithin (fun r => S.scalar r x) (Iic t) t| = |deriv (fun s => S.scalar s x) t| := by
      rw [hdWithinDeriv]
    _ ≤ 3 ^ 6 * Real.sqrt ((B2 * Q ^ 2) ^ 2) + 2 * 3 ^ 4 * (B0 * Q) ^ 2 := hsd
    _ = (3 ^ 6 * B2 + 2 * 3 ^ 4 * B0 ^ 2) * Q ^ 2 := by
      rw [Real.sqrt_sq (mul_nonneg hB2.le (sq_nonneg Q))]
      calc
        3 ^ 6 * (B2 * Q ^ 2) + 2 * 3 ^ 4 * (B0 * Q) ^ 2 =
            3 ^ 6 * (B2 * Q ^ 2) + 2 * (3 ^ 4 * (B0 * Q) ^ 2) := by ring
        _ = (3 ^ 6 * B2 + 2 * 3 ^ 4 * B0 ^ 2) * Q ^ 2 :=
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.spatial_neck_scalar_coefficient B0 B2 Q
end DifferentialGeometry.RicciFlow.LongTime

end
