module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalHarnack
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.NonnegativeCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Energy.Inequality
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
public import DifferentialGeometry.Geometry.Metric.Tensor.CompactBounds
import all Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimInstance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KappaSeedFrontierConsolidation
public import DifferentialGeometry.Topology.Sphere.SphereSimplyConnected
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
public import DifferentialGeometry.Geometry.Comparison.Volume.EuclideanUnitBall
public import DifferentialGeometry.Geometry.Metric.Distance.EuclideanBall

@[expose] public section

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter _root_.Manifold Set
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology RealInnerProductSpace

abbrev RoundSphereShrinkSpace := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

local instance : ConnectedSpace RoundSphereShrinkSpace :=
  Subtype.connectedSpace
    (isConnected_sphere (E := EuclideanSpace ℝ (Fin 4))
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one)

abbrev roundSphereShrinkFlowMetric : SmoothRiemannianMetric (𝓡 3) RoundSphereShrinkSpace :=
  Geometry.roundSphereShrinkerMetric (A := EuclideanSpace ℝ (Fin 4)) (n := 3) (by decide)

abbrev roundSphereShrinkFlowPotential : C^∞⟮𝓡 3, RoundSphereShrinkSpace; ℝ⟯ :=
  Geometry.roundSphereShrinkerPotential (A := EuclideanSpace ℝ (Fin 4)) (n := 3)

abbrev roundSphereShrinkFlowComplete :
    RiemannianMetricComplete (I := 𝓡 3) roundSphereShrinkFlowMetric :=
  Geometry.roundSphereShrinkerMetric_complete (A := EuclideanSpace ℝ (Fin 4)) (n := 3) (by decide)

abbrev roundSphereShrinkFlowSoliton :
    Geometry.gradientRicciSoliton (I := 𝓡 3) roundSphereShrinkFlowMetric
      roundSphereShrinkFlowPotential 1 :=
  Geometry.gradientRicciSoliton_roundSphere (A := EuclideanSpace ℝ (Fin 4)) (n := 3) (by decide)

theorem roundSphereShrinkFlow_domain :
    DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier ⊆ Soliton.canonicalTimeDomain 1 := by
  intro t ht
  rw [Soliton.mem_canonicalTimeDomain_iff]
  simp only [one_mul]
  simp only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, Set.mem_Iic] at ht
  linarith

abbrev roundSphereShrinkFlow :
    PointedFlowData.{0, 0, 0} (I := 𝓡 3) DifferentialGeometry.Geometry.Neck.ancientTimeInterval where
  M := RoundSphereShrinkSpace
  basepoint := ⟨EuclideanSpace.single 0 1, by simp⟩
  S := Soliton.canonicalSolutionOn roundSphereShrinkFlowMetric roundSphereShrinkFlowPotential 1
    roundSphereShrinkFlowComplete roundSphereShrinkFlowSoliton
  isSolution := Soliton.canonicalSolutionOn_isSolutionOn roundSphereShrinkFlowMetric
    roundSphereShrinkFlowPotential 1 roundSphereShrinkFlowComplete roundSphereShrinkFlowSoliton
    DifferentialGeometry.Geometry.Neck.ancientTimeInterval roundSphereShrinkFlow_domain

theorem roundSphereShrinkFlow_metric_zero :
    roundSphereShrinkFlow.S.metric 0 = roundSphereShrinkFlowMetric :=
  Soliton.canonicalSolutionOn_metric_zero _ _ _ _ _

theorem roundSphereShrinkFlow_scalar_zero (x : RoundSphereShrinkSpace) :
    roundSphereShrinkFlow.S.scalar 0 x = (3 / 2 : ℝ) := by
  have h : roundSphereShrinkFlow.S.scalar 0 x =
      metricScalarAt (I := 𝓡 3) (roundSphereShrinkFlow.S.metric 0) x := rfl
  rw [h, roundSphereShrinkFlow_metric_zero]
  exact Geometry.roundSphereShrinkerMetric_scalarCurvature
    (A := EuclideanSpace ℝ (Fin 4)) (n := 3) (by decide) x

theorem roundSphereShrinkFlow_complete (t : ℝ) (ht : t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier) :
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := 𝓡 3) (roundSphereShrinkFlow.atTime (I := 𝓡 3) t) := by
  have h : RiemannianMetricComplete (I := 𝓡 3) (roundSphereShrinkFlow.S.metric t) :=
    Soliton.canonicalSolutionOn_complete roundSphereShrinkFlowMetric roundSphereShrinkFlowPotential
      1 roundSphereShrinkFlowComplete roundSphereShrinkFlowSoliton DifferentialGeometry.Geometry.Neck.ancientTimeInterval
      roundSphereShrinkFlow_domain ht
  exact h.complete

theorem roundSphereShrinkFlow_notFlat : PointedFlowNotFlat (I := 𝓡 3) roundSphereShrinkFlow := by
  refine pointedFlowNotFlat_of_scalar_ne_zero roundSphereShrinkFlow (t := 0) ?_
    roundSphereShrinkFlow.basepoint ?_
  · simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, Set.mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0)
  · change metricScalarAt (I := 𝓡 3) (roundSphereShrinkFlow.S.metric 0)
        roundSphereShrinkFlow.basepoint ≠ 0
    rw [roundSphereShrinkFlow_metric_zero,
      Geometry.roundSphereShrinkerMetric_scalarCurvature (A := EuclideanSpace ℝ (Fin 4))
        (n := 3) (by decide) roundSphereShrinkFlow.basepoint]
    norm_num

theorem roundSphereShrinkFlow_rmNormSq_ne_zero :
    roundSphereShrinkFlow.rmNormSq (I := 𝓡 3) 0 roundSphereShrinkFlow.basepoint ≠ 0 := by
  intro hzero
  have hscalar : roundSphereShrinkFlow.S.scalar 0 roundSphereShrinkFlow.basepoint = 0 := by
    change metricScalarAt (I := 𝓡 3) (roundSphereShrinkFlow.S.metric 0)
      roundSphereShrinkFlow.basepoint = 0
    have hbound := DifferentialGeometry.Geometry.Curvature.scalar_abs_le_rm (I := 𝓡 3)
      (M := RoundSphereShrinkSpace) (roundSphereShrinkFlow.S.metric 0)
      roundSphereShrinkFlow.basepoint
    have hrw : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := 𝓡 3)
        (roundSphereShrinkFlow.S.metric 0) roundSphereShrinkFlow.basepoint 4
        (metricRm04At (I := 𝓡 3) (M := RoundSphereShrinkSpace)
          (roundSphereShrinkFlow.S.metric 0) roundSphereShrinkFlow.basepoint)) = 0 := by
      have hz : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := 𝓡 3)
          (roundSphereShrinkFlow.S.metric 0) roundSphereShrinkFlow.basepoint 4
          (metricRm04At (I := 𝓡 3) (M := RoundSphereShrinkSpace)
            (roundSphereShrinkFlow.S.metric 0) roundSphereShrinkFlow.basepoint) = 0 := by
        simpa only [PointedFlowData.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
          metricRm04_apply] using hzero
      rw [hz, Real.sqrt_zero]
    rw [hrw, mul_zero] at hbound
    exact abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _))
  rw [roundSphereShrinkFlow_scalar_zero] at hscalar
  norm_num at hscalar

private theorem exterior_quad_nonneg {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ} (V W : Fin n → F)
    (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j *
      (⟪W i, W j⟫ * ⟪V i, V j⟫ - ⟪V i, W j⟫ * ⟪W i, V j⟫) := by
  have key :
      ∑ i, ∑ j, c i * c j *
          (⟪W i, W j⟫ * ⟪V i, V j⟫ - ⟪V i, W j⟫ * ⟪W i, V j⟫) =
        ⟪∑ i, c i • exteriorPower.ιMulti ℝ 2 ![V i, W i],
          ∑ j, c j • exteriorPower.ιMulti ℝ 2 ![V j, W j]⟫ := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_left, real_inner_smul_right,
      exteriorPower.inner_ιMulti_ιMulti, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [key]
  exact real_inner_self_nonneg

private abbrev roundSphereShrinkUnitMetric : SmoothRiemannianMetric (𝓡 3) RoundSphereShrinkSpace :=
  Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)

private theorem roundSphereShrinkUnitMetric_quad_nonneg (y : RoundSphereShrinkSpace) (n : ℕ)
    (c : Fin n → ℝ) (v w : Fin n → TangentSpace (𝓡 3) y) :
    0 ≤ ∑ i, ∑ j, c i * c j *
      metricRm04StandardAt (I := 𝓡 3) roundSphereShrinkUnitMetric y (v i) (w i) (w j) (v j) := by
  have hsec : ∀ X Y : TangentSpace (𝓡 3) y,
      metricRm04StandardAt (I := 𝓡 3) roundSphereShrinkUnitMetric y X Y Y X =
        (1 : ℝ) * (roundSphereShrinkUnitMetric.inner y X X *
          roundSphereShrinkUnitMetric.inner y Y Y -
          roundSphereShrinkUnitMetric.inner y X Y *
          roundSphereShrinkUnitMetric.inner y X Y) := by
    intro X Y
    rw [one_mul]
    exact Geometry.roundMetric_sec_value (E := EuclideanSpace ℝ (Fin 4)) (n := 3) y X Y
  have hfull := metricRm_of_sec (I := 𝓡 3) roundSphereShrinkUnitMetric y 1 hsec
  have hterm (i j : Fin n) :
      metricRm04StandardAt (I := 𝓡 3) roundSphereShrinkUnitMetric y
          (v i) (w i) (w j) (v j) =
        ⟪Geometry.dIncl (n := 3) y (w i), Geometry.dIncl (n := 3) y (w j)⟫ *
          ⟪Geometry.dIncl (n := 3) y (v i), Geometry.dIncl (n := 3) y (v j)⟫ -
          ⟪Geometry.dIncl (n := 3) y (v i), Geometry.dIncl (n := 3) y (w j)⟫ *
            ⟪Geometry.dIncl (n := 3) y (w i), Geometry.dIncl (n := 3) y (v j)⟫ := by
    rw [hfull (v i) (w i) (w j) (v j)]
    simp only [one_mul, Geometry.roundMetric_inner]
  simp_rw [hterm]
  exact exterior_quad_nonneg (fun i => Geometry.dIncl (n := 3) y (v i))
    (fun i => Geometry.dIncl (n := 3) y (w i)) c

theorem roundSphereShrinkMetric_curvatureOperatorNonnegative (y : RoundSphereShrinkSpace) :
    metricAlgebraicCurvatureTensorAt (I := 𝓡 3) roundSphereShrinkFlowMetric y ∈
      algebraicCurvatureOperatorNonnegativeCone (I := 𝓡 3) (M := RoundSphereShrinkSpace) := by
  rw [metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff]
  intro n c v w
  have hg : roundSphereShrinkFlowMetric = scaleMetric (I := 𝓡 3)
      (Geometry.roundSphereShrinkerRadius 3 ^ 2)
      (sq_pos_of_pos (Geometry.roundSphereShrinkerRadius_pos (by decide : 2 ≤ 3)))
      roundSphereShrinkUnitMetric := rfl
  simp_rw [hg, DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale]
  rw [show (∑ i, ∑ j, c i * c j *
        (Geometry.roundSphereShrinkerRadius 3 ^ 2 *
          metricRm04StandardAt (I := 𝓡 3) roundSphereShrinkUnitMetric y
            (v i) (w i) (w j) (v j))) =
      Geometry.roundSphereShrinkerRadius 3 ^ 2 * ∑ i, ∑ j, c i * c j *
        metricRm04StandardAt (I := 𝓡 3) roundSphereShrinkUnitMetric y
          (v i) (w i) (w j) (v j) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring]
  exact mul_nonneg
    (le_of_lt (sq_pos_of_pos (Geometry.roundSphereShrinkerRadius_pos (by decide : 2 ≤ 3))))
    (roundSphereShrinkUnitMetric_quad_nonneg y n c v w)

theorem roundSphereShrinkFlow_nonnegativeCurvatureOperator (t : ℝ)
    (ht : t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier) :
    PointedFlowNonnegativeCurvatureOperator (I := 𝓡 3) roundSphereShrinkFlow t := by
  intro x n c v w
  have htD : t ∈ Soliton.canonicalTimeDomain 1 := roundSphereShrinkFlow_domain ht
  have hconeT := Soliton.canonicalMetric_curvatureOperator_nonnegative roundSphereShrinkFlowMetric
    roundSphereShrinkFlowPotential 1 roundSphereShrinkFlowComplete roundSphereShrinkFlowSoliton
    roundSphereShrinkMetric_curvatureOperatorNonnegative htD x
  have hquad := (mem_algebraicCurvatureOperatorNonnegativeCone.mp hconeT) n c v w
  have hmetric : roundSphereShrinkFlow.S.metric t =
      Soliton.canonicalMetric roundSphereShrinkFlowMetric roundSphereShrinkFlowPotential 1
        roundSphereShrinkFlowComplete roundSphereShrinkFlowSoliton htD := by
    rw [Soliton.canonicalSolutionOn_metric]
    exact Soliton.canonicalMetricFamily_eq roundSphereShrinkFlowMetric
      roundSphereShrinkFlowPotential 1 roundSphereShrinkFlowComplete
      roundSphereShrinkFlowSoliton htD
  simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04]
  rw [hmetric]
  simpa only [algebraicCurvatureOperatorQuadraticEval, tensor04StandardAt_apply,
    metricAlgebraicCurvatureTensorAt_coe, metricRm04_apply] using hquad

private theorem normSq0S_metricRm04At_scaleMetric (c : ℝ) (hc : 0 < c)
    (x : RoundSphereShrinkSpace) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := 𝓡 3)
        (scaleMetric (I := 𝓡 3) c hc roundSphereShrinkFlowMetric) x 4
        (metricRm04At (I := 𝓡 3) (M := RoundSphereShrinkSpace)
          (scaleMetric (I := 𝓡 3) c hc roundSphereShrinkFlowMetric) x) =
      (c⁻¹) ^ 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := 𝓡 3) roundSphereShrinkFlowMetric x 4
        (metricRm04At (I := 𝓡 3) (M := RoundSphereShrinkSpace) roundSphereShrinkFlowMetric x) := by
  simp only [← metricRm04_apply]
  rw [metricRm_scale, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_smul, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_scale]
  field_simp

theorem roundSphereShrinkFlow_curvature_bound :
    ∀ a b : ℝ, Set.Icc a b ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier →
      ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : RoundSphereShrinkSpace,
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := 𝓡 3) (roundSphereShrinkFlow.S.metric t) x 4
          (roundSphereShrinkFlow.S.rm04 t x) ≤ C := by
  have : IsManifold (𝓡 3) (∞ : WithTop ℕ∞) RoundSphereShrinkSpace := inferInstance
  have : T2Space RoundSphereShrinkSpace := inferInstance
  intro a b hab
  by_cases hle : a ≤ b
  · have hble : b ≤ 0 := by
      have h := hab (Set.mem_Icc.mpr ⟨hle, le_rfl⟩)
      simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, Set.mem_Iic] using h
    obtain ⟨B, hBpos, hB⟩ := DifferentialGeometry.Geometry.Metric.Tensor.exists_pos_bound_norm_on_compact
      (I := 𝓡 3) (M := RoundSphereShrinkSpace) roundSphereShrinkFlowMetric
      (metricRm04 (I := 𝓡 3) (M := RoundSphereShrinkSpace) roundSphereShrinkFlowMetric)
      (isCompact_univ)
    refine ⟨(1 - 1 * b)⁻¹ ^ 2 * B ^ 2, fun t ht x => ?_⟩
    have htc : t ∈ Soliton.canonicalTimeDomain 1 :=
      roundSphereShrinkFlow_domain (hab ht)
    have htpos : (0 : ℝ) < 1 - 1 * t := Soliton.mem_canonicalTimeDomain_iff.mp htc
    have hb0 : (0 : ℝ) < 1 - 1 * b := by linarith only [hble]
    set Phi := Soliton.canonicalFlowDiffeomorph (I := 𝓡 3) roundSphereShrinkFlowMetric
      roundSphereShrinkFlowPotential 1 roundSphereShrinkFlowComplete roundSphereShrinkFlowSoliton
      (Soliton.canonicalFlowParameter 1 t) with hPhi
    have hmetric : roundSphereShrinkFlow.S.metric t =
        DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := 𝓡 3)
          (scaleMetric (I := 𝓡 3) (1 - 1 * t) htpos roundSphereShrinkFlowMetric) Phi := by
      rw [Soliton.canonicalSolutionOn_metric,
        Soliton.canonicalMetricFamily_eq roundSphereShrinkFlowMetric roundSphereShrinkFlowPotential 1
          roundSphereShrinkFlowComplete roundSphereShrinkFlowSoliton htc]
      simp only [Soliton.canonicalMetric]
      rw [← hPhi]
    set N : ℝ := DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := 𝓡 3) roundSphereShrinkFlowMetric (Phi x) 4
      (metricRm04At (I := 𝓡 3) (M := RoundSphereShrinkSpace) roundSphereShrinkFlowMetric
        (Phi x)) with hN
    have hboundPhi : N ≤ B ^ 2 := by
      have hs : Real.sqrt N ≤ B := by
        simpa only [hN, metricRm04_apply] using hB (Phi x) (Set.mem_univ (Phi x))
      have hnn : 0 ≤ N := by
        rw [hN]
        exact normSq0S_nonneg (I := 𝓡 3) roundSphereShrinkFlowMetric (Phi x) 4 _
      have hz : Real.sqrt N ^ 2 ≤ B ^ 2 := by
        simpa only [pow_two] using mul_self_le_mul_self (Real.sqrt_nonneg N) hs
      rwa [Real.sq_sqrt hnn] at hz
    have hcoef : (1 - 1 * t)⁻¹ ^ 2 ≤ (1 - 1 * b)⁻¹ ^ 2 := by
      have h1 : (1 - 1 * t)⁻¹ ≤ (1 - 1 * b)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div]
        exact one_div_le_one_div_of_le hb0 (by linarith only [ht.2])
      have h2 := mul_self_le_mul_self (inv_nonneg.mpr htpos.le) h1
      simpa only [pow_two] using h2
    have hmain : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := 𝓡 3) (roundSphereShrinkFlow.S.metric t) x 4
        (roundSphereShrinkFlow.S.rm04 t x) = (1 - 1 * t)⁻¹ ^ 2 * N := by
      simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04]
      rw [hmetric, ← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric, metricRm04_apply,
        DifferentialGeometry.Geometry.Metric.Convergence.Naturality.riemannNormSq_cross, normSq0S_metricRm04At_scaleMetric, hN]
    rw [hmain]
    calc (1 - 1 * t)⁻¹ ^ 2 * N
        ≤ (1 - 1 * t)⁻¹ ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hboundPhi (sq_nonneg _)
      _ ≤ (1 - 1 * b)⁻¹ ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  · refine ⟨0, fun t ht x => ?_⟩
    exact absurd (le_trans ht.1 ht.2) hle

theorem roundSphereShrinkFlow_traceHarnack (t : ℝ) (ht : t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier)
    (x : RoundSphereShrinkSpace) (V : TangentSpace (𝓡 3) x) :
    0 ≤ derivWithin (fun s : ℝ => roundSphereShrinkFlow.S.scalar s x)
          DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier t +
      2 * (roundSphereShrinkFlow.S.metric t).inner x
        (DifferentialGeometry.Geometry.Operator.Family.gradientAt (I := 𝓡 3) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := 𝓡 3) roundSphereShrinkFlow.S) t
          (roundSphereShrinkFlow.S.scalar t) x) V +
      2 * metricRicci (I := 𝓡 3) (M := RoundSphereShrinkSpace)
        (roundSphereShrinkFlow.S.metric t) x (vec2 V V) := by
  have hcomplete : ∀ s ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier,
      RiemannianMetricComplete (I := 𝓡 3) (roundSphereShrinkFlow.S.metric s) :=
    fun s hs => Soliton.canonicalSolutionOn_complete roundSphereShrinkFlowMetric
      roundSphereShrinkFlowPotential 1 roundSphereShrinkFlowComplete roundSphereShrinkFlowSoliton
      DifferentialGeometry.Geometry.Neck.ancientTimeInterval roundSphereShrinkFlow_domain hs
  have hR : ∀ s ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier, ∀ y : RoundSphereShrinkSpace,
      metricAlgebraicCurvatureTensorAt (I := 𝓡 3) (roundSphereShrinkFlow.S.metric s) y ∈
        algebraicCurvatureOperatorNonnegativeCone (I := 𝓡 3)
          (M := RoundSphereShrinkSpace) := by
    intro s hs y
    have hsC : s ∈ Soliton.canonicalTimeDomain 1 := roundSphereShrinkFlow_domain hs
    have hmetric : roundSphereShrinkFlow.S.metric s =
        Soliton.canonicalMetric roundSphereShrinkFlowMetric roundSphereShrinkFlowPotential 1
          roundSphereShrinkFlowComplete roundSphereShrinkFlowSoliton hsC := by
      rw [Soliton.canonicalSolutionOn_metric,
        Soliton.canonicalMetricFamily_eq roundSphereShrinkFlowMetric roundSphereShrinkFlowPotential
          1 roundSphereShrinkFlowComplete roundSphereShrinkFlowSoliton hsC]
    rw [hmetric]
    exact Soliton.canonicalMetric_curvatureOperator_nonnegative roundSphereShrinkFlowMetric
      roundSphereShrinkFlowPotential 1 roundSphereShrinkFlowComplete roundSphereShrinkFlowSoliton
      roundSphereShrinkMetric_curvatureOperatorNonnegative hsC y
  by_cases ht0 : t = 0
  · subst t
    exact hamilton_ancient_trace_harnack_at_terminal roundSphereShrinkFlow.S
      roundSphereShrinkFlow.isSolution DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular
      hcomplete (fun a b hab => roundSphereShrinkFlow_curvature_bound a b hab)
      (fun s hs y => hR s hs y) x V
  · have htneg : t < 0 := lt_of_le_of_ne
      (by simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, Set.mem_Iic] using ht) ht0
    have htreg : t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := by
      simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, Set.mem_Iio] using htneg
    rw [derivWithin_of_mem_nhds (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_mem_nhds htreg)]
    apply hamilton_ancient_trace_harnack roundSphereShrinkFlow.S roundSphereShrinkFlow.isSolution
      (fun s hs => hcomplete s (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_subset hs))
      (fun a b hab => roundSphereShrinkFlow_curvature_bound a b
        (hab.trans DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_subset))
      (fun s hs y => hR s (DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular_subset hs) y) _ x V
    intro s hs
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, Set.mem_Iio] using hs.trans_lt htneg

theorem roundSphereShrinkFlow_kLim_iff_noncollapsed {kappa : ℝ} (hkappa : 0 < kappa) :
    KLim (I := 𝓡 3) kappa roundSphereShrinkFlow ↔
      PointedFlowNoncollapsedAllScales (I := 𝓡 3) roundSphereShrinkFlow kappa := by
  constructor
  · intro hK
    exact hK.noncollapsed
  · intro hnc
    exact
      { dimension_ge_two := by norm_num [finrank_euclideanSpace_fin, Fintype.card_fin]
        kappa_pos := hkappa
        carrier_eq := rfl
        regular_eq := rfl
        connected := inferInstance
        complete := roundSphereShrinkFlow_complete
        nonnegativeCurvatureOperator := roundSphereShrinkFlow_nonnegativeCurvatureOperator
        noncollapsed := hnc
        notFlat := roundSphereShrinkFlow_notFlat
        traceHarnack := roundSphereShrinkFlow_traceHarnack }

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter _root_.Manifold Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance harnackInputTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance harnackInputCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance harnackInputSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
local instance harnackInputC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance harnackInputT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2
private local instance harnackInputSigma {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SigmaCompactSpace F.M := F.sigmaCompact
private local instance harnackInputTangentT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space (TangentBundle I F.M) :=
  F.t2TangentBundle
private local instance harnackInputMeasurable {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : MeasurableSpace F.M := borel F.M
private local instance harnackInputBorel {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : BorelSpace F.M := ⟨rfl⟩

namespace KLim

omit [I.Boundaryless] in
theorem exists_pos_scalar_three {D : Analysis.TimeInterval.RealTimeInterval}
    {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa : ℝ}
    (hK : KLim (I := I) kappa F) (hdim : Module.finrank ℝ E = 3) :
    ∃ x : F.M, 0 < F.S.scalar 0 x := by
  obtain ⟨t, ht, x, hx⟩ := hK.notFlat
  have ht' : t ≤ 0 := by simpa only [hK.carrier_eq, Set.mem_Iic] using ht
  have hle := KLim.rmNormSq_le_of_terminal_scalar_le F hK hdim ht' x le_rfl
  have hpos : 0 < 3 * F.S.scalar 0 x ^ 2 :=
    lt_of_lt_of_le (lt_of_le_of_ne
      (normSq0S_nonneg (I := I) (F.S.metric t) x 4 (F.S.rm04 t x)) (Ne.symm hx)) hle
  have hs2 : 0 < F.S.scalar 0 x ^ 2 :=
    (mul_pos_iff.mp hpos).elim (fun h => h.2) (fun h => absurd h.1 (by norm_num))
  exact ⟨x, lt_of_le_of_ne (hK.scalar_nonneg le_rfl x) (Ne.symm (sq_pos_iff.mp hs2))⟩

end KLim

theorem le_euclideanUnitBallVolume_three_of_kLim (hdim : Module.finrank ℝ E = 3)
    {D : Analysis.TimeInterval.RealTimeInterval} {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa : ℝ}
    (hK : KLim (I := I) kappa F) :
    ENNReal.ofReal kappa ≤ DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let _ : ConnectedSpace F.M := hK.connected
  have hzero : (0 : ℝ) ∈ D.carrier := by
    simpa only [hK.carrier_eq, Set.mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0)
  have hcomplete : RiemannianMetricComplete (I := I) (F.S.metric 0) :=
    ⟨hK.complete 0 hzero⟩
  have hRic : DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBoundedBelow (I := I) (F.S.metric 0) 0 := by
    intro z v
    rw [zero_mul, ← metricRicciAt_apply_eq_ricciTensor]
    apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (I := I) (F.S.metric 0) z).mpr
    intro n c u w
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
      hK.nonnegativeCurvatureOperator 0 hzero z n c u w
  obtain ⟨x, hxpos⟩ := KLim.exists_pos_scalar_three (I := I) hK hdim
  have hxdist : (riemannianEDistOf (I := I) (F.S.metric 0) x x).toReal < (1 : ℝ) := by
    rw [riemannianEDistOf_self, ENNReal.toReal_zero]
    norm_num
  obtain ⟨w, _hw, _hsigma, hs, hQw, _hweight, hlocal⟩ :=
    DifferentialGeometry.Geometry.Metric.Distance.exists_anchoredScalarSpatialPointSelection (I := I) (F.S.metric 0) hcomplete x
      (D := 1) (by norm_num) x hxdist hxpos
  let sigma : ℝ := 1 + 1 - (riemannianEDistOf (I := I) (F.S.metric 0) x w).toReal
  let s : ℝ := (1 - 1 / Real.sqrt 2) * sigma
  let Q : ℝ := F.S.scalar 0 w
  change 0 < s at hs
  change 0 < Q at hQw
  change ∀ z : F.M, riemannianEDistOf (I := I) (F.S.metric 0) w z <
    ENNReal.ofReal s → F.S.scalar 0 z ≤ 2 * Q at hlocal
  let r : ℝ := min s (1 / Real.sqrt (Real.sqrt (12 * Q ^ 2 + 1)))
  have hroot : 0 < Real.sqrt (Real.sqrt (12 * Q ^ 2 + 1)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith [sq_nonneg Q]))
  have hr : 0 < r := lt_min hs (one_div_pos.mpr hroot)
  have hden : (0 : ℝ) < 12 * Q ^ 2 + 1 := by linarith [sq_nonneg Q]
  have ha4 : (Real.sqrt (Real.sqrt (12 * Q ^ 2 + 1))) ^ 4 = 12 * Q ^ 2 + 1 := by
    rw [show (Real.sqrt (Real.sqrt (12 * Q ^ 2 + 1))) ^ 4 =
      ((Real.sqrt (Real.sqrt (12 * Q ^ 2 + 1))) ^ 2) ^ 2 by ring]
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hden.le]
  have hr4 : r ^ 4 ≤ 1 / (12 * Q ^ 2 + 1) := by
    calc r ^ 4 ≤ (1 / Real.sqrt (Real.sqrt (12 * Q ^ 2 + 1))) ^ 4 :=
          pow_le_pow_left₀ hr.le (min_le_right _ _) 4
      _ = 1 / (12 * Q ^ 2 + 1) := by rw [div_pow, one_pow, ha4]
  let B : Noncollapsing.FlowMetricBall F.S ⟨0, hzero⟩ := Noncollapsing.FlowMetricBall.mk w r hr
  have hcontrol : B.IsSpatiallyRmControlled := by
    intro z hz
    have hzs : riemannianEDistOf (I := I) (F.S.metric 0) w z < ENNReal.ofReal s :=
      lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    have hz2 : F.S.scalar 0 z ≤ 2 * Q := hlocal z hzs
    have hrm : F.rmNormSq (I := I) 0 z ≤ 12 * Q ^ 2 := by
      have h := KLim.rmNormSq_le_of_terminal_scalar_le F hK hdim (le_rfl : (0 : ℝ) ≤ 0) z hz2
      nlinarith [h]
    have hrmnn : 0 ≤ F.rmNormSq (I := I) 0 z :=
      normSq0S_nonneg (I := I) (F.S.metric 0) z 4 (F.S.rm04 0 z)
    have hprod := mul_le_mul hr4 hrm hrmnn (le_of_lt (div_pos one_pos hden))
    have hfinal : (1 / (12 * Q ^ 2 + 1)) * (12 * Q ^ 2) ≤ 1 := by
      rw [div_mul_eq_mul_div]
      rw [div_le_one hden]
      linarith
    change r ^ 4 * F.rmNormSq (I := I) 0 z ≤ 1
    linarith [hprod, hfinal]
  have hnc := (hK.noncollapsed ⟨0, hzero⟩ B hcontrol).2
  have hbishop := (DifferentialGeometry.Geometry.Comparison.Volume.riemannianBallOf_volume_bishop_nonnegative (I := I)
    (g := F.S.metric 0) hcomplete hRic w).2 r hr
  have hBvol : B.volume = riemannianVolumeMeasure (I := I) (M := F.M)
      (F.S.metric 0) (riemannianBallOf (I := I) (F.S.metric 0) w r) := by
    dsimp only [B]
    simp only [Noncollapsing.FlowMetricBall.volume, Noncollapsing.FlowMetricBall.set, Noncollapsing.FlowMetricBall.setAt,
      Analysis.Integration.Measure.Family.volumeMeasureOn_eq_metric, riemannianBallOf]
  rw [hdim, hBvol] at hnc
  rw [hdim] at hbishop
  have hcn : ENNReal.ofReal r ^ 3 * ENNReal.ofReal kappa ≤
      ENNReal.ofReal r ^ 3 * DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 := by
    have h1 : ENNReal.ofReal (r ^ 3) = ENNReal.ofReal r ^ 3 := ENNReal.ofReal_pow hr.le 3
    calc ENNReal.ofReal r ^ 3 * ENNReal.ofReal kappa
        = ENNReal.ofReal kappa * ENNReal.ofReal r ^ 3 := mul_comm _ _
      _ ≤ riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric 0)
            (riemannianBallOf (I := I) (F.S.metric 0) w r) := hnc
      _ ≤ DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 * ENNReal.ofReal (r ^ 3) := hbishop
      _ = ENNReal.ofReal r ^ 3 * DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 := by rw [h1, mul_comm]
  have hr3 : ENNReal.ofReal r ^ 3 ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'
  have hr3top : ENNReal.ofReal r ^ 3 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  exact (ENNReal.mul_le_mul_iff_right hr3 hr3top).1 hcn

theorem not_kLim_of_euclideanUnitBallVolume_three_lt (hdim : Module.finrank ℝ E = 3)
    {D : Analysis.TimeInterval.RealTimeInterval} {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa : ℝ}
    (hvol : DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 < ENNReal.ofReal kappa) :
    ¬ KLim (I := I) kappa F :=
  fun hK => not_le.mpr hvol (le_euclideanUnitBallVolume_three_of_kLim (I := I) hdim hK)

theorem kLimSeedVolumeBound_of_euclideanUnitBallVolume_three_lt (hdim : Module.finrank ℝ E = 3)
    {kappa : ℝ} (hvol : DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 < ENNReal.ofReal kappa) :
    KLimSeedVolumeBound.{u, uE, uH} (I := I) kappa :=
  ⟨1, one_pos, fun _D _F hK _ _ =>
    absurd hK (not_kLim_of_euclideanUnitBallVolume_three_lt (I := I) hdim hvol)⟩

theorem kLimAnchoredScalarBound_of_euclideanUnitBallVolume_three_lt
    (hdim : Module.finrank ℝ E = 3) {kappa : ℝ}
    (hvol : DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 < ENNReal.ofReal kappa) :
    KLimAnchoredScalarBound.{u, uE, uH} (I := I) kappa :=
  fun _ _ _ _ =>
    ⟨1, one_pos, fun _T _F hK _ _ _ _ =>
      absurd hK (not_kLim_of_euclideanUnitBallVolume_three_lt (I := I) hdim hvol)⟩

theorem kLimHarnackCollapseBound_of_euclideanUnitBallVolume_three_lt
    (hdim : Module.finrank ℝ E = 3) {kappa : ℝ}
    (hvol : DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 < ENNReal.ofReal kappa) :
    KLimHarnackCollapseBound.{u, uE, uH} (I := I) kappa :=
  ⟨kLimSeedVolumeBound_of_euclideanUnitBallVolume_three_lt (I := I) hdim hvol,
    kLimAnchoredScalarBound_of_euclideanUnitBallVolume_three_lt (I := I) hdim hvol⟩

def KLimHarnackCollapseInput (kappa : ℝ) : Prop :=
  (0 < kappa ∧ ENNReal.ofReal kappa ≤ DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E)) →
    KLimSeedAncientLimit.{u, uE, uH} (I := I) kappa ∧
      KLimAlmostAncientCollapse.{u, uE, uH} (I := I) kappa

theorem kLimHarnackCollapseBound_of_input (hdim : Module.finrank ℝ E = 3) {kappa : ℝ}
    (h : KLimHarnackCollapseInput.{u, uE, uH} (I := I) kappa) :
    KLimHarnackCollapseBound.{u, uE, uH} (I := I) kappa := by
  by_cases hpos : 0 < kappa
  · by_cases hle : ENNReal.ofReal kappa ≤ DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E)
    · obtain ⟨hseed, hcollapse⟩ := h ⟨hpos, hle⟩
      exact kLimHarnackCollapseBound_of_seedAncientLimit_and_almostAncientCollapse
        (I := I) hdim hseed hcollapse
    · have hvol : DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 < ENNReal.ofReal kappa := by
        rw [hdim] at hle
        exact lt_of_not_ge hle
      exact kLimHarnackCollapseBound_of_euclideanUnitBallVolume_three_lt (I := I) hdim hvol
  · exact kLimHarnackCollapseBound_of_nonpos (I := I) hdim (not_lt.mp hpos)

omit [I.Boundaryless] in
theorem kLimHarnackCollapseInput_of_seedAncientLimit_and_almostAncientCollapse
    {kappa : ℝ}
    (hseed : KLimSeedAncientLimit.{u, uE, uH} (I := I) kappa)
    (hcollapse : KLimAlmostAncientCollapse.{u, uE, uH} (I := I) kappa) :
    KLimHarnackCollapseInput.{u, uE, uH} (I := I) kappa :=
  fun _ => ⟨hseed, hcollapse⟩

omit [I.Boundaryless] in
theorem kLimHarnackCollapseInput_of_nonpos {kappa : ℝ} (h : kappa ≤ 0) :
    KLimHarnackCollapseInput.{u, uE, uH} (I := I) kappa :=
  fun hrange => absurd hrange.1 (not_lt.mpr h)

omit [I.Boundaryless] in
theorem kLimHarnackCollapseInput_of_euclideanUnitBallVolume_lt {kappa : ℝ}
    (hvol : DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) < ENNReal.ofReal kappa) :
    KLimHarnackCollapseInput.{u, uE, uH} (I := I) kappa :=
  fun hrange => absurd hrange.2 (not_le.mpr hvol)

abbrev roundShrinkingSphereFlow :
    PointedFlowData.{0, 0, 0} (I := 𝓡 3) DifferentialGeometry.Geometry.Neck.ancientTimeInterval where
  M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  basepoint := ⟨EuclideanSpace.single 0 1, by simp⟩
  S := Soliton.canonicalSolutionOn
    (Geometry.roundSphereShrinkerMetric (A := EuclideanSpace ℝ (Fin 4)) (n := 3) (by decide))
    (Geometry.roundSphereShrinkerPotential (A := EuclideanSpace ℝ (Fin 4)) (n := 3)) 1
    (Geometry.roundSphereShrinkerMetric_complete (A := EuclideanSpace ℝ (Fin 4)) (n := 3)
      (by decide))
    (Geometry.gradientRicciSoliton_roundSphere (A := EuclideanSpace ℝ (Fin 4)) (n := 3)
      (by decide))

  isSolution := Soliton.canonicalSolutionOn_isSolutionOn
    (Geometry.roundSphereShrinkerMetric (A := EuclideanSpace ℝ (Fin 4)) (n := 3) (by decide))
    (Geometry.roundSphereShrinkerPotential (A := EuclideanSpace ℝ (Fin 4)) (n := 3)) 1
    (Geometry.roundSphereShrinkerMetric_complete (A := EuclideanSpace ℝ (Fin 4)) (n := 3)
      (by decide))
    (Geometry.gradientRicciSoliton_roundSphere (A := EuclideanSpace ℝ (Fin 4)) (n := 3)
      (by decide))
    DifferentialGeometry.Geometry.Neck.ancientTimeInterval roundSphereShrinkFlow_domain

theorem roundShrinkingSphereFlow_metric_zero :
    roundShrinkingSphereFlow.S.metric 0 =
      Geometry.roundSphereShrinkerMetric (A := EuclideanSpace ℝ (Fin 4)) (n := 3)
        (by decide) :=
  Soliton.canonicalSolutionOn_metric_zero _ _ _ _ _

theorem roundShrinkingSphereFlow_scalar_zero (x : roundShrinkingSphereFlow.M) :
    roundShrinkingSphereFlow.S.scalar 0 x = (3 / 2 : ℝ) := by
  have h1 : roundShrinkingSphereFlow.S.scalar 0 x =
      metricScalarAt (I := 𝓡 3) (roundShrinkingSphereFlow.S.metric 0) x := rfl
  rw [h1, roundShrinkingSphereFlow_metric_zero]
  exact Geometry.roundSphereShrinkerMetric_scalarCurvature
    (A := EuclideanSpace ℝ (Fin 4)) (n := 3) (by decide) x

theorem roundShrinkingSphereFlow_notFlat :
    PointedFlowNotFlat (I := 𝓡 3) roundShrinkingSphereFlow := by
  refine pointedFlowNotFlat_of_scalar_ne_zero (F := roundShrinkingSphereFlow)
    (t := 0) ?_ roundShrinkingSphereFlow.basepoint ?_
  · simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, Set.mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0)
  · rw [roundShrinkingSphereFlow_scalar_zero]
    norm_num

theorem not_kLim_roundShrinkingSphereFlow_of_euclideanUnitBallVolume_three_lt {kappa : ℝ}
    (hvol : DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 < ENNReal.ofReal kappa) :
    ¬ KLim (I := 𝓡 3) kappa roundShrinkingSphereFlow :=
  not_kLim_of_euclideanUnitBallVolume_three_lt (I := 𝓡 3) (by simp) hvol

theorem not_pointedFlowNoncollapsedAllScales_euclideanFlatFlow_of_lt {kappa : ℝ}
    (hvol : DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 < ENNReal.ofReal kappa) :
    ¬ PointedFlowNoncollapsedAllScales (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) euclideanFlatFlow kappa := by
  intro hnc
  have hzero : (0 : ℝ) ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, Set.mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0)
  let B : Noncollapsing.FlowMetricBall (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := ThreeSpace) euclideanFlatFlow.S
      ⟨0, hzero⟩ := ⟨0, 1, zero_lt_one⟩
  have hctrl : B.IsSpatiallyRmControlled := by
    intro x _hx
    have hrm : Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) euclideanFlatFlow.S (0 : ℝ) x = 0 := by
      have hflat : euclideanFlatFlow.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (0 : ℝ) x = 0 :=
        euclideanFlatFlow_rmNormSq (0 : ℝ) x
      simpa only [PointedFlowData.rmNormSq, Noncollapsing.FlowMetricBall.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric]
        using hflat
    change (1 : ℝ) ^ 4 * Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) euclideanFlatFlow.S (0 : ℝ) x ≤ 1
    rw [hrm]
    norm_num
  have hle := (hnc ⟨0, hzero⟩ B hctrl).2
  have hvolB : B.volume = DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 * ENNReal.ofReal (B.radius ^ 3) := by
    simp only [Noncollapsing.FlowMetricBall.volume, Noncollapsing.FlowMetricBall.set, Noncollapsing.FlowMetricBall.setAt,
      Analysis.Integration.Measure.Family.volumeMeasureOn_eq_metric, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const_metric]
    exact DifferentialGeometry.Geometry.Comparison.Volume.euclideanMetric_ball_volume B.center B.radius_pos
  have hrad : B.radius = 1 := rfl
  rw [hvolB, hrad] at hle
  simp only [one_pow, _root_.ENNReal.ofReal_one, mul_one] at hle
  exact not_le.mpr hvol hle

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
