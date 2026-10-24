import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.Decomposition
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Perturbation.GramDifference
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Curvature.RiemannOperatorDifferenceBounds
import DifferentialGeometry.Geometry.Metric.Construction.ConvexCombination
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Bridge
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Self
import DifferentialGeometry.Geometry.Metric.Perturbation.MetricDifference

open DifferentialGeometry.SmoothRiemannianMetric
  (abs_metric_inner_le_sqrt_metric_quadratic)
open DifferentialGeometry.TensorMetric
  (covariantTensorInnerPointwise
   lowerAllUpperIndices
   lowerAllUpperIndices_apply
   riemannianFiberNormSq
   riemannianFiberNormSq_eq_tensorInnerPointwise
   tensorInnerPointwise
   tensorInnerPointwise_0s_eq_diag_sum_orthoFrame)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry
namespace RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance tensorRSNormedAddCommGroupOfRiemannianBundle
    (r s : ℕ) [Bundle.RiemannianBundle (fun y : M => TensorRSSpace r s I y)] (x : M) :
    NormedAddCommGroup (TensorRSSpace r s I x) :=
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := fun y : M => TensorRSSpace r s I y) x

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] in
private lemma gAddNorm_le
    (g : SmoothRiemannianMetric I M) (x : M) (a b : TangentSpace I x) :
    Real.sqrt (g.inner x (a + b) (a + b)) ≤
      Real.sqrt (g.inner x a a) + Real.sqrt (g.inner x b b) := by
  have haa : 0 ≤ g.inner x a a := metric_inner_self_nonneg (I := I) (M := M) g x a
  have hbb : 0 ≤ g.inner x b b := metric_inner_self_nonneg (I := I) (M := M) g x b
  have hcs : g.inner x a b ≤ Real.sqrt (g.inner x a a) * Real.sqrt (g.inner x b b) := by
    refine le_trans (le_abs_self _) ?_
    exact abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g x a b
  have hexpand : g.inner x (a + b) (a + b) =
      g.inner x a a + 2 * g.inner x a b + g.inner x b b := by
    have h1 : g.inner x (a + b) (a + b) =
        g.inner x a (a + b) + g.inner x b (a + b) := by
      rw [map_add (g.inner x), add_apply]
    have h2 : g.inner x a (a + b) = g.inner x a a + g.inner x a b :=
      map_add (g.inner x a) a b
    have h3 : g.inner x b (a + b) = g.inner x b a + g.inner x b b :=
      map_add (g.inner x b) a b
    have h4 : g.inner x b a = g.inner x a b := g.symm x b a
    rw [h1, h2, h3, h4]; ring
  have hsum_nn : 0 ≤ Real.sqrt (g.inner x a a) + Real.sqrt (g.inner x b b) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [show Real.sqrt (g.inner x a a) + Real.sqrt (g.inner x b b) =
      Real.sqrt ((Real.sqrt (g.inner x a a) + Real.sqrt (g.inner x b b)) ^ 2) from
    (Real.sqrt_sq hsum_nn).symm]
  refine Real.sqrt_le_sqrt ?_
  rw [hexpand]
  have hsq : (Real.sqrt (g.inner x a a) + Real.sqrt (g.inner x b b)) ^ 2 =
      g.inner x a a + 2 * (Real.sqrt (g.inner x a a) * Real.sqrt (g.inner x b b)) +
        g.inner x b b := by
    rw [add_sq, Real.sq_sqrt haa, Real.sq_sqrt hbb]; ring
  rw [hsq]
  linarith [hcs]

theorem uniformCurvatureSup_singleLink_of_diff
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hdiff : ∀ (x : M) (v w u : TangentSpace I x),
      gBase.inner x
          (riemannOp (cov := LeviCivita (I := I) g₀) x v w u -
            riemannOp (cov := LeviCivita (I := I) gBase) x v w u)
          (riemannOp (cov := LeviCivita (I := I) g₀) x v w u -
            riemannOp (cov := LeviCivita (I := I) gBase) x v w u) ≤
        Cd ^ 2 * gBase.inner x v v * gBase.inner x w w * gBase.inner x u u) :
    ∃ F : ℝ, 0 ≤ F ∧
      ∀ (x : M) (v w u : TangentSpace I x),
        g₀.inner x
            (riemannOp (cov := LeviCivita (I := I) g₀) x v w u)
            (riemannOp (cov := LeviCivita (I := I) g₀) x v w u) ≤
          F ^ 2 * g₀.inner x v v * g₀.inner x w w * g₀.inner x u u := by
  classical
  have hΛ0 : (0 : ℝ) < Λ := lt_of_lt_of_le one_pos hΛ
  obtain ⟨Kb, hKb0, hKb⟩ :=
    exists_uniform_riemannOp_LeviCivita_gNorm_bound (I := I) (M := M) gBase
  refine ⟨Λ ^ 2 * (Cd + Real.sqrt Kb),
    mul_nonneg (sq_nonneg _) (add_nonneg hCd (Real.sqrt_nonneg _)), ?_⟩
  intro x v w u
  set R0 : TangentSpace I x := riemannOp (cov := LeviCivita (I := I) g₀) x v w u with hR0
  set Rb : TangentSpace I x := riemannOp (cov := LeviCivita (I := I) gBase) x v w u with hRb
  have hbvv0 : 0 ≤ gBase.inner x v v := metric_inner_self_nonneg (I := I) (M := M) gBase x v
  have hbww0 : 0 ≤ gBase.inner x w w := metric_inner_self_nonneg (I := I) (M := M) gBase x w
  have hbuu0 : 0 ≤ gBase.inner x u u := metric_inner_self_nonneg (I := I) (M := M) gBase x u
  set P3 : ℝ := gBase.inner x v v * gBase.inner x w w * gBase.inner x u u with hP3
  have hP30 : 0 ≤ P3 := by
    rw [hP3]; exact mul_nonneg (mul_nonneg hbvv0 hbww0) hbuu0
  have h := hdiff x v w u
  rw [← hR0, ← hRb] at h
  have hk := hKb x v w u
  rw [← hRb] at hk
  have hd3 : gBase.inner x (R0 - Rb) (R0 - Rb) ≤ Cd ^ 2 * P3 := by
    rw [hP3]
    calc gBase.inner x (R0 - Rb) (R0 - Rb)
        ≤ Cd ^ 2 * gBase.inner x v v * gBase.inner x w w * gBase.inner x u u := h
      _ = Cd ^ 2 * (gBase.inner x v v * gBase.inner x w w * gBase.inner x u u) := by ring
  have hb3 : gBase.inner x Rb Rb ≤ Kb * P3 := by
    rw [hP3]
    calc gBase.inner x Rb Rb
        ≤ Kb * gBase.inner x v v * gBase.inner x w w * gBase.inner x u u := hk
      _ = Kb * (gBase.inner x v v * gBase.inner x w w * gBase.inner x u u) := by ring
  have hnDiff : Real.sqrt (gBase.inner x (R0 - Rb) (R0 - Rb)) ≤ Cd * Real.sqrt P3 := by
    calc Real.sqrt (gBase.inner x (R0 - Rb) (R0 - Rb))
        ≤ Real.sqrt (Cd ^ 2 * P3) := Real.sqrt_le_sqrt hd3
      _ = Cd * Real.sqrt P3 := by rw [Real.sqrt_mul (sq_nonneg Cd), Real.sqrt_sq hCd]
  have hnRb : Real.sqrt (gBase.inner x Rb Rb) ≤ Real.sqrt Kb * Real.sqrt P3 := by
    calc Real.sqrt (gBase.inner x Rb Rb)
        ≤ Real.sqrt (Kb * P3) := Real.sqrt_le_sqrt hb3
      _ = Real.sqrt Kb * Real.sqrt P3 := by rw [Real.sqrt_mul hKb0]
  have hcancel : (R0 - Rb) + Rb = R0 := by abel
  have htri : Real.sqrt (gBase.inner x R0 R0) ≤
      (Cd + Real.sqrt Kb) * Real.sqrt P3 := by
    have htr := gAddNorm_le (I := I) (M := M) gBase x (R0 - Rb) Rb
    rw [hcancel] at htr
    calc Real.sqrt (gBase.inner x R0 R0)
        ≤ Real.sqrt (gBase.inner x (R0 - Rb) (R0 - Rb)) +
            Real.sqrt (gBase.inner x Rb Rb) := htr
      _ ≤ Cd * Real.sqrt P3 + Real.sqrt Kb * Real.sqrt P3 := add_le_add hnDiff hnRb
      _ = (Cd + Real.sqrt Kb) * Real.sqrt P3 := by ring
  have hR0nn : 0 ≤ gBase.inner x R0 R0 :=
    metric_inner_self_nonneg (I := I) (M := M) gBase x R0
  have hbaseSq : gBase.inner x R0 R0 ≤ (Cd + Real.sqrt Kb) ^ 2 * P3 := by
    have hmm := mul_self_le_mul_self (Real.sqrt_nonneg _) htri
    rw [Real.mul_self_sqrt hR0nn] at hmm
    calc gBase.inner x R0 R0
        ≤ ((Cd + Real.sqrt Kb) * Real.sqrt P3) *
            ((Cd + Real.sqrt Kb) * Real.sqrt P3) := hmm
      _ = (Cd + Real.sqrt Kb) ^ 2 * (Real.sqrt P3 * Real.sqrt P3) := by ring
      _ = (Cd + Real.sqrt Kb) ^ 2 * P3 := by rw [Real.mul_self_sqrt hP30]
  have hout : g₀.inner x R0 R0 ≤ Λ * gBase.inner x R0 R0 := (hcomp x R0).2
  have hcoeff_nn : 0 ≤ (Cd + Real.sqrt Kb) ^ 2 := sq_nonneg _
  have hinConvergence : ∀ z : TangentSpace I x, gBase.inner x z z ≤ Λ * g₀.inner x z z := by
    intro z
    have hz := (hcomp x z).1
    have hz2 := mul_le_mul_of_nonneg_left hz hΛ0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hΛ0.ne', one_mul] at hz2
  have hg0vv0 : 0 ≤ g₀.inner x v v := metric_inner_self_nonneg (I := I) (M := M) g₀ x v
  have hg0ww0 : 0 ≤ g₀.inner x w w := metric_inner_self_nonneg (I := I) (M := M) g₀ x w
  have hΛg0vv : 0 ≤ Λ * g₀.inner x v v := mul_nonneg hΛ0.le hg0vv0
  have hΛg0ww : 0 ≤ Λ * g₀.inner x w w := mul_nonneg hΛ0.le hg0ww0
  have hstep1 : gBase.inner x v v * gBase.inner x w w ≤
      (Λ * g₀.inner x v v) * (Λ * g₀.inner x w w) :=
    mul_le_mul (hinConvergence v) (hinConvergence w) hbww0 hΛg0vv
  have hstep2 : P3 ≤ (Λ * g₀.inner x v v) * (Λ * g₀.inner x w w) * (Λ * g₀.inner x u u) := by
    rw [hP3]
    exact mul_le_mul hstep1 (hinConvergence u) hbuu0 (mul_nonneg hΛg0vv hΛg0ww)
  have hP3_convergence : P3 ≤ Λ ^ 3 * (g₀.inner x v v * g₀.inner x w w * g₀.inner x u u) := by
    refine le_trans hstep2 (le_of_eq ?_); ring
  calc g₀.inner x R0 R0
      ≤ Λ * gBase.inner x R0 R0 := hout
    _ ≤ Λ * ((Cd + Real.sqrt Kb) ^ 2 * P3) :=
          mul_le_mul_of_nonneg_left hbaseSq hΛ0.le
    _ ≤ Λ * ((Cd + Real.sqrt Kb) ^ 2 *
          (Λ ^ 3 * (g₀.inner x v v * g₀.inner x w w * g₀.inner x u u))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hP3_convergence hcoeff_nn) hΛ0.le
    _ = (Λ ^ 2 * (Cd + Real.sqrt Kb)) ^ 2 *
          g₀.inner x v v * g₀.inner x w w * g₀.inner x u u := by ring

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  in
theorem metricDifference_ccBilin (gBase g₀ : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    smoothCcTensorBilinForm (I := I) gBase
        (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) x v w =
      g₀.inner x v w - gBase.inner x v w := by
  exact DifferentialGeometry.Geometry.Metric.metricDifference_ccBilin (I := I) (M := M) gBase g₀ x v w

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  in
theorem metricDifference_ccBilinSymm (gBase g₀ : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    ccTensorBilinSymm (I := I) gBase
        (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) x v w =
      g₀.inner x v w - gBase.inner x v w := by
  exact DifferentialGeometry.Geometry.Metric.metricDifference_ccBilinSymm (I := I) (M := M) gBase g₀ x v w

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  in
theorem metricDifference_tie (gBase g₀ : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    g₀.inner x v w =
      gBase.inner x v w +
        ccTensorBilinSymm (I := I) gBase
          (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) x v w := by
  exact DifferentialGeometry.Geometry.Metric.metricDifference_tie (I := I) (M := M) gBase g₀ x v w

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] in
private lemma clm_offdiag_le_of_diag {x : M} (gBase : SmoothRiemannianMetric I M)
    (D : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hDsymm : ∀ v w : TangentSpace I x, D v w = D w v)
    {c : ℝ} (hc : 0 ≤ c)
    (hdiag : ∀ u : TangentSpace I x, |D u u| ≤ c * gBase.inner x u u) :
    ∀ v w : TangentSpace I x,
      |D v w| ≤ c * Real.sqrt (gBase.inner x v v) * Real.sqrt (gBase.inner x w w) := by
  exact DifferentialGeometry.Geometry.Metric.metric_abs_apply_le_of_quadratic_bound (I := I) (M := M) (x := x) gBase D hDsymm hc hdiag

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] in
private lemma metricDifference_diag_le (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (x : M) (u : TangentSpace I x) :
    |g₀.inner x u u - gBase.inner x u u| ≤ (Λ - 1) * gBase.inner x u u := by
  exact DifferentialGeometry.Geometry.Metric.metricDifference_diag_le (I := I) (M := M) gBase g₀ hΛ hcomp x u

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
  in
theorem metricDifference_gFibreOpBound (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v) :
    metricCauchySchwarzBound (I := I) gBase
      (ccTensorBilinSymm (I := I) gBase
        (metricDifferenceCcTensor (I := I) (M := M) gBase g₀)) (Λ - 1) := by
  exact DifferentialGeometry.Geometry.Metric.metricDifference_gFibreOpBound (I := I) (M := M) gBase g₀ hΛ hcomp

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem metricDifference_iterCovGrad_sub (gBase g₀ : SmoothRiemannianMetric I M) (j : ℕ) :
    iteratedCovGrad gBase 0 2 j
        (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) =
      iteratedCovGrad gBase 0 2 j (metricCcTensor (I := I) (M := M) gBase g₀) -
        iteratedCovGrad gBase 0 2 j (metricCcTensor (I := I) (M := M) gBase gBase) := by
  exact DifferentialGeometry.Geometry.Metric.metricDifference_iterCovGrad_sub (I := I) (M := M) gBase g₀ j

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
  in
attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
theorem metricDifference_order0_bound (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (x : M) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 2 I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) gBase 0 2
    ‖((metricDifferenceCcTensor (I := I) (M := M) gBase g₀).toSection x :
        TensorRSSpace 0 2 I x)‖ ≤ (Module.finrank ℝ E : ℝ) * (Λ - 1) := by
  exact DifferentialGeometry.Geometry.Metric.metricDifference_order0_bound (I := I) (M := M) gBase g₀ hΛ hcomp x

omit [NeZero (Module.finrank ℝ E)] in
attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
theorem metricDifference_orderPos_bound (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (a : ℕ) (hjet : MetricCovDerivOrderBoundOn Set.univ (a + 1) g₀ gBase Λ) (x : M) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + (a + 1)) I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) gBase 0 (2 + (a + 1))
    ‖((iteratedCovGrad gBase 0 2 (a + 1)
        (metricDifferenceCcTensor (I := I) (M := M) gBase g₀)).toSection x :
        TensorRSSpace 0 (2 + (a + 1)) I x)‖ ≤ Λ := by
  exact DifferentialGeometry.Geometry.Metric.metricDifference_orderPos_bound (I := I) (M := M) gBase g₀ a hjet x

omit [NeZero (Module.finrank ℝ E)] in
attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
theorem metricDifference_jetEnvelope (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn Set.univ 2 g₀ gBase Λ)
    (x : M) :
    (∑ j ∈ Finset.range 3,
        (letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + j) I b) :=
          Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) gBase 0 (2 + j)
        ‖((iteratedCovGrad gBase 0 2 j
            (metricDifferenceCcTensor (I := I) (M := M) gBase g₀)).toSection x :
            TensorRSSpace 0 (2 + j) I x)‖)) ≤ (Module.finrank ℝ E : ℝ) * (Λ - 1) + 2 * Λ := by
  exact DifferentialGeometry.Geometry.Metric.metricDifference_jetEnvelope_le (I := I) (M := M) gBase g₀ hΛ hcomp hjet1 hjet2 x

theorem uniformCurvatureSup_singleLink
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hΛ2 : Λ < 2)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn Set.univ 2 g₀ gBase Λ) :
    ∃ F : ℝ, 0 ≤ F ∧
      ∀ (x : M) (v w u : TangentSpace I x),
        g₀.inner x
            (riemannOp (cov := LeviCivita (I := I) g₀) x v w u)
            (riemannOp (cov := LeviCivita (I := I) g₀) x v w u) ≤
          F ^ 2 * g₀.inner x v v * g₀.inner x w w * g₀.inner x u u := by
  classical
  have hΛ1 : (0 : ℝ) ≤ Λ - 1 := by linarith
  have hB0 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) * (Λ - 1) + 2 * Λ :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) hΛ1) (by linarith)
  obtain ⟨Cd, hCd0, hCd⟩ :=
    exists_riemannOp_LeviCivita_difference_gQuadratic_le_of_jetEnvelope (I := I) (M := M)
      gBase (δ₀ := Λ - 1) (by linarith : Λ - 1 < 1)
      ((Module.finrank ℝ E : ℝ) * (Λ - 1) + 2 * Λ) hB0
  have hdiff : ∀ (x : M) (v w u : TangentSpace I x),
      gBase.inner x
          (riemannOp (cov := LeviCivita (I := I) g₀) x v w u -
            riemannOp (cov := LeviCivita (I := I) gBase) x v w u)
          (riemannOp (cov := LeviCivita (I := I) g₀) x v w u -
            riemannOp (cov := LeviCivita (I := I) gBase) x v w u) ≤
        Cd ^ 2 * gBase.inner x v v * gBase.inner x w w * gBase.inner x u u := by
    intro x v w u
    exact hCd g₀ (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) (δ := Λ - 1)
      (le_of_eq (max_eq_left hΛ1).symm)
      (metricDifference_gFibreOpBound (I := I) (M := M) gBase g₀ hΛ hcomp)
      (fun x v w => metricDifference_tie (I := I) (M := M) gBase g₀ x v w) x
      (metricDifference_jetEnvelope (I := I) (M := M) gBase g₀ hΛ hcomp hjet1 hjet2 x) v w u
  exact uniformCurvatureSup_singleLink_of_diff (I := I) (M := M) gBase g₀ hΛ hcomp hCd0 hdiff

noncomputable def convexCombPath (g₀ gBase : SmoothRiemannianMetric I M) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : SmoothRiemannianMetric I M :=
  g₀.convexComb gBase (fun _ => t) contMDiff_const (fun _ => ht)

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  [T2Space M]
  in
theorem convexCombPath_inner (g₀ gBase : SmoothRiemannianMetric I M) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : M) (v w : TangentSpace I x) :
    (convexCombPath g₀ gBase t ht).inner x v w =
      t • g₀.inner x v w + (1 - t) • gBase.inner x v w :=
  convexComb_inner g₀ gBase (fun _ => t) contMDiff_const (fun _ => ht) x v w

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  [T2Space M]
  in
theorem convexCombPath_comparable
    (g₀ gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x : M) (v : TangentSpace I x) :
    |(convexCombPath g₀ gBase t ht).inner x v v -
        (convexCombPath g₀ gBase s hs).inner x v v| ≤
      |t - s| * (Λ * (Λ - 1)) * (convexCombPath g₀ gBase s hs).inner x v v := by
  simpa [convexCombPath] using
    DifferentialGeometry.SmoothRiemannianMetric.convexComb_inner_sub_le (I := I) (M := M)
      g₀ gBase hΛ hcomp hs ht x v

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  [T2Space M]
  in
theorem metricTensorField_convexCombPath (g₀ gBase : SmoothRiemannianMetric I M) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    metricTensorField (convexCombPath g₀ gBase t ht) =
      t • metricTensorField g₀ + (1 - t) • metricTensorField gBase := by
  refine DFunLike.ext _ _ (fun x => ?_)
  refine DFunLike.ext _ _ (fun v => ?_)
  simp only [ContMDiffSection.coe_add, ContMDiffSection.coe_smul, Pi.add_apply, Pi.smul_apply,
    Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply, metricTensorField_apply,
    convexCombPath_inner, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  in
theorem metricCovDeriv_convexCombPath (g₀ gBase : SmoothRiemannianMetric I M) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (a : ℕ) :
    metricCovDeriv (convexCombPath g₀ gBase t ht) gBase a =
      t • metricCovDeriv g₀ gBase a + (1 - t) • metricCovDeriv gBase gBase a := by
  rw [metricCovDeriv_eq_covDerivOfField, metricTensorField_convexCombPath,
    covDerivOfField_add, covDerivOfField_smul, covDerivOfField_smul,
    ← metricCovDeriv_eq_covDerivOfField, ← metricCovDeriv_eq_covDerivOfField]

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  in
theorem metricCovDeriv_convexCombPath_succ (g₀ gBase : SmoothRiemannianMetric I M) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (a : ℕ) :
    metricCovDeriv (convexCombPath g₀ gBase t ht) gBase (a + 1) =
      t • metricCovDeriv g₀ gBase (a + 1) := by
  rw [metricCovDeriv_convexCombPath, covDeriv_self_succ (I := I) gBase a, smul_zero,
    add_zero]

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  in
theorem convexCombPath_jetBound (g₀ gBase : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ) (a : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hjet : MetricCovDerivOrderBoundOn Set.univ (a + 1) g₀ gBase Λ) :
    MetricCovDerivOrderBoundOn Set.univ (a + 1) (convexCombPath g₀ gBase t ht) gBase Λ := by
  obtain ⟨ht0, ht1⟩ := ht
  intro x _
  have hfield : metricCovDeriv (convexCombPath g₀ gBase t ⟨ht0, ht1⟩) gBase (a + 1) x =
      t • metricCovDeriv g₀ gBase (a + 1) x := by
    with_unfolding_all exact
      (congrArg (fun S => S x)
        (metricCovDeriv_convexCombPath_succ (I := I) (M := M)
          g₀ gBase t ⟨ht0, ht1⟩ a))
  have hnorm : metricCovDerivNorm (a + 1) (convexCombPath g₀ gBase t ⟨ht0, ht1⟩) gBase x =
      |t| * metricCovDerivNorm (a + 1) g₀ gBase x := by
    unfold metricCovDerivNorm
    rw [hfield, Tensor0SBundle.sqrt_normSq0S_smul]
  rw [hnorm, abs_of_nonneg ht0]
  have hjx := hjet x (Set.mem_univ x)
  calc t * metricCovDerivNorm (a + 1) g₀ gBase x
      ≤ t * Λ := mul_le_mul_of_nonneg_left hjx ht0
    _ ≤ 1 * Λ := mul_le_mul_of_nonneg_right ht1 hΛ0
    _ = Λ := one_mul _

end RicciFlow
end DifferentialGeometry
