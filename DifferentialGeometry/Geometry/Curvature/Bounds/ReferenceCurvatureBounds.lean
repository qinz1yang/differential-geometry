module

public import DifferentialGeometry.Geometry.Connection.DifferenceJets
public import DifferentialGeometry.Geometry.Curvature.ConnectionDifferenceBounds
public import DifferentialGeometry.Geometry.Neck.StandardCap.DerivativeBounds
public import DifferentialGeometry.Geometry.Metric.BilinearPerturbation
public import DifferentialGeometry.Geometry.Metric.DerivativeScaleENorm
public import DifferentialGeometry.Geometry.Coordinates.TensorRegularity
import DifferentialGeometry.Geometry.Curvature.Bounds.MetricDerivatives
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalIterCov
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.LocalDiffeomorphPullback
import DifferentialGeometry.Topology.Manifold.CollarStretch
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

@[expose] public section

open DifferentialGeometry.Geometry.Neck

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.StandardCap
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Tensor DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Curvature
abbrev ReferenceCurvatureBounds.E3 := EuclideanSpace ℝ (Fin 3)
private local instance (U : Opens DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 3) U.isOpen)

private theorem actual_reference_jet_restriction (U : Opens DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3) (j : ℕ) (x : U) :
    Real.sqrt (normSq0S (StandardCap.metric.restrictOpen U) x (4 + j)
      (iterCov (StandardCap.metric.restrictOpen U) 4 (metricRm04 (StandardCap.metric.restrictOpen U)) j x)) =
    Real.sqrt (normSq0S StandardCap.metric (x : DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3) (4 + j) (iterCov StandardCap.metric 4 (metricRm04 StandardCap.metric) j (x : DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3))) := by
  have hr : metricRm04 (StandardCap.metric.restrictOpen U) = restrictOpen0S 4 (V := U) (metricRm04 StandardCap.metric) := by
    apply DFunLike.ext
    intro q
    apply tensor0SSpace_ext (I := 𝓡 3) 4 q
    intro w
    have ht := metricRm04StandardAt_restrictOpen StandardCap.metric U q (w 0) (w 1) (w 2) (w 3)
    simp only [mfderiv_subtype_val_apply] at ht
    have hw : vec4 (w 0) (w 1) (w 2) (w 3) = w := by
      funext i
      fin_cases i <;> rfl
    change metricRm04 (StandardCap.metric.restrictOpen U) q (vec4 (w 0) (w 1) (w 2) (w 3)) =
      metricRm04 StandardCap.metric (q : DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3) (vec4 (w 0) (w 1) (w 2) (w 3)) at ht
    rw [hw] at ht
    exact ht
  rw [hr, iter_cov_restrict_open, normSq0S_restrictOpen_apply]
  rfl

private theorem finite_budget (A : ℕ → ℝ) (hA : ∀ s, 0 ≤ A s) (j : ℕ) :
    ∃ a > 0, ∀ s ≤ j, A s ≤ a := by
  have hn := Finset.sum_nonneg (s := Finset.range (j + 1)) (fun s _ => hA s)
  refine ⟨1 + ∑ s ∈ Finset.range (j + 1), A s, by linarith, ?_⟩
  intro s hs
  have h := Finset.single_le_sum (s := Finset.range (j + 1)) (fun t _ => hA t)
    (Finset.mem_range.mpr (by omega : s < j + 1))
  linarith

private abbrev unitBall : Opens DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3 :=
  ⟨_root_.Metric.ball 0 1, _root_.Metric.isOpen_ball⟩

private theorem exists_localDiffeomorph_unitBall
    (U : Opens DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3) (q : U) :
    ∃ (Φ : unitBall → U) (_ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ) (x : unitBall), Φ x = q := by
  obtain ⟨r, hr, hball⟩ := _root_.Metric.isOpen_iff.mp U.isOpen
    (q : DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3) q.2
  let A : DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3 :=
    { toFun := fun z => (q : DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3) + r • z
      invFun := fun z =>
        r⁻¹ • (z - (q : DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3))
      left_inv := fun z => by
        simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      right_inv := fun z => by
        simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
      contMDiff_toFun := (contDiff_const.add (contDiff_id.const_smul r)).contMDiff
      contMDiff_invFun := ((contDiff_id.sub contDiff_const).const_smul r⁻¹).contMDiff }
  have hmem (x : unitBall) :
      (q : DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3) +
        r • (x : DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3) ∈ U := by
    apply hball
    have hx : ‖(x : DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3)‖ < 1 :=
      mem_ball_zero_iff.mp x.2
    rw [_root_.Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le]
    nlinarith
  let Φ : unitBall → U := fun x =>
    ⟨(q : DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3) +
      r • (x : DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3), hmem x⟩
  have hcomp : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (A ∘ (Subtype.val : unitBall → DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3)) :=
    isLocalDiffeomorph_comp A.isLocalDiffeomorph (isLocalDiffeomorph_subtype_val (I := 𝓡 3) unitBall)
  have hcont : Continuous Φ :=
    (continuous_const.add (continuous_subtype_val.const_smul r)).subtype_mk _
  refine ⟨Φ, fun x => DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_comp
    hcont.continuousAt (isLocalDiffeomorph_subtype_val (I := 𝓡 3) U (Φ x)) (hcomp x),
    ⟨0, _root_.Metric.mem_ball_self one_pos⟩, ?_⟩
  apply Subtype.ext
  change (q : DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3) + r • 0 = q
  rw [smul_zero, add_zero]

private theorem normSq0S_iterCov_metricRm04_localPull
    (U : Opens DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3)
    (G g : SmoothRiemannianMetric (𝓡 3) U) (Φ : unitBall → U)
    (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ) (s : ℕ) (x : unitBall) :
    normSq0S (localPullMetric G Φ hΦ) x (4 + s)
        (iterCov (localPullMetric G Φ hΦ) 4 (metricRm04 (localPullMetric g Φ hΦ)) s x) =
      normSq0S G (Φ x) (4 + s) (iterCov G 4 (metricRm04 g) s (Φ x)) :=
  normSq0S_iterCov_localPullMetric G Φ hΦ _ _ (fun y v => by
    rw [metricRm04_apply, metricRm04_apply]
    exact metricRm04At_localPullMetric g Φ hΦ y v) s x

private theorem metricCovDerivNorm_le_of_metricDerivNorm_le
    (G g : SmoothRiemannianMetric (𝓡 3) unitBall) (x : unitBall) (s : ℕ) (B : ℝ)
    (hj : metricDerivNorm s g G G x ≤ B) :
    metricCovDerivNorm s g G x ≤ Real.sqrt 3 + B := by
  have h := covNorm_le_add s g G G x
  have hs : metricCovDerivNorm s G G x ≤ Real.sqrt 3 := by
    cases s with
    | zero => simpa using (metricCovDerivNorm_self_zero G x).le
    | succ s => rw [covNorm_self_succ]; positivity
  linarith only [h, hs, hj]

theorem exists_pos_bound_reference_curvature_derivative_of_metric_jets_on_opens
    (j : ℕ) (ell B : ℝ) (hell : 0 < ell) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ (U : Opens DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3) (g : SmoothRiemannianMetric (𝓡 3) U) (q : U),
      (∀ v : TangentSpace (𝓡 3) q, ell * (StandardCap.metric.restrictOpen U).inner q v v ≤ g.inner q v v) →
      (∀ s ≤ j + 2, metricDerivNorm s g (StandardCap.metric.restrictOpen U) (StandardCap.metric.restrictOpen U) q ≤ B) →
      Real.sqrt (normSq0S (StandardCap.metric.restrictOpen U) q (4 + j)
        (iterCov (StandardCap.metric.restrictOpen U) 4 (metricRm04 g) j q)) ≤ C := by
  choose K hK hKb using fun s : ℕ => exists_pos_bound_iterCov_metricRm04 s
  obtain ⟨A, hA, hAb⟩ := finite_budget K (fun s => (hK s).le) j
  obtain ⟨C, hC, hbound⟩ := exists_pos_bound_reference_curvature_derivative_of_metric_jets
    (I := 𝓡 3) (M := unitBall) j ell (Real.sqrt 3 + B) A hell (by positivity) hA.le
  refine ⟨C, hC, ?_⟩
  intro U g q hl hj
  obtain ⟨Φ, hΦ, x, rfl⟩ := exists_localDiffeomorph_unitBall U q
  have h := hbound (localPullMetric (StandardCap.metric.restrictOpen U) Φ hΦ)
    (localPullMetric g Φ hΦ) x
    (fun v => by
      rw [localPullMetric_inner, localPullMetric_inner]
      exact hl _)
    (fun s hs => metricCovDerivNorm_le_of_metricDerivNorm_le _ _ x s B (by
      rw [metricDerivNorm_localPullMetric]
      exact hj s hs))
    (fun s hs => by
      rw [normSq0S_iterCov_metricRm04_localPull, actual_reference_jet_restriction]
      exact (hKb s _).trans (hAb s hs))
  rwa [normSq0S_iterCov_metricRm04_localPull] at h

theorem exists_pos_bound_intrinsic_curvature_derivative_of_metric_jets_on_opens
    (j : ℕ) (ell B : ℝ) (hell : 0 < ell) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ (U : Opens DifferentialGeometry.Geometry.Curvature.ReferenceCurvatureBounds.E3) (g : SmoothRiemannianMetric (𝓡 3) U) (q : U),
      (∀ v : TangentSpace (𝓡 3) q, ell * (StandardCap.metric.restrictOpen U).inner q v v ≤ g.inner q v v) →
      (∀ s ≤ j + 2, metricDerivNorm s g (StandardCap.metric.restrictOpen U) (StandardCap.metric.restrictOpen U) q ≤ B) →
      Real.sqrt (normSq0S g q (4 + j) (iterCov g 4 (metricRm04 g) j q)) ≤ C := by
  choose K hK hKb using fun s : ℕ => exists_pos_bound_iterCov_metricRm04 s
  obtain ⟨A, hA, hAb⟩ := finite_budget K (fun s => (hK s).le) j
  let D := max 1 (max ell⁻¹ (1 + B))
  have hD : 1 ≤ D := le_max_left _ _
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hinv : D⁻¹ ≤ ell := (inv_le_comm₀ hDpos hell).2
    ((le_max_left _ _).trans (le_max_right _ _))
  have hupper : 1 + B ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C, hC, hbound⟩ := exists_pos_bound_intrinsic_curvature_derivative_of_metric_jets
    (I := 𝓡 3) (M := unitBall) j D (Real.sqrt 3 + B) A hD (by positivity) hA.le
  refine ⟨C, hC, ?_⟩
  intro U g q hl hj
  obtain ⟨Φ, hΦ, x, rfl⟩ := exists_localDiffeomorph_unitBall U q
  have hj' (s : ℕ) (hs : s ≤ j + 2) :
      metricDerivNorm s (localPullMetric g Φ hΦ)
        (localPullMetric (StandardCap.metric.restrictOpen U) Φ hΦ)
        (localPullMetric (StandardCap.metric.restrictOpen U) Φ hΦ) x ≤ B := by
    rw [metricDerivNorm_localPullMetric]
    exact hj s hs
  have h := hbound (localPullMetric (StandardCap.metric.restrictOpen U) Φ hΦ)
    (localPullMetric g Φ hΦ) x
    (fun v => by
      have hv : 0 ≤ (localPullMetric (StandardCap.metric.restrictOpen U) Φ hΦ).inner x v v :=
        metric_inner_self_nonneg _ x v
      have hl' : ell * (localPullMetric (StandardCap.metric.restrictOpen U) Φ hΦ).inner x v v ≤
          (localPullMetric g Φ hΦ).inner x v v := by
        rw [localPullMetric_inner, localPullMetric_inner]
        exact hl _
      exact ⟨(mul_le_mul_of_nonneg_right hinv hv).trans hl',
        (inner_bounds_of_metricDerivNorm_le _ _ x (hj' 0 (by omega)) v).2.trans
          (mul_le_mul_of_nonneg_right hupper hv)⟩)
    (fun s hs => metricCovDerivNorm_le_of_metricDerivNorm_le _ _ x s B (hj' s hs))
    (fun s hs => by
      rw [normSq0S_iterCov_metricRm04_localPull, actual_reference_jet_restriction]
      exact (hKb s _).trans (hAb s hs))
  rwa [normSq0S_iterCov_metricRm04_localPull] at h
end DifferentialGeometry.Geometry.Curvature
