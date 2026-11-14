module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.MetricExtension
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Inner
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scalar
public import DifferentialGeometry.Geometry.Curvature.ModelChange
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.CurvatureOperator
public import DifferentialGeometry.Geometry.Curvature.PointedCurvatureOperator
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCrossConvergence
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Geometry.Curvature.Convergence.OperatorCone

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff _root_.Topology BigOperators

namespace DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis

universe u uE uH

theorem rescalePinchingFunction_tendsto_zero_of_eventually_bounded
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    {Q scal : ℕ → ℝ} (hQpos : ∀ i, 0 < Q i)
    (hQ : Tendsto Q atTop atTop) {B : ℝ}
    (hbound : ∀ᶠ i in atTop, scal i ≤ B) :
    Tendsto (fun i => rescalePinchingFunction (Q i) Phi (scal i)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro epsilon hepsilon
  obtain ⟨Q0, _, hsmall⟩ := exists_forall_rescalePinchingFunction_le hPhi
    (B := max B 0) (half_pos hepsilon)
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 ((hQ.eventually_ge_atTop Q0).and hbound)
  refine ⟨k0, fun i hi => ?_⟩
  have hp := (hPhi.rescale (hQpos i)).pos (scal i)
  have hm := (hPhi.rescale (hQpos i)).mono
    ((hk0 i hi).2.trans (le_max_left B 0))
  have hs := hsmall (Q i) (hk0 i hi).1 (max B 0) ⟨le_max_right B 0, le_rfl⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hp.le]
  exact (hm.trans hs).trans_lt (half_lt_self hepsilon)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  {F : PointedRiemannianConvergenceMaps (I := I) X L subseq}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

private theorem curvatureOperator_nonnegative_of_pointed_admissible_pinching_eventually
    (C : MetricConvergenceData F)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData F k)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQpos : ∀ i, 0 < Q i)
    (hQ : Tendsto (fun k => Q (subseq k)) atTop atTop)
    (hpinching : ∀ᶠ k in atTop, ∀ y : (X.obj (subseq k)).M, curvatureOperatorLowerBoundAt
      (X.obj (subseq k)).metric y
      (metricAlgebraicCurvatureTensorAt (X.obj (subseq k)).metric y)
      (rescalePinchingFunction (Q (subseq k)) Phi
        (metricScalarAt (X.obj (subseq k)).metric y))) :
    ∀ x : L.M, metricAlgebraicCurvatureTensorAt L.metric x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) := by
  have hconv (K : Set L.M) (hK : IsCompact K) (m : ℕ) :
      metricSourceConvergesOn F (CanonicalMetricCompactness.canonicalSourceData F) K m := by
    have hc := C.converges K hK m
    rwa [show C.domain = CanonicalMetricCompactness.canonicalSourceData F from
      funext hcanonical] at hc
  intro x
  apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
  intro n c v w
  have hscalar := DifferentialGeometry.CheegerGromovCompactness.pointedScalar_tendsto_of_metricCG_canonical_domains
    C hcanonical x
  have hbounded : ∀ᶠ k in atTop,
      metricScalarAt (X.obj (subseq k)).metric (F.map k x) ≤ metricScalarAt L.metric x + 1 :=
    (hscalar.eventually_lt_const (by linarith)).mono fun _ h => h.le
  have hsmall := rescalePinchingFunction_tendsto_zero_of_eventually_bounded hPhi
    (fun k => hQpos (subseq k)) hQ hbounded
  have hidentity : Tendsto (fun k => algebraicCurvatureIdentityQuadraticEval
        (X.obj (subseq k)).metric c
        (fun i => mfderiv I I (F.map k) x (v i))
        (fun i => mfderiv I I (F.map k) x (w i))) atTop
      (𝓝 (algebraicCurvatureIdentityQuadraticEval L.metric c v w)) := by
    unfold algebraicCurvatureIdentityQuadraticEval
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (((pointed_metric_inner_tendsto (fun K hK => hconv K hK 0) x (v i) (v j)).mul
      (pointed_metric_inner_tendsto (fun K hK => hconv K hK 0) x (w i) (w j))).sub
      ((pointed_metric_inner_tendsto (fun K hK => hconv K hK 0) x (v i) (w j)).mul
        (pointed_metric_inner_tendsto (fun K hK => hconv K hK 0) x (w i) (v j)))).const_mul _
  have hcurvature :=
    DifferentialGeometry.Geometry.Curvature.pointedCurvatureOperatorQuadraticEval_tendsto_of_canonical_metric_convergence
    (fun K hK => hconv K hK 2) x n c v w
  have hlimit := hcurvature.add (hsmall.mul hidentity)
  simp only [zero_mul, add_zero] at hlimit
  apply ge_of_tendsto hlimit
  filter_upwards [hpinching] with k hk
  exact hk (F.map k x) n c
    (fun i => mfderiv I I (F.map k) x (v i))
    (fun i => mfderiv I I (F.map k) x (w i))

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private theorem curvatureOperator_nonnegative_of_metricCInf_admissible_pinching_of_innerProductSpace
    (G : ℕ → SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I M)
    (hconv : MetricCInfConvergenceOnCompacts G g g)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ᶠ i in atTop, ∀ x : M, curvatureOperatorLowerBoundAt (G i) x
      (metricAlgebraicCurvatureTensorAt (G i) x)
      (rescalePinchingFunction (Q i) Phi (metricScalarAt (G i) x))) :
    ∀ x : M, metricAlgebraicCurvatureTensorAt g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) := by
  intro x
  let P : PointedRiemannianManifold I := {
    M := M, topology := inferInstance, charted := inferInstance, smooth := inferInstance,
    t2 := inferInstance, sigmaCompact := inferInstance, t2TangentBundle := inferInstance,
    basepoint := x, metric := g }
  let X : PointedRiemannianSeq I := ⟨fun i => { P with metric := G i }⟩
  let F : PointedRiemannianConvergenceMaps X P id := {
    partialDiffeomorph := fun _ => PartialDiffeomorph.refl M
    source_exhausts := ⟨fun _ => isOpen_univ, fun _ => subset_univ _,
      fun _ _ => ⟨0, fun _ _ => subset_univ _⟩⟩
    base_mem := fun _ => mem_univ _
    basepoint_map := fun _ => rfl }
  obtain ⟨C, hC, _⟩ := exists_canonicalMetricConvergenceData_of_metric_extension F G
    hconv (by
      intro K _
      refine Eventually.of_forall fun i =>
        ⟨univ, isOpen_univ, subset_univ _, subset_univ _, ?_⟩
      intro y _ v w
      change (G i).inner y v w =
        (G i).inner y (mfderiv I I id y v) (mfderiv I I id y w)
      rw [mfderiv_id]
      rfl)
  exact curvatureOperator_nonnegative_of_pointed_admissible_pinching_eventually
    C hC hPhi Q hQpos hQ hpinching x

theorem curvatureOperator_nonnegative_of_metricCInf_admissible_pinching
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M)
    (hconv : MetricCInfConvergenceOnCompacts g g₀ g₀)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    {Q : ℕ → ℝ} (hscale : Tendsto Q atTop atTop)
    (hpinch : ∀ᶠ i in atTop, ∀ x : M, curvatureOperatorLowerBoundAt (g i) x
      (metricAlgebraicCurvatureTensorAt (g i) x)
      (rescalePinchingFunction (Q i) Phi (metricScalarAt (g i) x))) :
    ∀ x : M, metricAlgebraicCurvatureTensorAt g₀ x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let Q' : ℕ → ℝ := fun i => max (Q i) 1
  have hQ'pos : ∀ i, 0 < Q' i := fun i => lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hQ'top : Tendsto Q' atTop atTop :=
    tendsto_atTop_mono (fun i => le_max_left _ _) hscale
  have hpinch' : ∀ᶠ i in atTop, ∀ x : M, curvatureOperatorLowerBoundAt (g i) x
      (metricAlgebraicCurvatureTensorAt (g i) x)
      (rescalePinchingFunction (Q' i) Phi (metricScalarAt (g i) x)) := by
    filter_upwards [hpinch, hscale.eventually (eventually_ge_atTop (1 : ℝ))] with i hi hQi
    have hmax : Q' i = Q i := max_eq_left hQi
    intro x
    rw [hmax]
    exact hi x
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm
  let J := I.transContinuousLinearEquiv e
  let f := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e
  let g' : ℕ → SmoothRiemannianMetric J M := fun i => (g i).transContinuousLinearEquiv e
  let g₀' : SmoothRiemannianMetric J M := g₀.transContinuousLinearEquiv e
  have hconv' : MetricCInfConvergenceOnCompacts g' g₀' g₀' :=
    RicciFlow.Perelman.KappaSolutions.metricCInfConvOnCompacts_pullbackCross
      g g₀ g₀ f.symm hconv
  have hpinching' : ∀ᶠ i in atTop, ∀ x : M, curvatureOperatorLowerBoundAt (g' i) x
      (metricAlgebraicCurvatureTensorAt (g' i) x)
      (rescalePinchingFunction (Q' i) Phi (metricScalarAt (g' i) x)) := by
    filter_upwards [hpinch'] with i hi
    intro x
    change curvatureOperatorLowerBoundAt ((g i).transContinuousLinearEquiv e) x
      (metricAlgebraicCurvatureTensorAt ((g i).transContinuousLinearEquiv e) x)
      (rescalePinchingFunction (Q' i) Phi
        (metricScalarAt ((g i).transContinuousLinearEquiv e) x))
    rw [metricScalarAt_transContinuousLinearEquiv]
    change curvatureOperatorLowerBoundAt (Diffeomorph.pullbackMetricCross (g i) f.symm) x
      (metricAlgebraicCurvatureTensorAt (Diffeomorph.pullbackMetricCross (g i) f.symm) x) _
    rw [Diffeomorph.pullbackMetricCross_eq_localPullMetric,
      curvatureOperatorLowerBoundAt_localPullMetric_iff]
    exact hi x
  have hnonneg :=
    curvatureOperator_nonnegative_of_metricCInf_admissible_pinching_of_innerProductSpace
      g' g₀' hconv' hPhi Q' hQ'pos hQ'top hpinching'
  intro x
  have hzero : curvatureOperatorLowerBoundAt g₀' x (metricAlgebraicCurvatureTensorAt g₀' x) 0 := by
    simpa only [curvatureOperatorLowerBoundAt, zero_mul, add_zero,
      mem_algebraicCurvatureOperatorNonnegativeCone] using hnonneg x
  change curvatureOperatorLowerBoundAt (Diffeomorph.pullbackMetricCross g₀ f.symm) x
    (metricAlgebraicCurvatureTensorAt (Diffeomorph.pullbackMetricCross g₀ f.symm) x) 0 at hzero
  rw [Diffeomorph.pullbackMetricCross_eq_localPullMetric,
    curvatureOperatorLowerBoundAt_localPullMetric_iff] at hzero
  change curvatureOperatorLowerBoundAt g₀ x (metricAlgebraicCurvatureTensorAt g₀ x) 0 at hzero
  simpa only [curvatureOperatorLowerBoundAt, zero_mul, add_zero,
    mem_algebraicCurvatureOperatorNonnegativeCone] using hzero

end DifferentialGeometry.CheegerGromovCompactness
