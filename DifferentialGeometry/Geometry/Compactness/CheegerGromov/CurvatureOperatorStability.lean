module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.MetricExtension
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Inner
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scalar
public import DifferentialGeometry.Geometry.Curvature.ModelChange
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.CurvatureOperator
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Geometry.Curvature.PointedCurvatureOperator
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCrossConvergence
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Geometry.Curvature.Convergence.OperatorCone
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Restriction
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff _root_.Topology BigOperators

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov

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
  {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  {F : CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I) X L subseq}

attribute [local instance] CheegerGromov.Pointed.PointedRiemannianManifold.topology
  CheegerGromov.Pointed.PointedRiemannianManifold.charted CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  CheegerGromov.Pointed.PointedRiemannianManifold.t2 CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

private theorem curvatureOperator_nonnegative_of_pointed_admissible_pinching_eventually
    (C : CheegerGromov.Pointed.Convergence.MetricConvergenceData F)
    (hcanonical : ∀ k, C.domain k = CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData F k)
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
      CheegerGromov.Pointed.Convergence.metricSourceConvergesOn F (CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData F) K m := by
    have hc := C.converges K hK m
    rwa [show C.domain = CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData F from
      funext hcanonical] at hc
  intro x
  apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
  intro n c v w
  have hscalar := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_tendsto_of_metricCG_canonical_domains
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
    exact (((CheegerGromov.Pointed.Convergence.pointed_metric_inner_tendsto (fun K hK => hconv K hK 0) x (v i) (v j)).mul
      (CheegerGromov.Pointed.Convergence.pointed_metric_inner_tendsto (fun K hK => hconv K hK 0) x (w i) (w j))).sub
      ((CheegerGromov.Pointed.Convergence.pointed_metric_inner_tendsto (fun K hK => hconv K hK 0) x (v i) (w j)).mul
        (CheegerGromov.Pointed.Convergence.pointed_metric_inner_tendsto (fun K hK => hconv K hK 0) x (w i) (v j)))).const_mul _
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
    (hconv : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts G g g)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ᶠ i in atTop, ∀ x : M, curvatureOperatorLowerBoundAt (G i) x
      (metricAlgebraicCurvatureTensorAt (G i) x)
      (rescalePinchingFunction (Q i) Phi (metricScalarAt (G i) x))) :
    ∀ x : M, metricAlgebraicCurvatureTensorAt g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) := by
  intro x
  let P : CheegerGromov.Pointed.PointedRiemannianManifold I := {
    M := M, topology := inferInstance, charted := inferInstance, smooth := inferInstance,
    t2 := inferInstance, sigmaCompact := inferInstance, t2TangentBundle := inferInstance,
    basepoint := x, metric := g }
  let X : CheegerGromov.Pointed.PointedRiemannianSeq I := ⟨fun i => { P with metric := G i }⟩
  let F : CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps X P id := {
    partialDiffeomorph := fun _ => DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl M
    source_exhausts := ⟨fun _ => isOpen_univ, fun _ => subset_univ _,
      fun _ _ => ⟨0, fun _ _ => subset_univ _⟩⟩
    base_mem := fun _ => mem_univ _
    basepoint_map := fun _ => rfl }
  obtain ⟨C, hC, _⟩ := CheegerGromov.Pointed.exists_canonicalMetricConvergenceData_of_metric_extension F G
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
    (hconv : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts g g₀ g₀)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    {Q : ℕ → ℝ} (hscale : Tendsto Q atTop atTop)
    (hpinch : ∀ᶠ i in atTop, ∀ x : M, curvatureOperatorLowerBoundAt (g i) x
      (metricAlgebraicCurvatureTensorAt (g i) x)
      (rescalePinchingFunction (Q i) Phi (metricScalarAt (g i) x))) :
    ∀ x : M, metricAlgebraicCurvatureTensorAt g₀ x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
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
  have hconv' : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts g' g₀' g₀' :=
    Geometry.Metric.Convergence.metricCInfConvOnCompacts_pullbackCross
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
    change curvatureOperatorLowerBoundAt (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g i) f.symm) x
      (metricAlgebraicCurvatureTensorAt (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g i) f.symm) x) _
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_localPullMetric,
      curvatureOperatorLowerBoundAt_localPullMetric_iff]
    exact hi x
  have hnonneg :=
    curvatureOperator_nonnegative_of_metricCInf_admissible_pinching_of_innerProductSpace
      g' g₀' hconv' hPhi Q' hQ'pos hQ'top hpinching'
  intro x
  have hzero : curvatureOperatorLowerBoundAt g₀' x (metricAlgebraicCurvatureTensorAt g₀' x) 0 := by
    simpa only [curvatureOperatorLowerBoundAt, zero_mul, add_zero,
      mem_algebraicCurvatureOperatorNonnegativeCone] using hnonneg x
  change curvatureOperatorLowerBoundAt (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g₀ f.symm) x
    (metricAlgebraicCurvatureTensorAt (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g₀ f.symm) x) 0 at hzero
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_localPullMetric,
    curvatureOperatorLowerBoundAt_localPullMetric_iff] at hzero
  change curvatureOperatorLowerBoundAt g₀ x (metricAlgebraicCurvatureTensorAt g₀ x) 0 at hzero
  simpa only [curvatureOperatorLowerBoundAt, zero_mul, add_zero,
    mem_algebraicCurvatureOperatorNonnegativeCone] using hzero

end DifferentialGeometry.Geometry.Compactness.CheegerGromov

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov

open TopologicalSpace DifferentialGeometry.Geometry.Curvature

universe u uE uH

attribute [local instance] CheegerGromov.Pointed.PointedRiemannianManifold.topology CheegerGromov.Pointed.PointedRiemannianManifold.charted
  CheegerGromov.Pointed.PointedRiemannianManifold.smooth CheegerGromov.Pointed.PointedRiemannianManifold.t2
  CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem curvatureOperator_nonnegative_of_local_pinching_limit
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} I} {P : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} I}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M} {h : ∀ k n, ℝ → SmoothRiemannianMetric I (W k n)}
    {f : ℕ → ℕ} (hf : StrictMono f) {V : ℕ → Opens P.M} (hV : Monotone V)
    (hcover : ∀ x : P.M, ∃ k, x ∈ V k) {N : ℕ → ℕ}
    {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph I I ∞ (φ k j hj)}
    {G : ℝ → SmoothRiemannianMetric I P.M} {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ x : W k n,
      curvatureOperatorLowerBoundAt (h k n t) x (metricAlgebraicCurvatureTensorAt (h k n t) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt (h k n t) x))) :
    ∀ t ≤ 0, ∀ x : P.M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro t ht x
  obtain ⟨k, hxk⟩ := hcover x
  obtain ⟨l, hl⟩ := exists_nat_ge (-t)
  set n := max k l
  have hxn : x ∈ V n := hV (le_max_left k l) hxk
  have htn : t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0 := by
    refine ⟨?_, ht⟩
    have hh : (l : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right k l)
    push_cast
    linarith
  let _ : SigmaCompactSpace (V n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (V n).isOpen)
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  obtain ⟨i0, hi0⟩ := eventually_atTop.mp
    ((hψ.tendsto_atTop.eventually (eventually_ge_atTop (N n))).and
      ((hQ.comp hfψ).eventually (eventually_gt_atTop (0 : ℝ))))
  let seq : ℕ → SmoothRiemannianMetric I (V n) := fun i =>
    localPullMetric (h n (f (ψ (i + i0))) t) (φ n (ψ (i + i0)) (hi0 (i + i0) (by omega)).1)
      (hφ n (ψ (i + i0)) (hi0 (i + i0) (by omega)).1)
  have hconvU : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts seq ((G t).restrictOpen (V n))
      (P.metric.restrictOpen (V n)) := by
    intro K hK p η hη
    obtain ⟨j₀, hj₀⟩ := hconv n K hK p η hη
    refine ⟨j₀, fun i hi => ?_⟩
    obtain ⟨hi', hb⟩ := hj₀ (i + i0) (by omega)
    exact hb t htn
  have hpinchU : ∀ᶠ i in atTop, ∀ y : V n,
      curvatureOperatorLowerBoundAt (seq i) y (metricAlgebraicCurvatureTensorAt (seq i) y)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q (f (ψ (i + i0)))) Phi (metricScalarAt (seq i) y)) := by
    filter_upwards [(hfψ.comp (tendsto_add_atTop_nat i0)).eventually (hpinch n)] with i hi y
    have h1 := hi t htn (φ n (ψ (i + i0)) (hi0 (i + i0) (by omega)).1 y)
    rw [curvatureOperatorLowerBoundAt_localPullMetric_iff, metricScalarAt_localPull]
    exact h1
  have hnonneg := curvatureOperator_nonnegative_of_metricCInf_admissible_pinching seq
    ((G t).restrictOpen (V n)) (hconvU.change_reference ((G t).restrictOpen (V n))) hPhi
    ((hQ.comp hfψ).comp (tendsto_add_atTop_nat i0)) hpinchU ⟨x, hxn⟩
  exact (metricAlgebraicCurvatureTensorAt_restrictOpen_mem_curvatureOperatorNonnegativeCone_iff
    (G t) (V n) ⟨x, hxn⟩).mp hnonneg

section PinchingLimitWindow

open TopologicalSpace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

universe w

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem curvatureOperator_nonnegative_of_local_pinching_limit_on_window
    {X : PointedRiemannianSeq.{w, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {P : PointedRiemannianManifold.{w, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M} {h : ∀ k n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (W k n)}
    {f : ℕ → ℕ} (hf : StrictMono f) {V : ℕ → Opens P.M} (hV : Monotone V)
    (hcover : ∀ x : P.M, ∃ k, x ∈ V k) {N : ℕ → ℕ}
    {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (φ k j hj)}
    {T : ℝ} {c : ℕ → ℝ} (hcmono : Monotone c) (hcT : ∀ s ∈ Ioc (-T) 0, ∃ k, -c k < s)
    {G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M} {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-c k) 0,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-c k) 0, ∀ x : W k n,
      curvatureOperatorLowerBoundAt (h k n t) x (metricAlgebraicCurvatureTensorAt (h k n t) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt (h k n t) x))) :
    ∀ t ∈ Ioc (-T) 0, ∀ x : P.M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone := by
  intro t ht x
  obtain ⟨k, hxk⟩ := hcover x
  obtain ⟨l, hl⟩ := hcT t ht
  set n := max k l
  have hxn : x ∈ V n := hV (le_max_left k l) hxk
  have htn : t ∈ Icc (-c n) 0 :=
    ⟨(neg_le_neg (hcmono (le_max_right k l))).trans hl.le, ht.2⟩
  let _ : SigmaCompactSpace (V n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (V n).isOpen)
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  obtain ⟨i0, hi0⟩ := eventually_atTop.mp
    ((hψ.tendsto_atTop.eventually (eventually_ge_atTop (N n))).and
      ((hQ.comp hfψ).eventually (eventually_gt_atTop (0 : ℝ))))
  let seq : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (V n) := fun i =>
    localPullMetric (h n (f (ψ (i + i0))) t) (φ n (ψ (i + i0)) (hi0 (i + i0) (by omega)).1)
      (hφ n (ψ (i + i0)) (hi0 (i + i0) (by omega)).1)
  have hconvU : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts seq ((G t).restrictOpen (V n))
      (P.metric.restrictOpen (V n)) := by
    intro K hK p η hη
    obtain ⟨j₀, hj₀⟩ := hconv n K hK p η hη
    refine ⟨j₀, fun i hi => ?_⟩
    obtain ⟨hi', hb⟩ := hj₀ (i + i0) (by omega)
    exact hb t htn
  have hpinchU : ∀ᶠ i in atTop, ∀ y : V n,
      curvatureOperatorLowerBoundAt (seq i) y (metricAlgebraicCurvatureTensorAt (seq i) y)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q (f (ψ (i + i0)))) Phi (metricScalarAt (seq i) y)) := by
    filter_upwards [(hfψ.comp (tendsto_add_atTop_nat i0)).eventually (hpinch n)] with i hi y
    have h1 := hi t htn (φ n (ψ (i + i0)) (hi0 (i + i0) (by omega)).1 y)
    rw [curvatureOperatorLowerBoundAt_localPullMetric_iff, metricScalarAt_localPull]
    exact h1
  have hnonneg := curvatureOperator_nonnegative_of_metricCInf_admissible_pinching seq
    ((G t).restrictOpen (V n)) (hconvU.change_reference ((G t).restrictOpen (V n))) hPhi
    ((hQ.comp hfψ).comp (tendsto_add_atTop_nat i0)) hpinchU ⟨x, hxn⟩
  exact (metricAlgebraicCurvatureTensorAt_restrictOpen_mem_curvatureOperatorNonnegativeCone_iff
    (G t) (V n) ⟨x, hxn⟩).mp hnonneg

end PinchingLimitWindow

end DifferentialGeometry.Geometry.Compactness.CheegerGromov
