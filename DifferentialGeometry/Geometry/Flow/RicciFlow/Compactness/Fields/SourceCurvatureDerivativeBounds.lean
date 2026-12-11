module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.CurvatureDerivativeNormIdentity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedPullbackExtensions
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PullbackCurvatureDerivativeBounds

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Compactness.Fields
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
  {subseq : ℕ → ℕ}

attribute [local instance] Foundations.PointedFlowData.topology Foundations.PointedFlowData.charted
  Foundations.PointedFlowData.smooth Foundations.PointedFlowData.t2 Foundations.PointedFlowData.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem eventually_curvDerivNorm_gSeqExt_eq
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)
    (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    {K : Set P.M} (hK : IsCompact K) :
    ∀ᶠ i in atTop, ∀ t : ℝ, ∀ j : ℕ, ∀ x ∈ K,
      CurvatureOperator.Derivatives.curvDerivNorm j (gSeqExt Φ R bf hsrc i t) x =
        CurvatureOperator.Derivatives.curvDerivNorm j ((X.term (subseq i)).S.metric t) (Φ.map i x) := by
  filter_upwards [eventually_gSeqExt_eq_pullback Φ R bf hsrc K hK] with i hi
  obtain ⟨U, hU, hKU, hUΦ, hmetric⟩ := hi
  intro t j x hx
  have heq := CurvatureOperator.Derivatives.curvDerivNorm_eq_of_local_pullback
    (gSeqExt Φ R bf hsrc i t) ((X.term (subseq i)).S.metric t)
    (Φ.partialDiffeomorph i) ⟨U, hU⟩ hUΦ (hmetric t) j ⟨x, hKU hx⟩
  exact heq

theorem FlowMetricConvergenceData.exists_eventually_curvDerivNorm_bound
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)
    (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    {a b : ℝ} (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc a b)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn X.D co.gInf)
    (hreg : Icc a b ⊆ X.D.regular) (hboundary : BoundarylessManifold I P.M)
    {K : Set P.M} (hK : IsCompact K) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Icc a b, ∀ x ∈ K,
      CurvatureOperator.Derivatives.curvDerivNorm j (gSeqExt Φ R bf hsrc (co.φ k) t) x ≤ C := by
  obtain ⟨C, hC, N, hbound⟩ :=
    FlowMetricConvergenceData.exists_eventually_intrinsic_curvature_derivative_bound
      Φ R bf hsrc co hG hreg hboundary hK j
  refine ⟨C, hC, N, ?_⟩
  intro k hk t ht x hx
  rw [CurvatureOperator.Derivatives.curvDerivNorm, CurvatureOperator.Derivatives.curvDerivNormSq, CurvatureOperator.Derivatives.curvCovDeriv_normSq_eq]
  exact hbound k hk t ht x hx

theorem FlowMetricConvergenceData.exists_eventually_source_curvDerivNorm_bound
    (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)
    (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ)
    {a b : ℝ} (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc a b)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn X.D co.gInf)
    (hreg : Icc a b ⊆ X.D.regular) (hboundary : BoundarylessManifold I P.M)
    {K : Set P.M} (hK : IsCompact K) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Icc a b, ∀ x ∈ K,
      CurvatureOperator.Derivatives.curvDerivNorm j ((X.term (subseq (co.φ k))).S.metric t)
        (Φ.map (co.φ k) x) ≤ C := by
  obtain ⟨C, hC, N₁, hbound⟩ :=
    FlowMetricConvergenceData.exists_eventually_curvDerivNorm_bound
      Φ R bf hsrc co hG hreg hboundary hK j
  have heq := co.strictMono.tendsto_atTop.eventually
    (eventually_curvDerivNorm_gSeqExt_eq Φ R bf hsrc hK)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 heq
  refine ⟨C, hC, max N₁ N₂, ?_⟩
  intro k hk t ht x hx
  have hk₁ : N₁ ≤ k := (le_max_left _ _).trans hk
  have hk₂ : N₂ ≤ k := (le_max_right _ _).trans hk
  rw [← hN₂ k hk₂ t j x hx]
  exact hbound k hk₁ t ht x hx

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields
