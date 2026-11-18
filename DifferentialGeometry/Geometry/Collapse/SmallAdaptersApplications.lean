module

public import DifferentialGeometry.Analysis.InnerProductSpace.RetainedCoordinateInverse
public import DifferentialGeometry.Geometry.Collapse.RadialNormalizationRow
public import DifferentialGeometry.Geometry.Comparison.AdaptedStabilityRiemannian
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
public import DifferentialGeometry.Geometry.Metric.RadialConeData

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_radial_smooth_unit_ball (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4)
    {p : M} {C : Type*} [MetricSpace C] {o : C} {δ e : ℝ}
    (φ : KleinerLottApprox p o δ) (HC : RadialConeData o)
    (hsec : ∀ y ∈ Metric.ball p 400, SectionalBoundedBelowAt g y (-(1 / 60) ^ 2))
    (hδ : δ < radialSmoothingConeError (ε / 4)) (he : 0 < e) (he1 : e < 1 / 40) :
    ∃ η : M → ℝ, η p = 0 ∧
      ∀ q, 1 / 10 ≤ dist p q → dist p q ≤ 10 → ∀ lam (hlam : 80 ≤ lam),
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => lam * (η x - η q))
          (riemannianBallOf (scaleMetric (lam ^ 2) (by nlinarith) g) q 1) ∧
        ∀ x ∈ riemannianBallOf (scaleMetric (lam ^ 2) (by nlinarith) g) q 1,
          |lam * (η x - η q) - (lam * dist p x - lam * dist p q)| < ε := by
  obtain ⟨δ₀, _hδpos, hδ₀, hmain⟩ := exists_centered_buffered_radialFunction g hEnorm hε hε4
  have hδ' : δ < δ₀ := by rwa [hδ₀]
  obtain ⟨η, _hLip, _hO, _hclose, _hout, _hdiff, _hη0, hηp, _hgrad, _hlevels,
    _hsub, _hreg, hnorm⟩ := hmain p C o δ φ HC hsec hδ' e he he1
  refine ⟨η, hηp, ?_⟩
  intro q hq1 hq2 lam hlam
  have h := hnorm q hq1 hq2 lam hlam
  exact ⟨h.1, h.2.2.2.2.2.2⟩

end DifferentialGeometry.Geometry.Collapse
