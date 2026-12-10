module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Scale.Transfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Predicates
public import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume
public import DifferentialGeometry.Geometry.Metric.Restriction.Ball

@[expose] public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman

noncomputable section

open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M]
  [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

def KappaNoncollapsedOnAllScales
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (kappa : Real) : Prop :=
  0 < kappa ∧
    ∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D)
      (B : Noncollapsing.FlowMetricBall S t), B.IsRmControlled → B.IsKappaNoncollapsed kappa

theorem kappa_noncollapsed_on_all_scales_iff
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {kappa : Real} :
  KappaNoncollapsedOnAllScales S D kappa ↔
      0 < kappa ∧
        ∀ rho : Real, 0 < rho → Noncollapsing.KappaNoncollapsedBelowScale S D kappa rho := by
  constructor
  · rintro ⟨hkappa, hS⟩
    refine ⟨hkappa, ?_⟩
    intro rho hrho
    exact ⟨hrho, by
      intro t B _hBrho hB
      exact hS t B hB⟩
  · rintro ⟨hkappa, hS⟩
    refine ⟨hkappa, ?_⟩
    intro t B hB
    let rho : Real := B.radius + 1
    have hrho : 0 < rho := by
      dsimp only [rho]
      linarith [B.radius_pos]
    have hbelow := hS rho hrho
    exact hbelow.2 t B (by
      dsimp only [rho]
      linarith) hB

theorem kappa_noncollapsed_on_all_scales_of_kappa_le
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {kappa kappa' : Real}
    (hS : KappaNoncollapsedOnAllScales S D kappa')
    (hkappa : 0 < kappa) (hkappa_le : kappa ≤ kappa') :
    KappaNoncollapsedOnAllScales S D kappa := by
  refine ⟨hkappa, ?_⟩
  intro t B hB
  rcases hS.2 t B hB with ⟨_, hvol⟩
  refine ⟨hkappa, ?_⟩
  exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hkappa_le) le_rfl).trans hvol

theorem parabolic_noncollapse_all_scales
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau R : Real) (hR : 0 < R) (htau : tau ∈ D.carrier)
    {kappa : Real} (hS : KappaNoncollapsedOnAllScales S D kappa) :
    KappaNoncollapsedOnAllScales
      (parabolicSolution (I := I) S tau R hR) (DifferentialGeometry.RicciFlow.parabolicInterval D tau R htau) kappa := by
  apply (kappa_noncollapsed_on_all_scales_iff).2
  refine ⟨hS.1, ?_⟩
  intro rho hrho
  have hsqrt : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  let rho₀ : Real := rho / Real.sqrt R
  have hrho₀ : 0 < rho₀ := by
    dsimp only [rho₀]
    exact div_pos hrho hsqrt
  have hbelow := ((kappa_noncollapsed_on_all_scales_iff).1 hS).2 rho₀ hrho₀
  have hpara := parabolic_noncollapse (I := I) S tau R hR htau kappa rho₀ hbelow
  have hscale : Real.sqrt R * rho₀ = rho := by
    dsimp only [rho₀]
    field_simp [ne_of_gt hsqrt]
  simpa only [hscale] using hpara

end

end DifferentialGeometry.RicciFlow.Perelman

section x_descaf_design_111_08

set_option autoImplicit false

noncomputable section

open Set Manifold MeasureTheory
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem SpatiallyKappaNoncollapsedBelowScale.restrictOpen
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {kappa rho : ℝ}
    (h : SpatiallyKappaNoncollapsedBelowScale S D kappa rho) (U : TopologicalSpace.Opens M)
    (hU : IsClosed (U : Set M)) :
    letI : SigmaCompactSpace U := hU.sigmaCompactSpace
    SpatiallyKappaNoncollapsedBelowScale (solutionOnRestrictOpen S U) D kappa rho := by
  let : SigmaCompactSpace U := hU.sigmaCompactSpace
  refine ⟨h.1, ?_⟩
  intro t B hr hRm
  let B' : Noncollapsing.FlowMetricBall S t := ⟨B.center.val, B.radius, B.radius_pos⟩
  have hset : B'.set = (Subtype.val : U → M) '' B.set :=
    riemannianBallOf_eq_image_restrictOpen_of_isClosed (S.metric t) U hU B.center B.radius
  have hpre : B.set = (Subtype.val : U → M) ⁻¹' B'.set := by
    rw [hset, preimage_image_eq _ Subtype.val_injective]
  have hsubset : B'.set ⊆ U := by
    rw [hset]
    rintro y ⟨x, _, rfl⟩
    exact x.property
  have hRm' : B'.IsSpatiallyRmControlled := by
    intro y hy
    rw [hset] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hsec : metricRm04 (I := I) (M := U) ((S.metric t).restrictOpen U) x =
        metricRm04 (I := I) (M := M) (S.metric t) x.val := by
      ext slots
      have heq := RicciRestriction.metricRm04_restrictOpen_eval (I := I) (S.metric t) U x slots
      simp only [mfderiv_subtype_val_apply] at heq
      exact heq
    have hnorm : Noncollapsing.FlowMetricBall.rmNormSq (solutionOnRestrictOpen S U) t x =
        Noncollapsing.FlowMetricBall.rmNormSq S t x.val := by
      change normSq0S ((S.metric t).restrictOpen U) x 4
          (metricRm04 ((S.metric t).restrictOpen U) x) =
        normSq0S (S.metric t) x.val 4 (metricRm04 (S.metric t) x.val)
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_restrictOpen_apply, hsec]
    simpa only [hnorm] using hRm x hx
  have hvol : B.volume = B'.volume := by
    have hmeas : MeasurableSet B'.set := by
      have hd : Continuous (fun y : M ↦
          riemannianEDistOf (S.metric t) B'.center y) := by
        simpa only [riemannianEDistOf] using
          continuous_riemannianEDist (S.metric t) B'.center
      exact (isOpen_lt hd continuous_const).measurableSet
    change riemannianVolumeMeasure (I := I) (M := U) ((S.metric t).restrictOpen U)
        B.set = riemannianVolumeMeasure (I := I) (M := M) (S.metric t) B'.set
    rw [hpre]
    exact Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
      (S.metric t) U hmeas hsubset
  have hnc := h.2 t B' hr hRm'
  exact ⟨hnc.1, hvol ▸ hnc.2⟩

end DifferentialGeometry.RicciFlow.Perelman

end

end x_descaf_design_111_08
