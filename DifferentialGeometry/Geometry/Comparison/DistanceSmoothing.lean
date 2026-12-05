module

public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.LocalizedDistanceSmoothing
public import DifferentialGeometry.Geometry.Metric.TangentNorm
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.FirstVariation
public import DifferentialGeometry.Geometry.Exponential.FiniteMetric.SmoothAgreement
public import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
public import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Analysis


namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompleteSpace M] in
omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem sqrt_gInner_gradFun_le_of_lipschitzWith (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {f : M → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {x : M}
    (hx : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ L :=
  grad_norm_le_lip_ne g (fun y z => by
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm, ← IsRiemannianManifold.out (I := I)]
    exact hf.edist_le_mul y z) hx

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [MetricSpace M]
  [SigmaCompactSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem gInner_self_nonneg_of_isMetricNorm {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g) {x : M} (z : TangentSpace I x) :
    0 ≤ g.inner x z z := by
  have h := DifferentialGeometry.Geometry.Metric.norm_tangent_eq_sqrt_gInner hEnorm z
  by_contra hneg
  push Not at hneg
  have hcs := abs_inner_le_sqrt_mul_sqrt g x z z
  rw [Real.sqrt_eq_zero'.mpr hneg.le, mul_zero] at hcs
  linarith [abs_pos.mpr hneg.ne]

theorem _root_.DifferentialGeometry.Geometry.Comparison.exists_distance_smoothing_with_gradient (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {ε δ e : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {A U C : Set M}
    (hA : IsClosed A) (hAne : A.Nonempty) (hU : IsOpen U) (hUA : U ⊆ Aᶜ)
    (hdiam : ∀ q ∈ U, ∀ v ∈ minimizingDirectionsTo g hEnorm A q,
      ∀ v' ∈ minimizingDirectionsTo g hEnorm A q, Real.sqrt (g.inner q (v - v') (v - v')) ≤ δ)
    (hδ : δ < ε ^ 2 / 20) (hC : IsCompact C) (hCU : C ⊆ U) (he : 0 < e) :
    ∃ F : M → ℝ, ∃ O : Set M, IsOpen O ∧ C ⊆ O ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O ∧
      (∀ x, |F x - infDist x A| < e) ∧ (∀ x, x ∉ U → F x = infDist x A) ∧
      (∀ x y, |(F x - infDist x A) - (F y - infDist y A)| ≤ ε * dist x y) ∧
      LipschitzWith (Real.toNNReal (1 + ε)) F ∧
      ∀ x ∈ C, ∀ v ∈ minimizingDirectionsTo g hEnorm A x,
        Real.sqrt (g.inner x (gradFun g F x + v) (gradFun g F x + v)) < ε := by
  set ε' := ε ^ 2 / 5 with hε'_def
  have hε' : 0 < ε' := by positivity
  have hε'ε : ε' ≤ ε := by rw [hε'_def]; nlinarith
  obtain ⟨F, O, hO, hCO, hFO, hclose, hout, hdiff, hlip⟩ :=
    exists_localized_distance_smoothing g hEnorm hε' hA hAne hU hUA
      (fun q hq v hv v' hv' => (hdiam q hq v hv v' hv').trans_lt (by rw [hε'_def]; linarith))
      hC hCU he
  refine ⟨F, O, hO, hCO, hFO, hclose, hout, fun x y => (hdiff x y).trans
    (mul_le_mul_of_nonneg_right hε'ε dist_nonneg), hlip.weaken ?_, fun x hx v hv => ?_⟩
  · exact Real.toNNReal_le_toNNReal (by linarith)
  have hxA : x ∉ A := hUA (hCU hx)
  have hFx : MDifferentiableAt I 𝓘(ℝ, ℝ) F x :=
    (hFO.contMDiffAt (hO.mem_nhds (hCO hx))).mdifferentiableAt (by simp)
  have hv' : v ∈ Bundle.ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo g A x := by
    refine ⟨hv.1, ?_⟩
    rw [show g.expMap (⟨x, Metric.infDist x A • v⟩ : TangentBundle I M) =
        intrinsicGeodesic g hEnorm x v (Metric.infDist x A) from
      Bundle.ContMDiffRiemannianMetric.expMap_smul_eq_intrinsicGeodesic g hEnorm x v
        (Metric.infDist x A)]
    exact hv.2
  have hfirst :=
    DifferentialGeometry.Geometry.Comparison.abs_mvfderiv_add_inner_le_of_lipschitz_infDist
      (g := g) (r := ⊤) le_top hEnorm hA hxA hFx hε'.le (fun y => hdiff y x) hv' v
  have hin : g.inner x (gradFun g F x) v ≤ -(1 - ε') := by
    have h := (abs_le.mp hfirst).2
    rw [hv.1, Real.sqrt_one, mul_one] at h
    change g.inner x (gradientFun (I := I) g F x) v ≤ -(1 - ε')
    rw [inner_gradientFun]
    linarith
  have hgr := sqrt_gInner_gradFun_le_of_lipschitzWith g hEnorm hlip hFx
  rw [Real.coe_toNNReal _ (by linarith)] at hgr
  have hnn := gInner_self_nonneg_of_isMetricNorm hEnorm (gradFun g F x)
  have hsq : g.inner x (gradFun g F x) (gradFun g F x) ≤ (1 + ε') ^ 2 := by
    have h := Real.sq_sqrt hnn
    nlinarith [Real.sqrt_nonneg (g.inner x (gradFun g F x) (gradFun g F x))]
  have hexp : g.inner x (gradFun g F x + v) (gradFun g F x + v) =
      g.inner x (gradFun g F x) (gradFun g F x) + 2 * g.inner x (gradFun g F x) v +
        g.inner x v v := by
    simp only [map_add, add_apply, g.symm x v (gradFun g F x)]
    ring
  rw [Real.sqrt_lt' hε, hexp, hv.1]
  rw [hε'_def] at hsq hin
  nlinarith

end DifferentialGeometry.Geometry.Collapse
