module

public import Mathlib.Topology.Constructions
public import DifferentialGeometry.Geometry.Metric.Distance
public import DifferentialGeometry.Geometry.Metric.Comparison.RadialLipschitz
public import DifferentialGeometry.Geometry.Neck.CapCoordinates
public import DifferentialGeometry.Topology.Manifold.ClosedThreeBall
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.CurveVariation.WeakLength
public import DifferentialGeometry.Geometry.Metric.Cylinder
public import DifferentialGeometry.Topology.SigmaCompactOpen
public import DifferentialGeometry.Topology.Manifold.ImmersionRange
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Manifold.SmoothOrientation
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
public import DifferentialGeometry.Topology.Manifold.Orientation

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

abbrev NeckCylinder := Sphere 2 × ℝ
abbrev NeckCylinderModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

def shrinkingCylinderInner (v : Iio (1 : ℝ)) (x : NeckCylinder)
    (V W : TangentSpace NeckCylinderModel x) : ℝ :=
  2 * (1 - v.1) *
      ⟪mfderiv NeckCylinderModel ThreeModel (fun p : NeckCylinder => p.1.1) x V,
        mfderiv NeckCylinderModel ThreeModel (fun p : NeckCylinder => p.1.1) x W⟫_ℝ +
    ((fun (r s : ℝ) => r * s) : ℝ → ℝ → ℝ)
      (mfderiv NeckCylinderModel 𝓘(ℝ, ℝ) Prod.snd x V)
      (mfderiv NeckCylinderModel 𝓘(ℝ, ℝ) Prod.snd x W)

theorem exists_unique_shrinkingCylinderMetric (v : Iio (1 : ℝ)) :
    ∃! g : SmoothRiemannianMetric NeckCylinderModel NeckCylinder,
      ∀ x V W, g.inner x V W = shrinkingCylinderInner v x V W := by
  have key : ∀ (x : NeckCylinder) (V : TangentSpace NeckCylinderModel x),
      mfderiv NeckCylinderModel ThreeModel (fun p : NeckCylinder => (p.1.1 : ThreeSpace)) x V
        = DifferentialGeometry.Geometry.dIncl (E := ThreeSpace) (n := 2) x.1 V.1 := by
    intro x V
    rw [show (fun p : NeckCylinder => (p.1.1 : ThreeSpace)) =
        ((↑) : Sphere 2 → ThreeSpace) ∘ Prod.fst from rfl]
    rw [mfderiv_comp x
      ((contMDiff_coe_sphere (E := ThreeSpace) (n := 2) (m := ∞)).contMDiffAt.mdifferentiableAt
        (by simp))
      (mdifferentiableAt_fst (x := x))]
    rw [mfderiv_fst]
    rfl
  have hpos : 0 < 2 * (1 - v.1) := by
    have hv : (v.1 : ℝ) < 1 := v.2
    linarith
  let g : SmoothRiemannianMetric NeckCylinderModel NeckCylinder :=
    DifferentialGeometry.Geometry.Metric.cylinderMetric
      (scaleMetric (2 * (1 - v.1)) hpos
        (DifferentialGeometry.Geometry.roundMetric (E := ThreeSpace) (n := 2)))
  have hg : ∀ x V W, g.inner x V W = shrinkingCylinderInner v x V W := by
    intro x V W
    have hsndV : mfderiv NeckCylinderModel 𝓘(ℝ, ℝ) Prod.snd x V = V.2 := by
      rw [mfderiv_snd]
      rfl
    have hsndW : mfderiv NeckCylinderModel 𝓘(ℝ, ℝ) Prod.snd x W = W.2 := by
      rw [mfderiv_snd]
      rfl
    have hround : (DifferentialGeometry.Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner x.1 V.1 W.1 =
        ⟪DifferentialGeometry.Geometry.dIncl (E := ThreeSpace) (n := 2) x.1 V.1,
          DifferentialGeometry.Geometry.dIncl (E := ThreeSpace) (n := 2) x.1 W.1⟫_ℝ :=
      DifferentialGeometry.Geometry.roundMetric_inner (E := ThreeSpace) (n := 2) x.1 V.1 W.1
    have hcyl : g.inner x V W =
        2 * (1 - v.1) *
            (DifferentialGeometry.Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner x.1 V.1 W.1 +
          V.2 * W.2 := by
      simp only [g]
      rw [DifferentialGeometry.Geometry.Metric.cylinderMetric_inner]
      rw [DifferentialGeometry.scaleMetric_inner (I := 𝓡 2) (2 * (1 - v.1)) hpos
        (DifferentialGeometry.Geometry.roundMetric (E := ThreeSpace) (n := 2)) x.1 V.1 W.1]
    have hshrink : shrinkingCylinderInner v x V W =
        2 * (1 - v.1) *
            (DifferentialGeometry.Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner x.1 V.1 W.1 +
          V.2 * W.2 := by
      rw [shrinkingCylinderInner, key x V, key x W, hsndV, hsndW]
      exact (congrArg (fun t : ℝ => 2 * (1 - v.1) * t + V.2 * W.2) hround).symm
    rw [hcyl, hshrink]
  exact ⟨g, hg, fun g' hg' =>
    SmoothRiemannianMetric.ext_inner fun x v w => (hg' x v w).trans (hg x v w).symm⟩

def shrinkingCylinderMetric (v : Iio (1 : ℝ)) :
    SmoothRiemannianMetric NeckCylinderModel NeckCylinder :=
  Classical.choose (exists_unique_shrinkingCylinderMetric v)

def roundCylinderMetric : SmoothRiemannianMetric NeckCylinderModel NeckCylinder :=
  shrinkingCylinderMetric ⟨0, by norm_num⟩

def neckBuffer (δ : ℝ) : TopologicalSpace.Opens NeckCylinder :=
  ⟨{x | -δ⁻¹ - 1 < x.2 ∧ x.2 < δ⁻¹ + 1},
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const)⟩

def neckClosedTest (δ : ℝ) : Set (neckBuffer δ) :=
  {x | -δ⁻¹ ≤ x.1.2 ∧ x.1.2 ≤ δ⁻¹}

def neckCentralDomain (δ : ℝ) : Set (neckBuffer δ) :=
  {x | -δ⁻¹ < x.1.2 ∧ x.1.2 < δ⁻¹}

abbrev neckRetainedCollar (δ : ℝ) := {x : NeckCylinder // 0 ≤ x.2 ∧ x.2 < δ⁻¹}

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]

structure NormalizedNeck (h : SmoothRiemannianMetric ThreeModel M) (δ : ℝ) (k : ℕ) where
  delta_pos : 0 < δ
  delta_lt_one : δ < 1
  sphereMark : Sphere 2
  center : M
  chart : C(neckBuffer δ, M)
  chart_smooth : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ chart
  marked : chart ⟨(sphereMark, 0), by
    have := inv_pos.mpr delta_pos
    constructor <;> linarith⟩ = center
  scale : ℝ
  scale_pos : 0 < scale
  scale_scalar : scale = metricScalarAt h center
  normalizedMetric : SmoothRiemannianMetric NeckCylinderModel (neckBuffer δ)
  normalized_inner : ∀ x V W,
    normalizedMetric.inner x V W = scale * h.inner (chart x)
      (mfderiv NeckCylinderModel ThreeModel chart x V)
      (mfderiv NeckCylinderModel ThreeModel chart x W)
  closeness : metricDerivNormSupOn (neckClosedTest δ) k normalizedMetric
    (roundCylinderMetric.restrictOpen (neckBuffer δ))
    (roundCylinderMetric.restrictOpen (neckBuffer δ)) < δ

structure StaticCapScaffold where
  collarLength : ℝ
  collar_pos : 0 < collarLength
  positiveRadius : ℝ
  deepRadius : ℝ
  positiveRadius_pos : 0 < positiveRadius
  positive_lt_deep : positiveRadius < deepRadius
  deep_lt_one : deepRadius < 1
  deep_lt_cap : deepRadius < Geometry.Neck.StandardCap.standardCapL
  deep_tip_side : deepRadius < Geometry.Neck.StandardCap.standardCapRadiusOfZ (-2 * collarLength)

def standardCapClosedCore : Set ThreeSpace := Metric.closedBall 0 Geometry.Neck.StandardCap.standardCapL

theorem standardCapMetric_eq_metric :
    Geometry.Neck.StandardCap.standardCapMetric = DifferentialGeometry.Geometry.Neck.StandardCap.metric := by
  have hstd : ∀ (x v w : ThreeSpace),
      (DifferentialGeometry.Geometry.Neck.StandardCap.metric).inner x v w =
        standardCapInner x v w := by
    intro x v w
    by_cases hx : x = 0
    · subst x
      rw [DifferentialGeometry.Geometry.Neck.StandardCap.metric_inner_zero, standardCapInner,
        ite_eq_left rfl]
    · rw [DifferentialGeometry.Geometry.Neck.StandardCap.metric_inner_of_ne_zero hx,
        standardCapInner, ite_eq_right hx]
      rw [DifferentialGeometry.Geometry.Riemannian.radialBilinearField_apply]
      simp only [Geometry.Neck.StandardCap.standardCapWarp_eq_warpingFunction]
      field_simp
  refine SmoothRiemannianMetric.ext_inner fun x v w => ?_
  exact (Geometry.Neck.StandardCap.standardCapMetric_inner x v w).trans (hstd x v w).symm

theorem standardCap_edist_zero (x : ThreeSpace) :
    riemannianEDistOf Geometry.Neck.StandardCap.standardCapMetric 0 x = ENNReal.ofReal ‖x‖ := by
  rw [standardCapMetric_eq_metric]
  apply le_antisymm
  · simpa only [edist_dist, dist_zero_left] using
      DifferentialGeometry.Geometry.Metric.riemannianEDistOf_le_edist_of_inner_le
        (DifferentialGeometry.Geometry.Neck.StandardCap.metric)
        (fun x v => DifferentialGeometry.Geometry.Neck.StandardCap.metric_inner_le x v) 0 x
  · simpa only [norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] using
      DifferentialGeometry.Geometry.Metric.abs_norm_sub_le_riemannianEDistOf_of_radial_inner
        (DifferentialGeometry.Geometry.Neck.StandardCap.metric)
        (fun x => by
          rw [DifferentialGeometry.Geometry.Neck.StandardCap.metric_inner_radial,
            real_inner_self_eq_norm_sq])
        (fun x v => DifferentialGeometry.Geometry.Neck.StandardCap.metric_inner_radial x v)
        (fun x v => SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq
          (DifferentialGeometry.Geometry.Neck.StandardCap.metric) x x v) 0 x

def standardCapWindow (D : ℝ) : TopologicalSpace.Opens ThreeSpace :=
  ⟨{x | ‖x‖ < D + 1}, isOpen_lt continuous_norm continuous_const⟩

instance instSigmaCompactSpaceStandardCapWindow (D : ℝ) :
    SigmaCompactSpace (standardCapWindow D) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel (standardCapWindow D).isOpen)

def staticCapGluingRel (δ : ℝ) (ζ : Sphere 2 ≃ₜ Sphere 2)
    (x y : neckRetainedCollar δ ⊕ Topology.Manifold.ThreeBall) : Prop :=
  ∃ z : Sphere 2, ∃ hz : 0 < δ⁻¹,
    x = Sum.inr (Topology.Manifold.sphereToThreeBall z) ∧
      y = Sum.inl ⟨(ζ z, 0), le_rfl, hz⟩

abbrev StaticCapQuotient (δ : ℝ) (ζ : Sphere 2 ≃ₜ Sphere 2) :=
  Quotient (Relation.EqvGen.setoid (staticCapGluingRel δ ζ))

structure StaticCapWitness {h : SmoothRiemannianMetric ThreeModel M}
    {δ : ℝ} {k : ℕ} (neck : NormalizedNeck h δ k)
    (fixed : StaticCapScaffold) (D : ℝ) (m : ℕ) (ε : ℝ) where
  radius_pos : 0 < D
  accuracy_pos : 0 < ε
  Output : Type u
  [outputTopology : TopologicalSpace Output]
  [outputCharts : ChartedSpace ThreeSpace Output]
  [outputSmooth : IsManifold ThreeModel ∞ Output]
  [outputHausdorff : T2Space Output]
  [outputCountable : SecondCountableTopology Output]
  attaching : Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2
  [quotientCharts : ChartedSpace ThreeSpace (StaticCapQuotient δ attaching.toHomeomorph)]
  [quotientSmooth : IsManifold ThreeModel ∞ (StaticCapQuotient δ attaching.toHomeomorph)]
  quotientPresentation : StaticCapQuotient δ attaching.toHomeomorph ≃ₘ⟮ThreeModel, ThreeModel⟯ Output
  [retainedCharts : ChartedSpace (EuclideanHalfSpace 3) (neckRetainedCollar δ)]
  [retainedSmooth : IsManifold (𝓡∂ 3) ∞ (neckRetainedCollar δ)]
  retained_induced : IsSmoothEmbedding (𝓡∂ 3) NeckCylinderModel ∞
    (Subtype.val : neckRetainedCollar δ → NeckCylinder)
  [ballCharts : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall]
  [ballSmooth : IsManifold (𝓡∂ 3) ∞ Topology.Manifold.ThreeBall]
  ball_induced : IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞ (Subtype.val : Topology.Manifold.ThreeBall → ThreeSpace)
  retained : C(neckRetainedCollar δ, Output)
  cap : C(Topology.Manifold.ThreeBall, Output)
  retained_smooth : IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞ retained
  cap_smooth : IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞ cap
  retained_quotient : ∀ x, retained x = quotientPresentation (Quotient.mk _ (Sum.inl x))
  cap_quotient : ∀ x, cap x = quotientPresentation (Quotient.mk _ (Sum.inr x))
  cover : Set.range retained ∪ Set.range cap = univ
  overlap : Set.range retained ∩ Set.range cap = Set.range (cap.comp Topology.Manifold.sphereToThreeBall)
  boundary_eq : ∀ y, cap (Topology.Manifold.sphereToThreeBall y) =
    retained ⟨(attaching y, 0), le_rfl, inv_pos.mpr neck.delta_pos⟩
  tip : Output
  tip_interior : ∃ x : Topology.Manifold.ThreeBall, ‖x.1‖ < 1 ∧ cap x = tip
  metric : SmoothRiemannianMetric ThreeModel Output
  retainedMetric : SmoothRiemannianMetric (𝓡∂ 3) (neckRetainedCollar δ)
  retained_metric_output : ∀ x V W, retainedMetric.inner x V W =
    metric.inner (retained x) (mfderiv (𝓡∂ 3) ThreeModel retained x V)
      (mfderiv (𝓡∂ 3) ThreeModel retained x W)
  retained_metric_input : ∀ x V W,
    let inclusion : neckRetainedCollar δ → neckBuffer δ := fun y =>
      ⟨y.1, by
        have := inv_pos.mpr neck.delta_pos
        constructor <;> linarith [y.2.1, y.2.2]⟩
    retainedMetric.inner x V W = h.inner (neck.chart (inclusion x))
      (mfderiv (𝓡∂ 3) ThreeModel (neck.chart ∘ inclusion) x V)
      (mfderiv (𝓡∂ 3) ThreeModel (neck.chart ∘ inclusion) x W)
  window : C(standardCapWindow D, Output)
  window_smooth : IsSmoothEmbedding ThreeModel ThreeModel ∞ window
  window_tip : ∀ hx : (0 : ThreeSpace) ∈ standardCapWindow D, window ⟨0, hx⟩ = tip
  windowMetric : SmoothRiemannianMetric ThreeModel (standardCapWindow D)
  window_inner : ∀ x V W, windowMetric.inner x V W = neck.scale *
    metric.inner (window x) (mfderiv ThreeModel ThreeModel window x V)
      (mfderiv ThreeModel ThreeModel window x W)
  window_closeness : metricDerivNormSupOn {x : standardCapWindow D | ‖x.1‖ < D}
    m windowMetric (Geometry.Neck.StandardCap.standardCapMetric.restrictOpen (standardCapWindow D))
      (Geometry.Neck.StandardCap.standardCapMetric.restrictOpen (standardCapWindow D)) < ε
  [modelCoreCharts : ChartedSpace (EuclideanHalfSpace 3) standardCapClosedCore]
  [modelCoreSmooth : IsManifold (𝓡∂ 3) ∞ standardCapClosedCore]
  modelCore_induced : IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞
    (Subtype.val : standardCapClosedCore → ThreeSpace)
  capChart : C(standardCapClosedCore, Output)
  capChart_smooth : IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞ capChart
  capChart_range : Set.range capChart = Set.range cap
  capChart_boundary : ∀ y : Sphere 2, ∀ hx : Geometry.Neck.StandardCap.standardCapL • y.1 ∈ standardCapClosedCore,
    capChart ⟨Geometry.Neck.StandardCap.standardCapL • y.1, hx⟩ =
      retained ⟨(y, 0), le_rfl, inv_pos.mpr neck.delta_pos⟩
  capChart_tip : ∀ hx : (0 : ThreeSpace) ∈ standardCapClosedCore, capChart ⟨0, hx⟩ = tip
  window_deep : ∀ x : ThreeSpace, ‖x‖ ≤ fixed.deepRadius →
    ∀ hx : x ∈ standardCapWindow D, ∀ hc : x ∈ standardCapClosedCore,
      window ⟨x, hx⟩ = capChart ⟨x, hc⟩
  tipCoordinate : ℝ
  tipCoordinate_lower : -δ⁻¹ < tipCoordinate
  tipCoordinate_upper : tipCoordinate < -2 * fixed.collarLength - Geometry.Neck.StandardCap.standardCapL
  radial : ℝ → ℝ
  radial_continuous : ContinuousOn radial (Icc tipCoordinate 0)
  radial_monotone : MonotoneOn radial (Icc tipCoordinate 0)
  radial_range : MapsTo radial (Icc tipCoordinate 0) (Icc 0 Geometry.Neck.StandardCap.standardCapL)
  radial_smooth : ContDiffOn ℝ ∞ radial (Ioc tipCoordinate 0)
  radial_tip : radial tipCoordinate = 0
  radial_boundary : radial 0 = Geometry.Neck.StandardCap.standardCapL
  radial_derivative : ∀ z ∈ Ioc tipCoordinate 0,
    0 ≤ derivWithin radial (Icc tipCoordinate 0) z ∧
      derivWithin radial (Icc tipCoordinate 0) z ≤ 1
  radial_tip_germ : ∃ e : ℝ, 0 < e ∧ ∀ z ∈ Icc tipCoordinate (min 0 (tipCoordinate + e)),
    radial z = z - tipCoordinate
  radial_collar : ∀ z ∈ Icc (-2 * fixed.collarLength) 0,
    radial z = Geometry.Neck.StandardCap.standardCapRadiusOfZ z
  collapse : C(neckCentralDomain δ, Output)
  collapse_locallyLipschitz : ∀ x : neckCentralDomain δ, ∃ U ∈ 𝓝 x, ∃ L : ℝ≥0,
    ∀ y ∈ U, ∀ z ∈ U, riemannianEDistOf metric (collapse y) (collapse z) ≤
      L * riemannianEDistOf h (neck.chart y.1) (neck.chart z.1)
  collapse_retained : ∀ x : neckCentralDomain δ, ∀ hz : 0 ≤ x.1.1.2,
    collapse x = retained ⟨x.1.1, hz, x.2.2⟩
  collapse_tip : ∀ x : neckCentralDomain δ, x.1.1.2 ≤ tipCoordinate → collapse x = tip
  collapse_radial : ∀ x : neckCentralDomain δ,
    tipCoordinate < x.1.1.2 → x.1.1.2 ≤ 0 →
    ∀ hx : radial x.1.1.2 • x.1.1.1.1 ∈ standardCapClosedCore,
      collapse x = capChart ⟨radial x.1.1.2 • x.1.1.1.1, hx⟩
  collapse_length : ∀ (γ : ℝ → neckCentralDomain δ) (a b : ℝ),
    a ≤ b → ContinuousOn γ (Icc a b) →
    Geometry.Metric.CurveVariation.riemannianCurveLength h (fun t => neck.chart (γ t).1) a b ≠ ⊤ →
    Geometry.Metric.CurveVariation.riemannianCurveLength metric (fun t => collapse (γ t)) a b ≤
      Geometry.Metric.CurveVariation.riemannianCurveLength h (fun t => neck.chart (γ t).1) a b

attribute [instance] StaticCapWitness.outputTopology StaticCapWitness.outputCharts
  StaticCapWitness.outputSmooth StaticCapWitness.outputHausdorff StaticCapWitness.outputCountable

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

namespace StaticCapScaffold

def ofCollarLength (A : ℝ) (hA : 0 < A) : StaticCapScaffold := by
  have hL : 0 < Geometry.Neck.StandardCap.standardCapL := by
    rw [Geometry.Neck.StandardCap.standardCapL_eq_transitionEnd]
    exact DifferentialGeometry.RicciFlow.StandardCap.transitionEnd_pos
  let r := min (min (Geometry.Neck.StandardCap.standardCapL / 2) (Geometry.Neck.StandardCap.standardCapRadiusOfZ (-2 * A) / 2)) (1 / 2)
  have hr : 0 < r :=
    lt_min (lt_min (half_pos hL)
      (half_pos (Function.invFun Geometry.Neck.StandardCap.standardCapConformalCoordinate (-2 * A)).2)) (by norm_num)
  exact {
    collarLength := A
    collar_pos := hA
    positiveRadius := r / 2
    deepRadius := r
    positiveRadius_pos := half_pos hr
    positive_lt_deep := half_lt_self hr
    deep_lt_one := (min_le_right _ _).trans_lt (by norm_num)
    deep_lt_cap := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt
      (half_lt_self hL)
    deep_tip_side := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt
      (half_lt_self (Function.invFun Geometry.Neck.StandardCap.standardCapConformalCoordinate (-2 * A)).2) }

@[simp] theorem ofCollarLength_collarLength (A : ℝ) (hA : 0 < A) :
    (ofCollarLength A hA).collarLength = A := rfl

end StaticCapScaffold
end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Geometry.Neck.StandardCap

open DifferentialGeometry.Geometry.Riemannian

theorem norm_le_add_of_quad_edist
    (g : SmoothRiemannianMetric (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    {c : ℝ} (hc : 0 < c)
    (hu : ∀ (x : EuclideanSpace ℝ (Fin 3)) (v : TangentSpace (𝓡 3) x),
      metric.inner x v v ≤ c * g.inner x v v)
    {z y : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (ha : 0 ≤ a)
    (hzy : riemannianEDistOf (I := 𝓡 3) g z y ≤ ENNReal.ofReal a) :
    ‖y‖ ≤ ‖z‖ + Real.sqrt c * a := by
  have hf : ∀ y z : EuclideanSpace ℝ (Fin 3),
      ‖y‖ ≤ ‖z‖ +
        (riemannianEDistOf (I := 𝓡 3) metric y z).toReal := by
    intro y z
    have hfin : riemannianEDistOf (I := 𝓡 3) metric z y ≠ ⊤ :=
      riemannianEDistOf_ne_top (I := 𝓡 3) metric z y
    have hrad := ENNReal.toReal_mono hfin (radial_difference_le_edist z y)
    rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hrad
    have h1 : ‖y‖ - ‖z‖ ≤ |‖y‖ - ‖z‖| := le_abs_self _
    rw [riemannianEDistOf_comm]
    linarith
  exact DifferentialGeometry.Geometry.Metric.le_add_of_quad_le_of_edist_le
    (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
    metric g hc hu hf ha hzy

end DifferentialGeometry.Geometry.Neck.StandardCap

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Surgery.Topology

theorem isPreconnected_neckCentralDomain (δ : ℝ) : IsPreconnected (neckCentralDomain δ) := by
  apply (_root_.Topology.IsInducing.subtypeVal.isPreconnected_image).mp
  have himage : (Subtype.val : neckBuffer δ → NeckCylinder) '' neckCentralDomain δ =
      (univ : Set (Sphere 2)) ×ˢ Ioo (-δ⁻¹) δ⁻¹ := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_univ _, hq⟩
    · rintro ⟨_, hp⟩
      refine ⟨⟨p, ?_⟩, hp, rfl⟩
      change -δ⁻¹ - 1 < p.2 ∧ p.2 < δ⁻¹ + 1
      constructor <;> linarith [hp.1, hp.2]
  erw [himage]
  exact isPreconnected_univ.prod isPreconnected_Ioo

theorem isCompact_standardCapWindow_norm_le (D : ℝ) :
    IsCompact {y : standardCapWindow D | ‖y.val‖ ≤ D} := by
  rw [Subtype.isCompact_iff]
  have himage : Subtype.val '' {y : standardCapWindow D | ‖y.val‖ ≤ D} =
      Metric.closedBall (0 : ThreeSpace) D := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hz
      have hz' : ‖z‖ ≤ D := by simpa using hz
      exact ⟨⟨z, show ‖z‖ < D + 1 by linarith⟩, hz', rfl⟩
  rw [himage]
  exact isCompact_closedBall 0 D

variable (δ : ℝ) (ζ a : Sphere 2 ≃ₜ Sphere 2) (B : Topology.Manifold.ThreeBall ≃ₜ Topology.Manifold.ThreeBall)
  (hboundary : ∀ y, B (Topology.Manifold.sphereToThreeBall y) = Topology.Manifold.sphereToThreeBall (a y))

include hboundary in
theorem staticCapGluingRel_reparametrize_iff
    (x y : neckRetainedCollar δ ⊕ Topology.Manifold.ThreeBall) :
    staticCapGluingRel δ (a.trans ζ) x y ↔
      staticCapGluingRel δ ζ
        (Homeomorph.sumCongr (Homeomorph.refl (neckRetainedCollar δ)) B x)
        (Homeomorph.sumCongr (Homeomorph.refl (neckRetainedCollar δ)) B y) := by
  let e := Homeomorph.sumCongr (Homeomorph.refl (neckRetainedCollar δ)) B
  constructor
  · rintro ⟨z, hz, rfl, rfl⟩
    refine ⟨a z, hz, ?_, rfl⟩
    exact congrArg Sum.inr (hboundary z)
  · rintro ⟨z, hz, hx, hy⟩
    refine ⟨a.symm z, hz, ?_, ?_⟩
    · apply e.injective
      change e x = Sum.inr (B (Topology.Manifold.sphereToThreeBall (a.symm z)))
      rw [hboundary, a.apply_symm_apply]
      exact hx
    · apply e.injective
      change e y = Sum.inl (⟨(ζ (a (a.symm z)), 0), le_rfl, hz⟩ : neckRetainedCollar δ)
      rw [a.apply_symm_apply]
      exact hy

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
theorem NormalizedNeck.isOpenEmbedding_chart {h : SmoothRiemannianMetric ThreeModel M} {δ : ℝ} {k : ℕ}
    (N : NormalizedNeck h δ k) : Topology.IsOpenEmbedding N.chart :=
  ⟨N.chart_smooth.isEmbedding, Manifold.isOpen_range_of_isSmoothEmbedding
    (by simp [ThreeSpace]) N.chart_smooth⟩

theorem nonempty_tangentOrientationSection_standardCapWindow (D : ℝ) :
    Nonempty (TangentOrientationSection (standardCapWindow D)) := by
  let e := (finCongr (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)).symm
  let o := DifferentialGeometry.Topology.Manifold.euclideanSmoothOrientation
    (EuclideanSpace ℝ (Fin 3))
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) e
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation))
  obtain ⟨O, _⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation
      (𝓡 3) o
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  let O₃ : DifferentialGeometry.ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3 :=
    cast (congrArg (fun n =>
      DifferentialGeometry.ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) hdim) O
  let oE : TangentOrientationSection (EuclideanSpace ℝ (Fin 3)) :=
    { orientation := O₃.orientation, locally_constant := O₃.locally_constant }
  exact ⟨oE.restrictOpen (standardCapWindow D)⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Geometry.Neck

theorem mem_neckBuffer_iff {δ : ℝ}
    {z : DifferentialGeometry.RicciFlow.Surgery.Topology.NeckCylinder} :
    z ∈ DifferentialGeometry.RicciFlow.Surgery.Topology.neckBuffer δ ↔
      -δ⁻¹ - 1 < z.2 ∧ z.2 < δ⁻¹ + 1 :=
  Iff.rfl

end DifferentialGeometry.Geometry.Neck
