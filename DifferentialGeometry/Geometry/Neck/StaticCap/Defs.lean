module

public import DifferentialGeometry.Geometry.Metric.CurveVariation.WeakLength
public import DifferentialGeometry.Geometry.Metric.Cylinder
public import DifferentialGeometry.Geometry.Neck.CapCoordinates
public import DifferentialGeometry.Topology.Manifold.ClosedThreeBall

public section

noncomputable section

open Bundle Manifold Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck.StaticCap

universe u

abbrev NeckCylinder := DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ
abbrev NeckCylinderModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

@[expose] def shrinkingCylinderInner (v : Iio (1 : ℝ)) (x : NeckCylinder)
    (V W : TangentSpace NeckCylinderModel x) : ℝ :=
  2 * (1 - v.1) *
      ⟪mfderiv NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun p : NeckCylinder => p.1.1) x V,
        mfderiv NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun p : NeckCylinder => p.1.1) x W⟫_ℝ +
    ((fun (r s : ℝ) => r * s) : ℝ → ℝ → ℝ)
      (mfderiv NeckCylinderModel 𝓘(ℝ, ℝ) Prod.snd x V)
      (mfderiv NeckCylinderModel 𝓘(ℝ, ℝ) Prod.snd x W)

theorem exists_unique_shrinkingCylinderMetric (v : Iio (1 : ℝ)) :
    ∃! g : SmoothRiemannianMetric NeckCylinderModel NeckCylinder,
      ∀ x V W, g.inner x V W = shrinkingCylinderInner v x V W := by
  have key : ∀ (x : NeckCylinder) (V : TangentSpace NeckCylinderModel x),
      mfderiv NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun p : NeckCylinder => (p.1.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) x V
        = DifferentialGeometry.Geometry.dIncl (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2) x.1 V.1 := by
    intro x V
    rw [show (fun p : NeckCylinder => (p.1.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) =
        ((↑) : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∘ Prod.fst from rfl]
    rw [mfderiv_comp x
      ((contMDiff_coe_sphere (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2) (m := ∞)).contMDiffAt.mdifferentiableAt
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
        (DifferentialGeometry.Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)))
  have hg : ∀ x V W, g.inner x V W = shrinkingCylinderInner v x V W := by
    intro x V W
    have hsndV : mfderiv NeckCylinderModel 𝓘(ℝ, ℝ) Prod.snd x V = V.2 := by
      rw [mfderiv_snd]
      rfl
    have hsndW : mfderiv NeckCylinderModel 𝓘(ℝ, ℝ) Prod.snd x W = W.2 := by
      rw [mfderiv_snd]
      rfl
    have hround : (DifferentialGeometry.Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).inner x.1 V.1 W.1 =
        ⟪DifferentialGeometry.Geometry.dIncl (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2) x.1 V.1,
          DifferentialGeometry.Geometry.dIncl (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2) x.1 W.1⟫_ℝ :=
      DifferentialGeometry.Geometry.roundMetric_inner (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2) x.1 V.1 W.1
    have hcyl : g.inner x V W =
        2 * (1 - v.1) *
            (DifferentialGeometry.Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).inner x.1 V.1 W.1 +
          V.2 * W.2 := by
      simp only [g]
      rw [DifferentialGeometry.Geometry.Metric.cylinderMetric_inner]
      rw [DifferentialGeometry.scaleMetric_inner (I := 𝓡 2) (2 * (1 - v.1)) hpos
        (DifferentialGeometry.Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)) x.1 V.1 W.1]
    have hshrink : shrinkingCylinderInner v x V W =
        2 * (1 - v.1) *
            (DifferentialGeometry.Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).inner x.1 V.1 W.1 +
          V.2 * W.2 := by
      rw [shrinkingCylinderInner, key x V, key x W, hsndV, hsndW]
      exact (congrArg (fun t : ℝ => 2 * (1 - v.1) * t + V.2 * W.2) hround).symm
    rw [hcyl, hshrink]
  exact ⟨g, hg, fun g' hg' =>
    SmoothRiemannianMetric.ext_inner fun x v w => (hg' x v w).trans (hg x v w).symm⟩

@[expose] def shrinkingCylinderMetric (v : Iio (1 : ℝ)) :
    SmoothRiemannianMetric NeckCylinderModel NeckCylinder :=
  Classical.choose (exists_unique_shrinkingCylinderMetric v)

@[expose] def roundCylinderMetric : SmoothRiemannianMetric NeckCylinderModel NeckCylinder :=
  shrinkingCylinderMetric ⟨0, by norm_num⟩

@[expose] def neckBuffer (δ : ℝ) : TopologicalSpace.Opens NeckCylinder :=
  ⟨{x | -δ⁻¹ - 1 < x.2 ∧ x.2 < δ⁻¹ + 1},
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const)⟩

@[expose] def neckClosedTest (δ : ℝ) : Set (neckBuffer δ) :=
  {x | -δ⁻¹ ≤ x.1.2 ∧ x.1.2 ≤ δ⁻¹}

@[expose] def neckCentralDomain (δ : ℝ) : Set (neckBuffer δ) :=
  {x | -δ⁻¹ < x.1.2 ∧ x.1.2 < δ⁻¹}

abbrev neckRetainedCollar (δ : ℝ) := {x : NeckCylinder // 0 ≤ x.2 ∧ x.2 < δ⁻¹}

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]

structure NormalizedNeck (h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (δ : ℝ) (k : ℕ) where
  delta_pos : 0 < δ
  delta_lt_one : δ < 1
  sphereMark : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2
  center : M
  chart : C(neckBuffer δ, M)
  chart_smooth : IsSmoothEmbedding NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ chart
  marked : chart ⟨(sphereMark, 0), by
    have := inv_pos.mpr delta_pos
    constructor <;> linarith⟩ = center
  scale : ℝ
  scale_pos : 0 < scale
  scale_scalar : scale = metricScalarAt h center
  normalizedMetric : SmoothRiemannianMetric NeckCylinderModel (neckBuffer δ)
  normalized_inner : ∀ x V W,
    normalizedMetric.inner x V W = scale * h.inner (chart x)
      (mfderiv NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel chart x V)
      (mfderiv NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel chart x W)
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
  deep_lt_cap : deepRadius < DifferentialGeometry.Geometry.Neck.standardCapL
  deep_tip_side : deepRadius < DifferentialGeometry.Geometry.Neck.standardCapRadiusOfZ (-2 * collarLength)

@[expose] def standardCapClosedCore : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := Metric.closedBall 0 DifferentialGeometry.Geometry.Neck.standardCapL

@[expose] def standardCapWindow (D : ℝ) : TopologicalSpace.Opens DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace :=
  ⟨{x | ‖x‖ < D + 1}, isOpen_lt continuous_norm continuous_const⟩

instance instSigmaCompactSpaceStandardCapWindow (D : ℝ) :
    SigmaCompactSpace (standardCapWindow D) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel (standardCapWindow D).isOpen)

@[expose] def staticCapGluingRel (δ : ℝ) (ζ : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₜ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
    (x y : neckRetainedCollar δ ⊕ Topology.Manifold.ThreeBall) : Prop :=
  ∃ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, ∃ hz : 0 < δ⁻¹,
    x = Sum.inr (Topology.Manifold.sphereToThreeBall z) ∧
      y = Sum.inl ⟨(ζ z, 0), le_rfl, hz⟩

abbrev StaticCapQuotient (δ : ℝ) (ζ : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₜ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :=
  Quotient (Relation.EqvGen.setoid (staticCapGluingRel δ ζ))

structure StaticCapWitness {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M}
    {δ : ℝ} {k : ℕ} (neck : NormalizedNeck h δ k)
    (fixed : StaticCapScaffold) (D : ℝ) (m : ℕ) (ε : ℝ) where
  radius_pos : 0 < D
  accuracy_pos : 0 < ε
  Output : Type u
  [outputTopology : TopologicalSpace Output]
  [outputCharts : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Output]
  [outputSmooth : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Output]
  [outputHausdorff : T2Space Output]
  [outputCountable : SecondCountableTopology Output]
  attaching : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2
  [quotientCharts : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (StaticCapQuotient δ attaching.toHomeomorph)]
  [quotientSmooth : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (StaticCapQuotient δ attaching.toHomeomorph)]
  quotientPresentation : StaticCapQuotient δ attaching.toHomeomorph ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ Output
  [retainedCharts : ChartedSpace (EuclideanHalfSpace 3) (neckRetainedCollar δ)]
  [retainedSmooth : IsManifold (𝓡∂ 3) ∞ (neckRetainedCollar δ)]
  retained_induced : IsSmoothEmbedding (𝓡∂ 3) NeckCylinderModel ∞
    (Subtype.val : neckRetainedCollar δ → NeckCylinder)
  [ballCharts : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall]
  [ballSmooth : IsManifold (𝓡∂ 3) ∞ Topology.Manifold.ThreeBall]
  ball_induced : IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Subtype.val : Topology.Manifold.ThreeBall → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
  retained : C(neckRetainedCollar δ, Output)
  cap : C(Topology.Manifold.ThreeBall, Output)
  retained_smooth : IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ retained
  cap_smooth : IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ cap
  retained_quotient : ∀ x, retained x = quotientPresentation (Quotient.mk _ (Sum.inl x))
  cap_quotient : ∀ x, cap x = quotientPresentation (Quotient.mk _ (Sum.inr x))
  cover : Set.range retained ∪ Set.range cap = univ
  overlap : Set.range retained ∩ Set.range cap = Set.range (cap.comp Topology.Manifold.sphereToThreeBall)
  boundary_eq : ∀ y, cap (Topology.Manifold.sphereToThreeBall y) =
    retained ⟨(attaching y, 0), le_rfl, inv_pos.mpr neck.delta_pos⟩
  tip : Output
  tip_interior : ∃ x : Topology.Manifold.ThreeBall, ‖x.1‖ < 1 ∧ cap x = tip
  metric : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel Output
  retainedMetric : SmoothRiemannianMetric (𝓡∂ 3) (neckRetainedCollar δ)
  retained_metric_output : ∀ x V W, retainedMetric.inner x V W =
    metric.inner (retained x) (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel retained x V)
      (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel retained x W)
  retained_metric_input : ∀ x V W,
    let inclusion : neckRetainedCollar δ → neckBuffer δ := fun y =>
      ⟨y.1, by
        have := inv_pos.mpr neck.delta_pos
        constructor <;> linarith [y.2.1, y.2.2]⟩
    retainedMetric.inner x V W = h.inner (neck.chart (inclusion x))
      (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (neck.chart ∘ inclusion) x V)
      (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (neck.chart ∘ inclusion) x W)
  window : C(standardCapWindow D, Output)
  window_smooth : IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ window
  window_tip : ∀ hx : (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ standardCapWindow D, window ⟨0, hx⟩ = tip
  windowMetric : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (standardCapWindow D)
  window_inner : ∀ x V W, windowMetric.inner x V W = neck.scale *
    metric.inner (window x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel window x V)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel window x W)
  window_closeness : metricDerivNormSupOn {x : standardCapWindow D | ‖x.1‖ < D}
    m windowMetric (DifferentialGeometry.Geometry.Neck.standardCapMetric.restrictOpen (standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.standardCapMetric.restrictOpen (standardCapWindow D)) < ε
  [modelCoreCharts : ChartedSpace (EuclideanHalfSpace 3) standardCapClosedCore]
  [modelCoreSmooth : IsManifold (𝓡∂ 3) ∞ standardCapClosedCore]
  modelCore_induced : IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
    (Subtype.val : standardCapClosedCore → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
  capChart : C(standardCapClosedCore, Output)
  capChart_smooth : IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ capChart
  capChart_range : Set.range capChart = Set.range cap
  capChart_boundary : ∀ y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, ∀ hx : DifferentialGeometry.Geometry.Neck.standardCapL • y.1 ∈ standardCapClosedCore,
    capChart ⟨DifferentialGeometry.Geometry.Neck.standardCapL • y.1, hx⟩ =
      retained ⟨(y, 0), le_rfl, inv_pos.mpr neck.delta_pos⟩
  capChart_tip : ∀ hx : (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ standardCapClosedCore, capChart ⟨0, hx⟩ = tip
  window_deep : ∀ x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, ‖x‖ ≤ fixed.deepRadius →
    ∀ hx : x ∈ standardCapWindow D, ∀ hc : x ∈ standardCapClosedCore,
      window ⟨x, hx⟩ = capChart ⟨x, hc⟩
  tipCoordinate : ℝ
  tipCoordinate_lower : -δ⁻¹ < tipCoordinate
  tipCoordinate_upper : tipCoordinate < -2 * fixed.collarLength - DifferentialGeometry.Geometry.Neck.standardCapL
  radial : ℝ → ℝ
  radial_continuous : ContinuousOn radial (Icc tipCoordinate 0)
  radial_monotone : MonotoneOn radial (Icc tipCoordinate 0)
  radial_range : MapsTo radial (Icc tipCoordinate 0) (Icc 0 DifferentialGeometry.Geometry.Neck.standardCapL)
  radial_smooth : ContDiffOn ℝ ∞ radial (Ioc tipCoordinate 0)
  radial_tip : radial tipCoordinate = 0
  radial_boundary : radial 0 = DifferentialGeometry.Geometry.Neck.standardCapL
  radial_derivative : ∀ z ∈ Ioc tipCoordinate 0,
    0 ≤ derivWithin radial (Icc tipCoordinate 0) z ∧
      derivWithin radial (Icc tipCoordinate 0) z ≤ 1
  radial_tip_germ : ∃ e : ℝ, 0 < e ∧ ∀ z ∈ Icc tipCoordinate (min 0 (tipCoordinate + e)),
    radial z = z - tipCoordinate
  radial_collar : ∀ z ∈ Icc (-2 * fixed.collarLength) 0,
    radial z = DifferentialGeometry.Geometry.Neck.standardCapRadiusOfZ z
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

end DifferentialGeometry.Geometry.Neck.StaticCap

namespace DifferentialGeometry.Geometry.Neck.StaticCap

namespace StaticCapScaffold

@[expose] def ofCollarLength (A : ℝ) (hA : 0 < A) : StaticCapScaffold := by
  have hL : 0 < DifferentialGeometry.Geometry.Neck.standardCapL := by
    rw [DifferentialGeometry.Geometry.Neck.standardCapL_eq_transitionEnd]
    exact DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  let r := min (min (DifferentialGeometry.Geometry.Neck.standardCapL / 2) (DifferentialGeometry.Geometry.Neck.standardCapRadiusOfZ (-2 * A) / 2)) (1 / 2)
  have hr : 0 < r :=
    lt_min (lt_min (half_pos hL)
      (half_pos (Function.invFun DifferentialGeometry.Geometry.Neck.standardCapConformalCoordinate (-2 * A)).2)) (by norm_num)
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
      (half_lt_self (Function.invFun DifferentialGeometry.Geometry.Neck.standardCapConformalCoordinate (-2 * A)).2) }

end StaticCapScaffold
end DifferentialGeometry.Geometry.Neck.StaticCap
