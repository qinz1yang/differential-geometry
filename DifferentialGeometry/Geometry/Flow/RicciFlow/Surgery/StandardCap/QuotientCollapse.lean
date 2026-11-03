module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.NormalizedCollapse
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.NormalizedInsertion

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold TopologicalSpace Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.RicciFlow.StandardCap
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.Geometry.Neck.normalizedDatum

abbrev QuotientCollapse.E3 := EuclideanSpace ℝ (Fin 3)
abbrev QuotientCollapse.S2 := Metric.sphere (0 : QuotientCollapse.E3) 1
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
abbrev QuotientCollapse.Retained (δ : ℝ) := QuotientCollapse.S2 × Ico (0 : ℝ) δ⁻¹
private abbrev Cap := {x : QuotientCollapse.E3 // ‖x‖ ≤ transitionEnd}
private local instance : Fact (Module.finrank ℝ QuotientCollapse.E3 = 2 + 1) := ⟨by simp⟩
local instance QuotientCollapse.quotientChartedSpace {B : ℝ} {hB : 0 < B} :
    ChartedSpace QuotientCollapse.E3 (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
local instance QuotientCollapse.quotientIsManifold {B : ℝ} {hB : 0 < B} :
    IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB
local instance quotientT2Space {B : ℝ} {hB : 0 < B} :
    T2Space (InsertionQuotient hB) := radialCapAttachment_t2Space transitionEnd_pos hB
local instance quotientRegularSpace {B : ℝ} {hB : 0 < B} :
    RegularSpace (InsertionQuotient hB) :=
  (radialCapAttachmentHomeomorph transitionEnd_pos hB).isEmbedding.isInducing.regularSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

local instance QuotientCollapse.instRegularSpaceSubtypeMemOpensControlledImage (d : normalizedDatum g x₀ δ k) : RegularSpace d.controlledImage :=
  d.controlledChart.symm.toHomeomorph.isEmbedding.isInducing.regularSpace

theorem positiveSideInsertionMetric_eq_pullback_collapseMetric (d : normalizedDatum g x₀ δ k)
    {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    letI := radialCapAttachmentChartedSpace transitionEnd_pos (inv_pos.mpr d.precision_pos)
    d.positiveSideInsertionMetric hA hAB = Diffeomorph.pullbackMetricCross
      (d.positiveSideCollapseMetric hA hAB)
      (radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  erw [Diffeomorph.pullbackMetricCross_inner]
  simp only [positiveSideInsertionMetric, positiveSideCollapseMetric,
    scaleMetric_inner, insertedQuotientMetric_inner]
  rfl

theorem positiveSideInsertionMetric_edist (d : normalizedDatum g x₀ δ k)
    {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹)
    (p q : InsertionQuotient (inv_pos.mpr d.precision_pos)) :
    letI := radialCapAttachmentChartedSpace transitionEnd_pos (inv_pos.mpr d.precision_pos)
    riemannianEDistOf (d.positiveSideInsertionMetric hA hAB) p q =
      riemannianEDistOf (d.positiveSideCollapseMetric hA hAB)
        (radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos) p)
        (radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos) q) := by
  rw [positiveSideInsertionMetric_eq_pullback_collapseMetric]
  exact edistOf_pullbackMetricCross _ _ p q

def positiveSideQuotientCollapseMap (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    d.controlledImage → InsertionQuotient (inv_pos.mpr d.precision_pos) :=
  (radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos)).symm ∘
    d.positiveSideCollapseMap hA hAB

theorem positiveSideQuotientCollapseMap_realization (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (p : d.controlledImage) :
    radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos)
      (d.positiveSideQuotientCollapseMap hA hAB p) = d.positiveSideCollapseMap hA hAB p :=
  (radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos)).apply_symm_apply _

theorem positiveSideQuotientCollapseMap_controlledMap (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (q : openCylinder δ⁻¹) :
    d.positiveSideQuotientCollapseMap hA hAB
      ⟨d.controlledMap q, d.controlledMap_mem_controlledImage q⟩ =
        (radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos)).symm
          (collapseMap hA hAB q) := by
  exact congrArg
    (fun x : insertionBall δ⁻¹ =>
      (radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos)).symm x)
    (d.positiveSideCollapseMap_controlledMap hA hAB q)

theorem positiveRetainedMap_mem_controlledImage (d : normalizedDatum g x₀ δ k)
    (q : QuotientCollapse.Retained δ) : d.positiveRetainedMap q ∈ d.controlledImage :=
  d.controlledMap_mem_controlledImage
    ⟨(q.1, q.2.val), ⟨by linarith [inv_pos.mpr d.precision_pos, q.2.property.1], q.2.property.2⟩⟩

theorem positiveSideQuotientCollapseMap_retained (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (q : QuotientCollapse.Retained δ) :
    d.positiveSideQuotientCollapseMap hA hAB
      ⟨d.positiveRetainedMap q, d.positiveRetainedMap_mem_controlledImage q⟩ =
        adjunctionLower (i := radialCapBoundary transitionEnd_pos)
          (retainedBoundary (inv_pos.mpr d.precision_pos)) q := by
  apply (radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos)).injective
  erw [positiveSideQuotientCollapseMap_realization]
  apply Subtype.ext
  exact d.positiveSideCollapseMap_retained hA hAB
    ⟨(q.1, q.2.val), ⟨by linarith [inv_pos.mpr d.precision_pos, q.2.property.1], q.2.property.2⟩⟩
    q.2.property.1

theorem positiveSideQuotientCollapseMap_collapsed (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (q : openCylinder δ⁻¹)
    (hq : q.val.2 ≤ collapseTip A) :
    d.positiveSideQuotientCollapseMap hA hAB
      ⟨d.controlledMap q, d.controlledMap_mem_controlledImage q⟩ =
        adjunctionCell (radialCapBoundary transitionEnd_pos)
          (retainedBoundary (inv_pos.mpr d.precision_pos))
          ⟨0, by simpa using transitionEnd_pos.le⟩ := by
  apply (radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos)).injective
  erw [positiveSideQuotientCollapseMap_realization]
  apply Subtype.ext
  exact d.positiveSideCollapseMap_collapsed hA hAB q hq

theorem collapseRadialPoint_mem_cap {A : ℝ} (hA : 0 < A)
    (y : QuotientCollapse.S2) (z : ℝ) (hz : z ∈ Icc (collapseTip A) 0) :
    ‖collapseRadius A z • (y : QuotientCollapse.E3)‖ ≤ transitionEnd := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (collapseRadius_mapsTo hA hz).1,
    mem_sphere_zero_iff_norm.mp y.property, mul_one]
  exact (collapseRadius_mapsTo hA hz).2

theorem positiveSideQuotientCollapseMap_radial (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (q : openCylinder δ⁻¹)
    (hq : q.val.2 ∈ Icc (collapseTip A) 0) :
    d.positiveSideQuotientCollapseMap hA hAB
      ⟨d.controlledMap q, d.controlledMap_mem_controlledImage q⟩ =
        adjunctionCell (radialCapBoundary transitionEnd_pos)
          (retainedBoundary (inv_pos.mpr d.precision_pos))
          ⟨collapseRadius A q.val.2 • (q.val.1 : QuotientCollapse.E3), collapseRadialPoint_mem_cap hA _ _ hq⟩ := by
  apply (radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos)).injective
  erw [positiveSideQuotientCollapseMap_realization]
  apply Subtype.ext
  exact d.positiveSideCollapseMap_radial hA hAB q hq.1

theorem continuous_positiveSideQuotientCollapseMap (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    Continuous (d.positiveSideQuotientCollapseMap hA hAB) :=
  (radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos)).symm.contMDiff.continuous.comp
    (d.continuous_positiveSideCollapseMap hA hAB)

theorem positiveSideQuotientCollapseMap_edist (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (p q : d.controlledImage) :
    letI := radialCapAttachmentChartedSpace transitionEnd_pos (inv_pos.mpr d.precision_pos)
    riemannianEDistOf (d.positiveSideInsertionMetric hA hAB)
      (d.positiveSideQuotientCollapseMap hA hAB p) (d.positiveSideQuotientCollapseMap hA hAB q) =
      riemannianEDistOf (d.positiveSideCollapseMetric hA hAB)
        (d.positiveSideCollapseMap hA hAB p) (d.positiveSideCollapseMap hA hAB q) := by
  rw [positiveSideInsertionMetric_edist, positiveSideQuotientCollapseMap_realization,
    positiveSideQuotientCollapseMap_realization]

theorem positiveSideQuotientCollapseMap_local_intrinsic_bound (d : normalizedDatum g x₀ δ k)
    {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (p : d.controlledImage) :
    letI := radialCapAttachmentChartedSpace transitionEnd_pos (inv_pos.mpr d.precision_pos)
    ∃ L : ℝ≥0, ∃ t ∈ 𝓝 p, ∀ x ∈ t, ∀ y ∈ t,
      riemannianEDistOf (d.positiveSideInsertionMetric hA hAB)
        (d.positiveSideQuotientCollapseMap hA hAB x) (d.positiveSideQuotientCollapseMap hA hAB y) ≤
          L * riemannianEDistOf (g.restrictOpen d.controlledImage) x y := by
  obtain ⟨L, t, ht, hL⟩ := d.positiveSideCollapseMap_local_intrinsic_bound hA hAB p
  refine ⟨L, t, ht, ?_⟩
  intro x hx y hy
  rw [positiveSideQuotientCollapseMap_edist]
  exact hL x hx y hy

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem isometry_positiveSideInsertion_realization (d : normalizedDatum g x₀ δ k)
    {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    (let hB := inv_pos.mpr d.precision_pos
     letI := radialCapAttachmentChartedSpace transitionEnd_pos hB
     let s := d.positiveSideInsertionMetric hA hAB
     letI : RiemannianBundle (TangentSpace (𝓡 3) : InsertionQuotient hB → Type _) := ⟨s.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle QuotientCollapse.E3 (TangentSpace (𝓡 3) : InsertionQuotient hB → Type _) :=
       ⟨s.inner, s.contMDiff.continuous, fun _ _ _ => rfl⟩
     letI : PseudoEMetricSpace (InsertionQuotient hB) := .ofRiemannianMetric (𝓡 3) (InsertionQuotient hB)
     let h := d.positiveSideCollapseMetric hA hAB
     letI : RiemannianBundle (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) := ⟨h.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle QuotientCollapse.E3 (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
       ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
     letI : PseudoEMetricSpace (insertionBall δ⁻¹) := .ofRiemannianMetric (𝓡 3) (insertionBall δ⁻¹)
     @Isometry (InsertionQuotient hB) (insertionBall δ⁻¹) inferInstance inferInstance
       (radialCapAttachmentDiffeomorph transitionEnd_pos hB)) := by
  dsimp only
  intro p q
  exact (d.positiveSideInsertionMetric_edist hA hAB p q).symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem locallyLipschitz_positiveSideQuotientCollapseMap (d : normalizedDatum g x₀ δ k)
    {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    (let hB := inv_pos.mpr d.precision_pos
     letI := radialCapAttachmentChartedSpace transitionEnd_pos hB
     let s := g.restrictOpen d.controlledImage
     letI : RiemannianBundle (TangentSpace I : d.controlledImage → Type _) := ⟨s.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle E (TangentSpace I : d.controlledImage → Type _) :=
       ⟨s.inner, s.contMDiff.continuous, fun _ _ _ => rfl⟩
     letI : PseudoEMetricSpace d.controlledImage := .ofRiemannianMetric I d.controlledImage
     let h := d.positiveSideInsertionMetric hA hAB
     letI : RiemannianBundle (TangentSpace (𝓡 3) : InsertionQuotient hB → Type _) := ⟨h.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle QuotientCollapse.E3 (TangentSpace (𝓡 3) : InsertionQuotient hB → Type _) :=
       ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
     letI : PseudoEMetricSpace (InsertionQuotient hB) := .ofRiemannianMetric (𝓡 3) (InsertionQuotient hB)
     LocallyLipschitz (d.positiveSideQuotientCollapseMap hA hAB)) :=
  (locallyLipschitz_iff_local_riemannianEDistOf_le (g.restrictOpen d.controlledImage)
    (d.positiveSideInsertionMetric hA hAB) (d.positiveSideQuotientCollapseMap hA hAB)).mpr
      (d.positiveSideQuotientCollapseMap_local_intrinsic_bound hA hAB)

private theorem eVariationOn_eq_of_pairwise_edist_eq {X Y : Type*}
    [TopologicalSpace X] [WeakPseudoEMetricSpace X]
    [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
    (f : ℝ → X) (g : ℝ → Y) (s : Set ℝ)
    (h : ∀ x y, edist (f x) (f y) = edist (g x) (g y)) :
    eVariationOn f s = eVariationOn g s := by
  simpa using (DifferentialGeometry.Topology.eVariationOn_eq_mul_of_edist
    (f := f) (g := g) (s := s) (c := 1) (fun x y => by simpa using h x y))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem positiveSideQuotientCollapseMap_eVariationOn_le (d : normalizedDatum g x₀ δ k)
    {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (γ : ℝ → d.controlledImage)
    (a b : ℝ) (hγ : ContinuousOn γ (Icc a b)) :
    (let hB := inv_pos.mpr d.precision_pos
     letI := radialCapAttachmentChartedSpace transitionEnd_pos hB
     let s := g.restrictOpen d.controlledImage
     letI : RiemannianBundle (TangentSpace I : d.controlledImage → Type _) := ⟨s.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle E (TangentSpace I : d.controlledImage → Type _) :=
       ⟨s.inner, s.contMDiff.continuous, fun _ _ _ => rfl⟩
     letI sourceMetric : PseudoEMetricSpace d.controlledImage :=
       .ofRiemannianMetric I d.controlledImage
     letI : WeakPseudoEMetricSpace d.controlledImage :=
       @PseudoEMetricSpace.toWeakPseudoEMetricSpace d.controlledImage sourceMetric
     let h := d.positiveSideInsertionMetric hA hAB
     letI : RiemannianBundle (TangentSpace (𝓡 3) : InsertionQuotient hB → Type _) := ⟨h.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle QuotientCollapse.E3 (TangentSpace (𝓡 3) : InsertionQuotient hB → Type _) :=
       ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
     letI targetMetric : PseudoEMetricSpace (InsertionQuotient hB) :=
       .ofRiemannianMetric (𝓡 3) (InsertionQuotient hB)
     letI : WeakPseudoEMetricSpace (InsertionQuotient hB) :=
       @PseudoEMetricSpace.toWeakPseudoEMetricSpace (InsertionQuotient hB) targetMetric
     eVariationOn (d.positiveSideQuotientCollapseMap hA hAB ∘ γ) (Icc a b) ≤ eVariationOn γ (Icc a b)) := by
  let hB := inv_pos.mpr d.precision_pos
  let h := d.positiveSideInsertionMetric hA hAB
  let v := d.positiveSideCollapseMetric hA hAB
  let mq : PseudoEMetricSpace (InsertionQuotient hB) := by
    letI : RiemannianBundle (TangentSpace (𝓡 3) : InsertionQuotient hB → Type _) := ⟨h.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle QuotientCollapse.E3 (TangentSpace (𝓡 3) : InsertionQuotient hB → Type _) :=
      ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
    exact .ofRiemannianMetric (𝓡 3) (InsertionQuotient hB)
  let mb : PseudoEMetricSpace (insertionBall δ⁻¹) := by
    letI : RiemannianBundle (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) := ⟨v.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle QuotientCollapse.E3 (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
      ⟨v.inner, v.contMDiff.continuous, fun _ _ _ => rfl⟩
    exact .ofRiemannianMetric (𝓡 3) (insertionBall δ⁻¹)
  have he := @eVariationOn_eq_of_pairwise_edist_eq
    (InsertionQuotient hB) (insertionBall δ⁻¹)
    mq.toUniformSpace.toTopologicalSpace
    (@PseudoEMetricSpace.toWeakPseudoEMetricSpace (InsertionQuotient hB) mq)
    mb.toUniformSpace.toTopologicalSpace
    (@PseudoEMetricSpace.toWeakPseudoEMetricSpace (insertionBall δ⁻¹) mb)
    (d.positiveSideQuotientCollapseMap hA hAB ∘ γ)
    (d.positiveSideCollapseMap hA hAB ∘ γ) (Icc a b)
    (fun x y => d.positiveSideQuotientCollapseMap_edist hA hAB (γ x) (γ y))
  exact he.trans_le (d.positiveSideCollapseMap_eVariationOn_le hA hAB γ a b hγ)

end DifferentialGeometry.Geometry.Neck.normalizedDatum
