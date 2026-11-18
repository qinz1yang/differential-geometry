module

public import DifferentialGeometry.Geometry.Boundary.Model.NonemptyBoundaryH
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticThresholds
public import DifferentialGeometry.Geometry.Metric.CurveVariation.Basic
public import DifferentialGeometry.Geometry.Neck.InsertionOrientation
public import DifferentialGeometry.Topology.Manifold.Attachment.RadialWitness
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts
public import DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary

@[expose] public section

open DifferentialGeometry.Geometry.Coordinates DifferentialGeometry.Geometry.Neck.StandardCap

set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold IsManifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.RicciFlow.StandardCap
abbrev StaticWitness.E3 := EuclideanSpace ℝ (Fin 3)
abbrev StaticWitness.E2 := EuclideanSpace ℝ (Fin 2)
abbrev StaticWitness.S2 := Metric.sphere (0 : StaticWitness.E3) 1
abbrev StaticWitness.Cap := {x : StaticWitness.E3 // ‖x‖ ≤ transitionEnd}
abbrev StaticWitness.Retained (δ : ℝ) := StaticWitness.S2 × Ico (0 : ℝ) δ⁻¹
local instance StaticWitness.instChartedSpaceEuclideanHalfSpaceOfNatNatCap : ChartedSpace (EuclideanHalfSpace 3) StaticWitness.Cap := closedBallChartedSpace transitionEnd_pos
local instance instIsManifoldStaticWitness : IsManifold (𝓡∂ 3) ∞ StaticWitness.Cap := closedBall_isManifold transitionEnd_pos
local instance instChartedSpaceStaticWitness : ChartedSpace StaticWitness.E2 (BoundaryManifold (𝓡∂ 3) StaticWitness.Cap) :=
  BoundaryManifold.chartedSpace (I := 𝓡∂ 3)
private local instance : IsManifold (𝓡 2) ∞ (BoundaryManifold (𝓡∂ 3) StaticWitness.Cap) :=
  BoundaryManifold.isManifold (I := 𝓡∂ 3)
local instance StaticWitness.quotientChartedSpace {B : ℝ} {hB : 0 < B} :
    ChartedSpace StaticWitness.E3 (InsertionQuotient hB) := radialCapAttachmentChartedSpace transitionEnd_pos hB
local instance StaticWitness.quotientIsManifold {B : ℝ} {hB : 0 < B} :
    IsManifold (𝓡 3) ∞ (InsertionQuotient hB) := radialCapAttachment_isManifold transitionEnd_pos hB

def StaticWitness.capTip : StaticWitness.Cap := ⟨0, by simpa using transitionEnd_pos.le⟩
def radialCapPoint (r : ℝ) (hr : r ∈ Icc (0 : ℝ) transitionEnd) (y : StaticWitness.S2) : StaticWitness.Cap :=
  ⟨r • y.val, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1,
      mem_sphere_zero_iff_norm.mp y.property, mul_one]
    exact hr.2⟩
def deepCapPoint (A : ℝ) (x : deepRegion A) : StaticWitness.Cap :=
  ⟨x.val, x.property.trans ((fixed_radii_bounds A).2.2.1.le.trans (min_le_right _ _))⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
abbrev Plus (d : normalizedDatum g x₀ δ k) := InsertionQuotient (inv_pos.mpr d.precision_pos)
private local instance imageRegularSpace (d : normalizedDatum g x₀ δ k) : RegularSpace d.controlledImage :=
  d.controlledChart.symm.toHomeomorph.isEmbedding.isInducing.regularSpace

structure StaticInsertionData (d : normalizedDatum g x₀ δ k) (A D : ℝ) where
  quotientDiffeomorph : Plus d ≃ₘ⟮𝓡 3, 𝓡 3⟯ Plus d
  gluingDiffeomorph :
    letI := retainedFaceChartedSpace (inv_pos.mpr d.precision_pos)
    BoundaryManifold (𝓡∂ 3) StaticWitness.Cap ≃ₘ⟮𝓡 2, 𝓡 2⟯ retainedFace δ⁻¹
  capInclusion : StaticWitness.Cap → Plus d
  retainedInclusion : StaticWitness.Retained δ → Plus d
  tip : Plus d
  outMetric : SmoothRiemannianMetric (𝓡 3) (Plus d)
  windowMap : modelWindow (D + 1) → Plus d
  capMap : StaticWitness.Cap → Plus d
  deepMap : deepRegion A → Plus d
  profileTip : ℝ
  profile : ℝ → ℝ
  collapse : d.oriented.controlledImage → Plus d

structure StaticInsertionProperties (d : normalizedDatum g x₀ δ k)
    (A : ℝ) (hA : 0 < A) (D : ℝ) (m : ℕ) (ε : ℝ)
    (s : StaticInsertionData d A D) : Prop where
  secondCountable : SecondCountableTopology (Plus d)
  boundary_empty : (𝓡 3).boundary (Plus d) = ∅
  cut_fit : 2 * A < δ⁻¹
  window_fit : D + 1 ≤ transitionEnd + δ⁻¹
  quotientDiffeomorph_eq : s.quotientDiffeomorph = Diffeomorph.refl (𝓡 3) (Plus d) ∞
  gluingDiffeomorph_eq : s.gluingDiffeomorph =
    radialCapGluingDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos)
  capInclusion_eq : s.capInclusion =
    adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary (inv_pos.mpr d.precision_pos))
  retainedInclusion_eq : s.retainedInclusion =
    adjunctionLower (i := radialCapBoundary transitionEnd_pos) (retainedBoundary (inv_pos.mpr d.precision_pos))
  gluing_coherence : ∀ b : BoundaryManifold (𝓡∂ 3) StaticWitness.Cap,
    s.capInclusion b.val = s.retainedInclusion (s.gluingDiffeomorph b).val
  cap_embedding : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ s.capInclusion
  retained_embedding :
    letI := halfClosedIntervalChartedSpace (inv_pos.mpr d.precision_pos)
    IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) ∞ s.retainedInclusion
  inclusions_cover : range s.capInclusion ∪ range s.retainedInclusion = univ
  inclusions_inter : range s.capInclusion ∩ range s.retainedInclusion =
    range (s.capInclusion ∘ radialCapBoundary transitionEnd_pos)
  tip_eq : s.tip = s.capInclusion StaticWitness.capTip
  tip_interior : ∃ b : StaticWitness.Cap, b ∉ (𝓡∂ 3).boundary StaticWitness.Cap ∧ s.capInclusion b = s.tip
  outMetric_eq : s.outMetric = d.oriented.positiveSideInsertionMetric hA cut_fit
  retained_metric :
    letI := halfClosedIntervalChartedSpace (inv_pos.mpr d.precision_pos)
    ∀ (q : StaticWitness.Retained δ) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel q),
      s.outMetric.inner (s.retainedInclusion q)
        (mfderiv DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) s.retainedInclusion q v) (mfderiv DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel (𝓡 3) s.retainedInclusion q w) =
      g.inner (d.oriented.positiveRetainedMap q)
        (mfderiv DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel I d.oriented.positiveRetainedMap q v) (mfderiv DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary.SphereHalfSpaceModel I d.oriented.positiveRetainedMap q w)
  windowMap_eq : s.windowMap = modelWindowMap (inv_pos.mpr d.precision_pos) window_fit
  window_embedding : IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ s.windowMap
  window_local : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ s.windowMap
  window_tip_mem : (0 : StaticWitness.E3) ∈ modelWindow (D + 1)
  window_pointed : s.windowMap ⟨0, window_tip_mem⟩ = s.tip
  window_close : metricDerivENormSupOn
    {x : modelWindow (D + 1) | (riemannianEDistOf metric 0 x.val).toReal < D} m
    (pullbackMetricOfInjectiveLocalDiffeomorph (scaleMetric (metricScalarAt g x₀) d.scalar_pos s.outMetric)
      s.windowMap window_local window_embedding.isEmbedding.injective)
    (metric.restrictOpen (modelWindow (D + 1))) (metric.restrictOpen (modelWindow (D + 1))) <
      ENNReal.ofReal ε
  capMap_eq : s.capMap = s.capInclusion
  capMap_embedding : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ s.capMap
  capMap_image : range s.capMap = range s.capInclusion
  capMap_boundary : ∀ y : StaticWitness.S2, s.capMap (radialCapBoundary transitionEnd_pos y) =
    s.retainedInclusion (retainedBoundary (inv_pos.mpr d.precision_pos) y)
  capMap_tip : s.capMap StaticWitness.capTip = s.tip
  deepMap_eq : s.deepMap = s.capMap ∘ deepCapPoint A
  deep_in_window : ∀ x : deepRegion A, x.val ∈ modelWindow (D + 1)
  window_deep_agrees : ∀ x : deepRegion A, s.windowMap ⟨x.val, deep_in_window x⟩ = s.deepMap x
  profileTip_eq : s.profileTip = collapseTip A
  profileTip_location : s.profileTip ∈ Ioo (-δ⁻¹) (-2 * A - transitionEnd)
  profile_eq : s.profile = collapseRadius A
  profile_smooth : ContDiff ℝ ∞ s.profile
  profile_monotone : Monotone s.profile
  profile_mapsTo : MapsTo s.profile (Icc s.profileTip 0) (Icc 0 transitionEnd)
  profile_tip : s.profile s.profileTip = 0
  profile_zero : s.profile 0 = transitionEnd
  profile_speed : ∀ z : ℝ, deriv s.profile z ∈ Icc (0 : ℝ) 1
  profile_linear : ∃ σ : ℝ, 0 < σ ∧ ∀ z : ℝ, z ≤ s.profileTip + σ → s.profile z = z - s.profileTip
  profile_collar : ∀ z ∈ Icc (-2 * A) 0, s.profile z = conformalRadius z
  originalImage_eq : d.oriented.controlledImage = d.controlledImage
  collapse_eq : s.collapse = d.oriented.positiveSideQuotientCollapseMap hA cut_fit
  collapse_locallyLipschitz : ∀ p, ∃ L : ℝ≥0, ∃ t ∈ 𝓝 p, ∀ x ∈ t, ∀ y ∈ t,
    riemannianEDistOf s.outMetric (s.collapse x) (s.collapse y) ≤
      L * riemannianEDistOf (g.restrictOpen d.oriented.controlledImage) x y
  collapse_retained : ∀ q : StaticWitness.Retained δ,
    s.collapse ⟨d.oriented.positiveRetainedMap q, d.oriented.positiveRetainedMap_mem_controlledImage q⟩ =
      s.retainedInclusion q
  collapse_collapsed : ∀ (q : openCylinder δ⁻¹), q.val.2 ≤ s.profileTip →
    s.collapse ⟨d.oriented.controlledMap q, d.oriented.controlledMap_mem_controlledImage q⟩ = s.tip
  collapse_radial : ∀ (q : openCylinder δ⁻¹) (hq : q.val.2 ∈ Icc s.profileTip 0),
    s.collapse ⟨d.oriented.controlledMap q, d.oriented.controlledMap_mem_controlledImage q⟩ =
      s.capMap (radialCapPoint (s.profile q.val.2) (profile_mapsTo hq) q.val.1)
  collapse_length : ∀ (γ : ℝ → d.oriented.controlledImage) (a b : ℝ), ContinuousOn γ (Icc a b) →
    DifferentialGeometry.Geometry.riemannianCurveVariation s.outMetric (s.collapse ∘ γ) a b ≤
      DifferentialGeometry.Geometry.riemannianCurveVariation
        (g.restrictOpen d.oriented.controlledImage) γ a b

structure CanonicalStaticInsertionWitness (d : normalizedDatum g x₀ δ k)
    (A : ℝ) (hA : 0 < A) (D : ℝ) (m : ℕ) (ε : ℝ) where
  data : StaticInsertionData d A D
  properties : StaticInsertionProperties d A hA D m ε data

def canonicalStaticInsertionWitness (d : normalizedDatum g x₀ δ k)
    (A : ℝ) (hA : 0 < A) (D : ℝ) (hD : 0 < D) (m : ℕ) (ε : ℝ)
    (hAB : 2 * A < δ⁻¹) (hfit : D + 1 ≤ transitionEnd + δ⁻¹)
    (htipLocation : collapseTip A ∈ Ioo (-δ⁻¹) (-2 * A - transitionEnd))
    (hclose : metricDerivENormSupOn
      {x : modelWindow (D + 1) | (riemannianEDistOf metric 0 x.val).toReal < D} m
      (modelWindowPullback (inv_pos.mpr d.precision_pos) hfit
        (scaleMetric (metricScalarAt g x₀) d.scalar_pos (d.oriented.positiveSideInsertionMetric hA hAB)))
      (metric.restrictOpen (modelWindow (D + 1))) (metric.restrictOpen (modelWindow (D + 1))) <
        ENNReal.ofReal ε) : CanonicalStaticInsertionWitness d A hA D m ε := by
  let hB := inv_pos.mpr d.precision_pos
  let cap := adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB)
  let ret := adjunctionLower (i := radialCapBoundary transitionEnd_pos) (retainedBoundary hB)
  have hzero : ‖(0 : StaticWitness.E3)‖ < D + 1 := by simp only [norm_zero]; linarith
  let s : StaticInsertionData d A D :=
    { quotientDiffeomorph := Diffeomorph.refl (𝓡 3) (Plus d) ∞
      gluingDiffeomorph := radialCapGluingDiffeomorph transitionEnd_pos hB
      capInclusion := cap
      retainedInclusion := ret
      tip := cap StaticWitness.capTip
      outMetric := d.oriented.positiveSideInsertionMetric hA hAB
      windowMap := modelWindowMap hB hfit
      capMap := cap
      deepMap := cap ∘ deepCapPoint A
      profileTip := collapseTip A
      profile := collapseRadius A
      collapse := d.oriented.positiveSideQuotientCollapseMap hA hAB }
  refine ⟨s, ?_⟩
  refine
    { secondCountable := radialCapAttachment_secondCountableTopology transitionEnd_pos hB
      boundary_empty := radialCapAttachment_boundary_eq_empty transitionEnd_pos hB
      cut_fit := hAB
      window_fit := hfit
      quotientDiffeomorph_eq := rfl
      gluingDiffeomorph_eq := rfl
      capInclusion_eq := rfl
      retainedInclusion_eq := rfl
      gluing_coherence := radialCapGluingDiffeomorph_coherence transitionEnd_pos hB
      cap_embedding := isSmoothEmbedding_radialCapAttachment_cap transitionEnd_pos hB
      retained_embedding := isSmoothEmbedding_radialCapAttachment_retained transitionEnd_pos hB
      inclusions_cover := radialCapAttachment_inclusions_cover transitionEnd_pos hB
      inclusions_inter := radialCapAttachment_inclusions_inter transitionEnd_pos hB
      tip_eq := rfl
      tip_interior := ⟨StaticWitness.capTip, (radialCapAttachment_tip_interior transitionEnd_pos hB).1, rfl⟩
      outMetric_eq := rfl
      retained_metric := d.oriented.positiveSideInsertionMetric_retained hA hAB
      windowMap_eq := rfl
      window_embedding := isSmoothEmbedding_modelWindowMap hB hfit
      window_local := modelWindowMap_isLocalDiffeomorph hB hfit
      window_tip_mem := hzero
      window_pointed := modelWindowMap_agrees_cap hB hfit StaticWitness.capTip hzero
      window_close := hclose
      capMap_eq := rfl
      capMap_embedding := isSmoothEmbedding_radialCapAttachment_cap transitionEnd_pos hB
      capMap_image := rfl
      capMap_boundary := adjunction_coherence (radialCapBoundary transitionEnd_pos) (retainedBoundary hB)
      capMap_tip := rfl
      deepMap_eq := rfl
      deep_in_window := fun x => (fixed_deep_mem_modelWindow A D hD) x.property
      window_deep_agrees := fun x => modelWindowMap_agrees_cap hB hfit (deepCapPoint A x)
        ((fixed_deep_mem_modelWindow A D hD) x.property)
      profileTip_eq := rfl
      profileTip_location := htipLocation
      profile_eq := rfl
      profile_smooth := contDiff_collapseRadius A
      profile_monotone := monotone_collapseRadius A
      profile_mapsTo := collapseRadius_mapsTo hA
      profile_tip := collapseRadius_tip A
      profile_zero := collapseRadius_zero hA
      profile_speed := deriv_collapseRadius_mem_Icc A
      profile_linear := collapseRadius_linear_germ A
      profile_collar := fun _ hz => collapseRadius_eq_conformalRadius hz.1
      originalImage_eq := d.oriented_controlledImage
      collapse_eq := rfl
      collapse_locallyLipschitz := d.oriented.positiveSideQuotientCollapseMap_local_intrinsic_bound hA hAB
      collapse_retained := d.oriented.positiveSideQuotientCollapseMap_retained hA hAB
      collapse_collapsed := d.oriented.positiveSideQuotientCollapseMap_collapsed hA hAB
      collapse_radial := d.oriented.positiveSideQuotientCollapseMap_radial hA hAB
      collapse_length := ?_ }
  intro γ a b hγ
  exact d.oriented.positiveSideQuotientCollapseMap_eVariationOn_le hA hAB γ a b hγ

theorem exists_canonicalStaticInsertionWitness :
    ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ (m + 4)),
          Nonempty (CanonicalStaticInsertionWitness d A hA D m ε) := by
  obtain ⟨_, _, A, hA, hsmall, hmod⟩ := exists_uniform_positiveCoordinate_static_estimates
  refine ⟨A, hA, hsmall, ?_⟩
  intro D hD m ε hε
  obtain ⟨δ₀, hδ₀, hhalf, hb⟩ := hmod D hD m ε hε
  refine ⟨δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hle
  obtain ⟨hAB, hfit, htip, hbound⟩ := hb δ hδ hle
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  exact ⟨canonicalStaticInsertionWitness d A hA D hD m ε hAB hfit htip
    (hbound g x₀ d.oriented).1⟩
end DifferentialGeometry.RicciFlow.StandardCap
