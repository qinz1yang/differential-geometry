module

public import DifferentialGeometry.Geometry.Neck.StandardCap.CollapseDomination
public import DifferentialGeometry.Geometry.Metric.DistancePullback
public import DifferentialGeometry.Geometry.Neck.InsertionChart
public import DifferentialGeometry.Topology.MetricSpace.Variation
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.NormalizedInsertion
public import DifferentialGeometry.Geometry.Neck.StandardCap.InsertionVolume
public import DifferentialGeometry.Geometry.Measure.PullbackOpen
public import DifferentialGeometry.Geometry.Neck.StandardCap.NormalizedInsertionNorm
public import DifferentialGeometry.Geometry.Neck.Orientation
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

section
open DifferentialGeometry.Geometry.Neck.StandardCap
open Set Function Bundle Manifold TopologicalSpace Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.RicciFlow.Surgery.StandardCap
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.Geometry.Neck.normalizedDatum

private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private abbrev EC := EuclideanSpace ℝ (Fin 2) × ℝ

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

local instance instRegularSpaceSubtypeMemOpensControlledImage (d : normalizedDatum g x₀ δ k) : RegularSpace d.controlledImage :=
  d.controlledChart.symm.toHomeomorph.isEmbedding.isInducing.regularSpace

def positiveSideCollapseMetric (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    SmoothRiemannianMetric (𝓡 3) (insertionBall δ⁻¹) :=
  scaleMetric (metricScalarAt g x₀)⁻¹ (inv_pos.mpr d.scalar_pos)
    (insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric)

theorem positiveSideCollapseMetric_normalization (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    scaleMetric (metricScalarAt g x₀) d.scalar_pos (d.positiveSideCollapseMetric hA hAB) =
      insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  simp only [positiveSideCollapseMetric, scaleMetric_inner]
  rw [← mul_assoc, mul_inv_cancel₀ d.scalar_pos.ne', one_mul]

def positiveSideCollapseMap (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) : d.controlledImage → insertionBall δ⁻¹ :=
  collapseMap hA hAB ∘ d.controlledChart.symm

theorem positiveSideCollapseMap_controlledMap (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (q : openCylinder δ⁻¹) :
    d.positiveSideCollapseMap hA hAB
      ⟨d.controlledMap q, d.controlledMap_mem_controlledImage q⟩ = collapseMap hA hAB q := by
  simp only [positiveSideCollapseMap, Function.comp_apply, controlledChart_symm_controlledMap]

theorem positiveSideCollapseMap_retained (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (q : openCylinder δ⁻¹) (hq : 0 ≤ q.val.2) :
    (d.positiveSideCollapseMap hA hAB
      ⟨d.controlledMap q, d.controlledMap_mem_controlledImage q⟩ : InsertionQuotient.E3) =
        (transitionEnd + q.val.2) • (q.val.1 : InsertionQuotient.E3) := by
  rw [positiveSideCollapseMap_controlledMap]
  exact collapseMap_retained hA hAB q hq

theorem positiveSideCollapseMap_collapsed (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (q : openCylinder δ⁻¹)
    (hq : q.val.2 ≤ collapseTip A) :
    (d.positiveSideCollapseMap hA hAB
      ⟨d.controlledMap q, d.controlledMap_mem_controlledImage q⟩ : InsertionQuotient.E3) = 0 := by
  rw [positiveSideCollapseMap_controlledMap]
  exact collapseMap_collapsed hA hAB q hq

theorem positiveSideCollapseMap_radial (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (q : openCylinder δ⁻¹)
    (hq : collapseTip A ≤ q.val.2) :
    (d.positiveSideCollapseMap hA hAB
      ⟨d.controlledMap q, d.controlledMap_mem_controlledImage q⟩ : InsertionQuotient.E3) =
        collapseRadius A q.val.2 • (q.val.1 : InsertionQuotient.E3) := by
  rw [positiveSideCollapseMap_controlledMap]
  exact collapseMap_radial hA hAB q hq

theorem continuous_positiveSideCollapseMap (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) : Continuous (d.positiveSideCollapseMap hA hAB) :=
  (continuous_collapseMap hA hAB).comp d.controlledChart.symm.contMDiff.continuous

theorem positiveSideCollapseMap_local_intrinsic_bound (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (p : d.controlledImage) :
    ∃ L : ℝ≥0, ∃ t ∈ 𝓝 p, ∀ x ∈ t, ∀ y ∈ t,
      riemannianEDistOf (d.positiveSideCollapseMetric hA hAB)
        (d.positiveSideCollapseMap hA hAB x) (d.positiveSideCollapseMap hA hAB y) ≤
          L * riemannianEDistOf (g.restrictOpen d.controlledImage) x y := by
  obtain ⟨L, t, ht, hL⟩ := collapseMap_local_intrinsic_bound hA hAB d.controlledMetric
    (d.positiveSideCollapseMetric hA hAB) (d.controlledChart.symm p)
  refine ⟨L * Real.toNNReal (Real.sqrt (metricScalarAt g x₀)), d.controlledChart.symm ⁻¹' t,
    d.controlledChart.symm.contMDiff.continuous.continuousAt.preimage_mem_nhds ht, ?_⟩
  intro x hx y hy
  have hb := hL (d.controlledChart.symm x) hx (d.controlledChart.symm y) hy
  rw [controlledChart_symm_edist] at hb
  simpa only [positiveSideCollapseMap, Function.comp_apply, ENNReal.coe_mul,
    ENNReal.ofReal, mul_assoc] using hb

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem locallyLipschitz_positiveSideCollapseMap (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    (let s := g.restrictOpen d.controlledImage
     let cs := s.toContinuousRiemannianMetric
     letI : RiemannianBundle (TangentSpace I : d.controlledImage → Type _) :=
       ⟨cs.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle E (TangentSpace I : d.controlledImage → Type _) :=
       inferInstance
     letI : PseudoEMetricSpace d.controlledImage := .ofRiemannianMetric I d.controlledImage
     let h := d.positiveSideCollapseMetric hA hAB
     let ch := h.toContinuousRiemannianMetric
     letI : RiemannianBundle (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
       ⟨ch.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle InsertionQuotient.E3 (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
       inferInstance
     letI : PseudoEMetricSpace (insertionBall δ⁻¹) := .ofRiemannianMetric (𝓡 3) (insertionBall δ⁻¹)
     LocallyLipschitz (d.positiveSideCollapseMap hA hAB)) :=
  (locallyLipschitz_iff_local_riemannianEDistOf_le (g.restrictOpen d.controlledImage)
    (d.positiveSideCollapseMetric hA hAB) (d.positiveSideCollapseMap hA hAB)).mpr
      (d.positiveSideCollapseMap_local_intrinsic_bound hA hAB)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem positiveSideCollapseMap_eVariationOn_le (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (γ : ℝ → d.controlledImage)
    (a b : ℝ) (hγ : ContinuousOn γ (Icc a b)) :
    (let s := g.restrictOpen d.controlledImage
     let cs := s.toContinuousRiemannianMetric
     letI : RiemannianBundle (TangentSpace I : d.controlledImage → Type _) :=
       ⟨cs.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle E (TangentSpace I : d.controlledImage → Type _) :=
       inferInstance
     letI sourceMetric : PseudoEMetricSpace d.controlledImage :=
       .ofRiemannianMetric I d.controlledImage
     letI : WeakPseudoEMetricSpace d.controlledImage :=
       @PseudoEMetricSpace.toWeakPseudoEMetricSpace d.controlledImage sourceMetric
     let h := d.positiveSideCollapseMetric hA hAB
     let ch := h.toContinuousRiemannianMetric
     letI : RiemannianBundle (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
       ⟨ch.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle InsertionQuotient.E3 (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
       inferInstance
     letI targetMetric : PseudoEMetricSpace (insertionBall δ⁻¹) :=
       .ofRiemannianMetric (𝓡 3) (insertionBall δ⁻¹)
     letI : WeakPseudoEMetricSpace (insertionBall δ⁻¹) :=
       @PseudoEMetricSpace.toWeakPseudoEMetricSpace (insertionBall δ⁻¹) targetMetric
     eVariationOn (d.positiveSideCollapseMap hA hAB ∘ γ) (Icc a b) ≤ eVariationOn γ (Icc a b)) := by
  intro s cs h ch
  let n := insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric
  let mi : PseudoEMetricSpace d.controlledImage := by
    letI : RiemannianBundle (TangentSpace I : d.controlledImage → Type _) :=
      ⟨cs.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (TangentSpace I : d.controlledImage → Type _) :=
      inferInstance
    exact .ofRiemannianMetric I d.controlledImage
  let mc : PseudoEMetricSpace (openCylinder δ⁻¹) := by
    let cc := d.controlledMetric.toContinuousRiemannianMetric
    letI : RiemannianBundle (TangentSpace IC : openCylinder δ⁻¹ → Type _) :=
      ⟨cc.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle EC (TangentSpace IC : openCylinder δ⁻¹ → Type _) :=
      inferInstance
    exact .ofRiemannianMetric IC (openCylinder δ⁻¹)
  let mn : PseudoEMetricSpace (insertionBall δ⁻¹) := by
    let cn := n.toContinuousRiemannianMetric
    letI : RiemannianBundle (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
      ⟨cn.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle InsertionQuotient.E3 (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
      inferInstance
    exact .ofRiemannianMetric (𝓡 3) (insertionBall δ⁻¹)
  let mh : PseudoEMetricSpace (insertionBall δ⁻¹) := by
    letI : RiemannianBundle (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
      ⟨ch.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle InsertionQuotient.E3 (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
      inferInstance
    exact .ofRiemannianMetric (𝓡 3) (insertionBall δ⁻¹)
  let α := ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀))
  let β := ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀)⁻¹)
  let ζ := d.controlledChart.symm ∘ γ
  have hζ : ContinuousOn ζ (Icc a b) :=
    d.controlledChart.symm.contMDiff.continuous.comp_continuousOn hγ
  have hc := collapseMap_eVariationOn_le_of_cylinder_lower hA hAB
    d.controlledMetric_cylinder_lower.1 d.controlledMetric
    d.controlledMetric_cylinder_lower.2 ζ a b hζ
  have hs := @DifferentialGeometry.Topology.eVariationOn_eq_mul_of_edist _ _
    mc.toUniformSpace.toTopologicalSpace
    (@PseudoEMetricSpace.toWeakPseudoEMetricSpace _ mc)
    mi.toUniformSpace.toTopologicalSpace
    (@PseudoEMetricSpace.toWeakPseudoEMetricSpace _ mi)
    ζ γ (Icc a b) α
    (fun t u => controlledChart_symm_edist d (γ t) (γ u))
  have ht := @DifferentialGeometry.Topology.eVariationOn_eq_mul_of_edist _ _
    mh.toUniformSpace.toTopologicalSpace
    (@PseudoEMetricSpace.toWeakPseudoEMetricSpace _ mh)
    mn.toUniformSpace.toTopologicalSpace
    (@PseudoEMetricSpace.toWeakPseudoEMetricSpace _ mn)
    (d.positiveSideCollapseMap hA hAB ∘ γ) (collapseMap hA hAB ∘ ζ) (Icc a b) β
    (fun t u => edistOf_scale (metricScalarAt g x₀)⁻¹ (inv_pos.mpr d.scalar_pos) n
      (collapseMap hA hAB (ζ t)) (collapseMap hA hAB (ζ u)))
  have hscale : β * α = 1 := by
    dsimp only [α, β]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← Real.sqrt_mul (inv_pos.mpr d.scalar_pos).le,
      inv_mul_cancel₀ d.scalar_pos.ne', Real.sqrt_one, _root_.ENNReal.ofReal_one]
  exact ht.le.trans ((mul_right_mono hc).trans_eq
    ((congrArg (β * ·) hs).trans (by rw [← mul_assoc, hscale, one_mul])))

attribute [local instance] InsertionQuotient.quotientChartedSpace InsertionQuotient.quotientIsManifold

theorem positiveSideInsertionMetric_eq_pullback_collapseMetric (d : normalizedDatum g x₀ δ k)
    {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    letI := radialCapAttachmentChartedSpace transitionEnd_pos (inv_pos.mpr d.precision_pos)
    d.positiveSideInsertionMetric hA hAB = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (d.positiveSideCollapseMetric hA hAB)
      (radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  erw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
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
    (q : NormalizedInsertion.Retained δ) : d.positiveRetainedMap q ∈ d.controlledImage :=
  d.controlledMap_mem_controlledImage
    ⟨(q.1, q.2.val), ⟨by linarith [inv_pos.mpr d.precision_pos, q.2.property.1], q.2.property.2⟩⟩

theorem positiveSideQuotientCollapseMap_retained (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (q : NormalizedInsertion.Retained δ) :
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
    (y : InsertionQuotient.S2) (z : ℝ) (hz : z ∈ Icc (collapseTip A) 0) :
    ‖collapseRadius A z • (y : InsertionQuotient.E3)‖ ≤ transitionEnd := by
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
          ⟨collapseRadius A q.val.2 • (q.val.1 : InsertionQuotient.E3), collapseRadialPoint_mem_cap hA _ _ hq⟩ := by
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

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem isometry_positiveSideInsertion_realization (d : normalizedDatum g x₀ δ k)
    {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    (let hB := inv_pos.mpr d.precision_pos
     letI := radialCapAttachmentChartedSpace transitionEnd_pos hB
     let s := d.positiveSideInsertionMetric hA hAB
     letI : RiemannianBundle (TangentSpace (𝓡 3) : InsertionQuotient hB → Type _) := ⟨s.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle InsertionQuotient.E3 (TangentSpace (𝓡 3) : InsertionQuotient hB → Type _) :=
       ⟨s.inner, s.contMDiff.continuous, fun _ _ _ => rfl⟩
     letI : PseudoEMetricSpace (InsertionQuotient hB) := .ofRiemannianMetric (𝓡 3) (InsertionQuotient hB)
     let h := d.positiveSideCollapseMetric hA hAB
     letI : RiemannianBundle (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) := ⟨h.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle InsertionQuotient.E3 (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
       ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
     letI : PseudoEMetricSpace (insertionBall δ⁻¹) := .ofRiemannianMetric (𝓡 3) (insertionBall δ⁻¹)
     @Isometry (InsertionQuotient hB) (insertionBall δ⁻¹) inferInstance inferInstance
       (radialCapAttachmentDiffeomorph transitionEnd_pos hB)) := by
  dsimp only
  intro p q
  exact (d.positiveSideInsertionMetric_edist hA hAB p q).symm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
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
     letI : IsContinuousRiemannianBundle InsertionQuotient.E3 (TangentSpace (𝓡 3) : InsertionQuotient hB → Type _) :=
       ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
     letI : PseudoEMetricSpace (InsertionQuotient hB) := .ofRiemannianMetric (𝓡 3) (InsertionQuotient hB)
     LocallyLipschitz (d.positiveSideQuotientCollapseMap hA hAB)) :=
  (locallyLipschitz_iff_local_riemannianEDistOf_le (g.restrictOpen d.controlledImage)
    (d.positiveSideInsertionMetric hA hAB) (d.positiveSideQuotientCollapseMap hA hAB)).mpr
      (d.positiveSideQuotientCollapseMap_local_intrinsic_bound hA hAB)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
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
     letI : IsContinuousRiemannianBundle InsertionQuotient.E3 (TangentSpace (𝓡 3) : InsertionQuotient hB → Type _) :=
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
    letI : IsContinuousRiemannianBundle InsertionQuotient.E3 (TangentSpace (𝓡 3) : InsertionQuotient hB → Type _) :=
      ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
    exact .ofRiemannianMetric (𝓡 3) (InsertionQuotient hB)
  let mb : PseudoEMetricSpace (insertionBall δ⁻¹) := by
    letI : RiemannianBundle (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) := ⟨v.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle InsertionQuotient.E3 (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
      ⟨v.inner, v.contMDiff.continuous, fun _ _ _ => rfl⟩
    exact .ofRiemannianMetric (𝓡 3) (insertionBall δ⁻¹)
  have he := @DifferentialGeometry.Topology.eVariationOn_eq_mul_of_edist
    (InsertionQuotient hB) (insertionBall δ⁻¹)
    mq.toUniformSpace.toTopologicalSpace
    (@PseudoEMetricSpace.toWeakPseudoEMetricSpace (InsertionQuotient hB) mq)
    mb.toUniformSpace.toTopologicalSpace
    (@PseudoEMetricSpace.toWeakPseudoEMetricSpace (insertionBall δ⁻¹) mb)
    (d.positiveSideQuotientCollapseMap hA hAB ∘ γ)
    (d.positiveSideCollapseMap hA hAB ∘ γ) (Icc a b) 1
    (fun x y => by
      rw [one_mul]
      exact d.positiveSideQuotientCollapseMap_edist hA hAB (γ x) (γ y))
  rw [one_mul] at he
  exact he.trans_le (d.positiveSideCollapseMap_eVariationOn_le hA hAB γ a b hγ)

end DifferentialGeometry.Geometry.Neck.normalizedDatum
end

section
open Set Function Bundle Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Measure DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Neck.StandardCap
open DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap

private local instance : MeasurableSpace InsertionQuotient.E3 := borel InsertionQuotient.E3
private local instance : BorelSpace InsertionQuotient.E3 := ⟨rfl⟩
private local instance (U : Opens InsertionQuotient.E3) : MeasurableSpace U := borel U
private local instance (U : Opens InsertionQuotient.E3) : BorelSpace U := ⟨rfl⟩
attribute [local instance] InsertionQuotient.quotientChartedSpace InsertionQuotient.quotientIsManifold

private local instance quotientMeasurable {B : ℝ} {hB : 0 < B} :
    MeasurableSpace (InsertionQuotient hB) := borel (InsertionQuotient hB)
private local instance quotientBorel {B : ℝ} {hB : 0 < B} :
    BorelSpace (InsertionQuotient hB) := ⟨rfl⟩

private theorem original_cap_range {B : ℝ} (hB : 0 < B) :
    range (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB)) =
      (radialCapAttachmentDiffeomorph transitionEnd_pos hB) ⁻¹'
        {x : insertionBall B | ‖(x : InsertionQuotient.E3)‖ ≤ transitionEnd} := by
  let D : InsertionQuotient hB ≃ₘ⟮𝓡 3, 𝓡 3⟯ insertionBall B :=
    radialCapAttachmentDiffeomorph transitionEnd_pos hB
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    change ‖(D (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB) x) : InsertionQuotient.E3)‖ ≤ transitionEnd
    rw [show (D (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB) x) : InsertionQuotient.E3) = x.val from
      radialCapAttachmentHomeomorph_cap transitionEnd_pos hB x]
    exact x.property
  · intro hp
    let x : InsertionQuotient.Cap := ⟨(D p).val, hp⟩
    refine ⟨x, D.injective ?_⟩
    apply Subtype.ext
    exact radialCapAttachmentHomeomorph_cap transitionEnd_pos hB x

private theorem precision_for_input_error (A : ℝ) (hA : 0 < A) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      2 * A < δ⁻¹ ∧ 1 < δ⁻¹ ∧ δ + Real.sqrt δ < ε := by
  have hc : Continuous (fun δ : ℝ => δ + Real.sqrt δ) := by fun_prop
  have he : ∀ᶠ δ : ℝ in 𝓝 0, δ + Real.sqrt δ < ε :=
    hc.continuousAt.eventually_lt_const (by simpa using hε)
  obtain ⟨r, hr, hrr⟩ := Metric.eventually_nhds_iff.mp he
  let T := 2 * A + 2
  have hT : 0 < T := by dsimp [T]; linarith
  let δ₀ := min (r / 2) (min (1 / 4 : ℝ) (1 / (2 * T)))
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hr) (lt_min (by norm_num) (by positivity))
  have hquarter : δ₀ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨δ₀, hδ₀, hquarter.trans_lt (by norm_num), ?_⟩
  intro δ hδ hδle
  have hδT : δ ≤ 1 / (2 * T) := hδle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hprod : T * δ < 1 := by
    have h := mul_le_mul_of_nonneg_left hδT hT.le
    have heq : T * (1 / (2 * T)) = 1 / 2 := by field_simp
    rw [heq] at h
    linarith
  have hfit : T < δ⁻¹ := by
    rw [inv_eq_one_div]
    exact (lt_div_iff₀ hδ).mpr hprod
  refine ⟨(show 2 * A < T by dsimp [T]; linarith).trans hfit,
    (show 1 < T by dsimp [T]; linarith).trans hfit, ?_⟩
  apply hrr
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ]
  exact (hδle.trans (min_le_left _ _)).trans_lt (half_lt_self hr)

section Geometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

private theorem quotient_cap_volume_eq (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    riemannianVolumeMeasure (𝓡 3) (InsertionQuotient (inv_pos.mpr d.precision_pos))
      (d.positiveSideInsertionMetric hA hAB)
      (range (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary (inv_pos.mpr d.precision_pos)))) =
    riemannianVolumeMeasure (𝓡 3) (insertionBall δ⁻¹) (d.positiveSideCollapseMetric hA hAB)
      {x | ‖(x : InsertionQuotient.E3)‖ ≤ transitionEnd} := by
  rw [original_cap_range, d.positiveSideInsertionMetric_eq_pullback_collapseMetric hA hAB]
  exact riemannianVolumeMeasure_pullbackOpen_preimage (d.positiveSideCollapseMetric hA hAB)
    (radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos))
    ((isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).measurableSet)
end Geometry

theorem exists_normalizedDatum_positiveSideInsertionMetric_cap_volume_bound (A : ℝ) (hA : 0 < A) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ hAB : 2 * A < δ⁻¹, ∀ k : ℕ,
        ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k),
          let hB := inv_pos.mpr d.precision_pos
          letI := radialCapAttachmentChartedSpace transitionEnd_pos hB
          riemannianVolumeMeasure (𝓡 3) (InsertionQuotient hB) (d.positiveSideInsertionMetric hA hAB)
            (range (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB))) ≤
            ENNReal.ofReal (Real.sqrt ((metricScalarAt g x₀)⁻¹)) ^ 3 *
              (2 * riemannianVolumeMeasure (𝓡 3) InsertionQuotient.E3 DifferentialGeometry.Geometry.Neck.metric {x | ‖x‖ ≤ transitionEnd}) := by
  obtain ⟨ε, hε, hvolume⟩ := exists_insertedMetric_scaled_cap_volume_bound A hA
  obtain ⟨δ₀, hδ₀, hhalf, hprecision⟩ := precision_for_input_error A hA ε hε
  refine ⟨δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hδle
  obtain ⟨hAB, hB, hsmall⟩ := hprecision δ hδ hδle
  refine ⟨hAB, ?_⟩
  intro k E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  dsimp only
  have hin : metricDerivENormSupOn
      {q : openCylinder δ⁻¹ | q.val.2 ∈ Icc (-2 * A) 0} 0 d.controlledMetric
      ((roundCylinderMetric (E := InsertionQuotient.E3) (n := 2)).restrictOpen (openCylinder δ⁻¹))
      ((roundCylinderMetric (E := InsertionQuotient.E3) (n := 2)).restrictOpen (openCylinder δ⁻¹)) < ENNReal.ofReal δ :=
    (metricDerivENormSupOn_mono (subset_univ _) (Nat.zero_le k) _ _ _).trans_lt d.controlledMetric_error_lt
  have hsum := ENNReal.add_lt_add_right (a := ENNReal.ofReal (Real.sqrt δ)) ENNReal.ofReal_ne_top hin
  rw [← ENNReal.ofReal_add hδ.le (Real.sqrt_nonneg _)] at hsum
  have herr := hsum.trans ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hsmall)
  have habs : |1 - Real.sqrt δ - 1| = Real.sqrt δ := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hv := hvolume δ⁻¹ hAB hB (1 - Real.sqrt δ) d.controlledMetric_cylinder_lower.1 d.controlledMetric
    (by simpa only [habs] using herr) (metricScalarAt g x₀) d.scalar_pos
  rw [quotient_cap_volume_eq d hA hAB]
  exact hv

local instance InsertionQuotient.instChartedSpaceEuclideanHalfSpaceOfNatNatCap : ChartedSpace (EuclideanHalfSpace 3) InsertionQuotient.Cap := closedBallChartedSpace transitionEnd_pos
private local instance : IsManifold (𝓡∂ 3) ∞ InsertionQuotient.Cap := closedBall_isManifold transitionEnd_pos

theorem exists_wholeCap_metric_domination (A : ℝ) (hA : 0 < A) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ hAB : 2 * A < δ⁻¹, ∀ k : ℕ,
        ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k),
        let j := adjunctionCell (radialCapBoundary transitionEnd_pos)
          (retainedBoundary (inv_pos.mpr d.precision_pos))
        ∀ (x : InsertionQuotient.Cap) (v : TangentSpace (𝓡∂ 3) x),
          (scaleMetric (metricScalarAt g x₀) d.scalar_pos
            (d.oriented.positiveSideInsertionMetric hA hAB)).inner (j x)
            (mfderiv (𝓡∂ 3) (𝓡 3) j x v) (mfderiv (𝓡∂ 3) (𝓡 3) j x v) ≤
          2 * DifferentialGeometry.Geometry.Neck.metric.inner x.val
            (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : InsertionQuotient.Cap → InsertionQuotient.E3) x v)
            (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : InsertionQuotient.Cap → InsertionQuotient.E3) x v) := by
  obtain ⟨δ₀, hδ₀, hhalf, hmod⟩ := DifferentialGeometry.Geometry.Neck.StandardCap.exists_normalizedDatum_insertedMetric_ball_error_lt
    A hA 0 (by norm_num) 0 (1 / 2) (by norm_num)
  refine ⟨δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hle
  obtain ⟨hAB, _, hb⟩ := hmod δ hδ hle
  refine ⟨hAB, ?_⟩
  intro k E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  have hn := hb k (Nat.zero_le k) g x₀ d.oriented
  dsimp only
  intro x v
  rw [d.oriented.positiveSideInsertionMetric_normalization, insertedQuotientMetric_cap]
  let q : insertionBall δ⁻¹ := ⟨x.val, x.property.trans_lt
    (lt_add_of_pos_right transitionEnd (inv_pos.mpr hδ))⟩
  let u : TangentSpace (𝓡 3) q := mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : InsertionQuotient.Cap → InsertionQuotient.E3) x v
  have hq : q ∈ {z : insertionBall δ⁻¹ | ‖z.val‖ ≤ transitionEnd + 0} := by
    change ‖x.val‖ ≤ transitionEnd + 0
    simpa only [add_zero] using x.property
  have hu := (inner_bounds_of_metricDerivENormSupOn_lt
    (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (insertionBall δ⁻¹))
    (insertedMetric hA hAB d.oriented.controlledMetric_cylinder_lower.1 d.oriented.controlledMetric)
    hn hq u).2
  have hnonneg := metric_inner_self_nonneg (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (insertionBall δ⁻¹)) q u
  change (insertedMetric hA hAB d.oriented.controlledMetric_cylinder_lower.1 d.oriented.controlledMetric).inner q u u ≤
    2 * (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (insertionBall δ⁻¹)).inner q u u
  linarith

private theorem ofReal_sqrt_inv_pow_three_eq_ofReal_rpow_neg_three_halves (Q : ℝ) (hQ : 0 < Q) :
    ENNReal.ofReal (Real.sqrt Q⁻¹) ^ 3 = ENNReal.ofReal (Q ^ (-3 / 2 : ℝ)) := by
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 3]
  congr 1
  calc
    (Real.sqrt Q⁻¹) ^ 3 = (Q⁻¹ ^ (1 / 2 : ℝ)) ^ (3 : ℕ) := by rw [Real.sqrt_eq_rpow]
    _ = Q⁻¹ ^ ((1 / 2 : ℝ) * 3) := (Real.rpow_mul_natCast (inv_nonneg.mpr hQ.le) _ 3).symm
    _ = Q ^ (-((1 / 2 : ℝ) * 3)) := (Real.rpow_neg_eq_inv_rpow Q _).symm
    _ = Q ^ (-3 / 2 : ℝ) := by congr 1; ring

private theorem two_le_volume_constant : (2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
  have h : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  simpa only [Real.rpow_one] using h

theorem exists_wholeCap_metric_and_volume_bounds (A : ℝ) (hA : 0 < A) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ hAB : 2 * A < δ⁻¹, ∀ k : ℕ,
        ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k),
        let j := adjunctionCell (radialCapBoundary transitionEnd_pos)
          (retainedBoundary (inv_pos.mpr d.precision_pos))
        let out := d.oriented.positiveSideInsertionMetric hA hAB
        (∀ (x : InsertionQuotient.Cap) (v : TangentSpace (𝓡∂ 3) x),
          (scaleMetric (metricScalarAt g x₀) d.scalar_pos out).inner (j x)
            (mfderiv (𝓡∂ 3) (𝓡 3) j x v) (mfderiv (𝓡∂ 3) (𝓡 3) j x v) ≤
          2 * DifferentialGeometry.Geometry.Neck.metric.inner x.val
            (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : InsertionQuotient.Cap → InsertionQuotient.E3) x v)
            (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : InsertionQuotient.Cap → InsertionQuotient.E3) x v)) ∧
        riemannianVolumeMeasure (𝓡 3) (InsertionQuotient (inv_pos.mpr d.precision_pos)) out (range j) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ) * (metricScalarAt g x₀) ^ (-3 / 2 : ℝ)) *
            riemannianVolumeMeasure (𝓡 3) InsertionQuotient.E3 DifferentialGeometry.Geometry.Neck.metric {x | ‖x‖ ≤ transitionEnd} := by
  obtain ⟨δd, hδd, hdhalf, hd⟩ := exists_wholeCap_metric_domination A hA
  obtain ⟨δv, hδv, _, hv⟩ := exists_normalizedDatum_positiveSideInsertionMetric_cap_volume_bound A hA
  refine ⟨min δd δv, lt_min hδd hδv, (min_le_left _ _).trans_lt hdhalf, ?_⟩
  intro δ hδ hle
  obtain ⟨hAB, hd⟩ := hd δ hδ (hle.trans (min_le_left _ _))
  obtain ⟨_, hv⟩ := hv δ hδ (hle.trans (min_le_right _ _))
  refine ⟨hAB, ?_⟩
  intro k E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  refine ⟨hd k g x₀ d, ?_⟩
  have hvol := hv k g x₀ d.oriented
  rw [ofReal_sqrt_inv_pow_three_eq_ofReal_rpow_neg_three_halves _ d.scalar_pos] at hvol
  have hcoeff : ENNReal.ofReal ((metricScalarAt g x₀) ^ (-3 / 2 : ℝ)) * 2 ≤
      ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ) * (metricScalarAt g x₀) ^ (-3 / 2 : ℝ)) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    calc
      _ ≤ ENNReal.ofReal ((metricScalarAt g x₀) ^ (-3 / 2 : ℝ)) *
          ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul' le_rfl (by simpa using ENNReal.ofReal_le_ofReal two_le_volume_constant)
      _ = _ := mul_comm _ _
  exact (hvol.trans_eq (mul_assoc _ _ _).symm).trans (mul_le_mul' hcoeff le_rfl)

end DifferentialGeometry.RicciFlow.Surgery.StandardCap
end
