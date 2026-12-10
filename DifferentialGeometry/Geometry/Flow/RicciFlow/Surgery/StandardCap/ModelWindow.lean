module

public import DifferentialGeometry.Geometry.Neck.StandardCap.Distance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.NormalizedInsertion
public import DifferentialGeometry.Geometry.Neck.StandardCapCurvature
public import DifferentialGeometry.Geometry.Neck.StandardCap.NormalizedInsertionNorm
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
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
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

noncomputable section

section
open Bundle Manifold Set Function IsManifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap

def deepRadius (A : ℝ) : ℝ := min 1 (min transitionEnd (conformalRadius (-7 * A / 4))) / 2

def positiveRadius (A : ℝ) : ℝ := deepRadius A / 2

def positiveRegion (A : ℝ) : Set InsertionQuotient.E3 := {x | ‖x‖ ≤ positiveRadius A}

def deepRegion (A : ℝ) : Set InsertionQuotient.E3 := {x | ‖x‖ ≤ deepRadius A}

theorem fixed_radii_bounds (A : ℝ) :
    0 < positiveRadius A ∧ positiveRadius A < deepRadius A ∧
      deepRadius A < min 1 transitionEnd ∧ deepRadius A < conformalRadius (-7 * A / 4) := by
  let R := min 1 (min transitionEnd (conformalRadius (-7 * A / 4)))
  have hR : 0 < R := lt_min zero_lt_one (lt_min transitionEnd_pos (conformalRadius_pos _))
  have hd : 0 < deepRadius A := half_pos hR
  refine ⟨half_pos hd, half_lt_self hd, ?_, ?_⟩
  · apply lt_min
    · exact (half_lt_self hR).trans_le (min_le_left _ _)
    · exact (half_lt_self hR).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  · exact (half_lt_self hR).trans_le ((min_le_right _ _).trans (min_le_right _ _))

theorem fixed_regions_properties (A : ℝ) :
    IsCompact (positiveRegion A) ∧ IsCompact (deepRegion A) ∧
      positiveRegion A ⊆ deepRegion A ∧
      ∀ x ∈ positiveRegion A, ∀ u v : TangentSpace (𝓡 3) x,
        DifferentialGeometry.Geometry.Neck.metric.inner x u u * DifferentialGeometry.Geometry.Neck.metric.inner x v v - DifferentialGeometry.Geometry.Neck.metric.inner x u v ^ 2 ≠ 0 →
          0 < sectionalCurvature DifferentialGeometry.Geometry.Neck.metric x u v := by
  obtain ⟨_hp, hpd, hd, _hc⟩ := fixed_radii_bounds A
  have hpcompact : IsCompact (positiveRegion A) := by
    simpa only [positiveRegion, Metric.closedBall, dist_zero_right] using
      isCompact_closedBall (0 : InsertionQuotient.E3) (positiveRadius A)
  have hdcompact : IsCompact (deepRegion A) := by
    simpa only [deepRegion, Metric.closedBall, dist_zero_right] using
      isCompact_closedBall (0 : InsertionQuotient.E3) (deepRadius A)
  refine ⟨hpcompact, hdcompact, fun x hx => hx.trans hpd.le, ?_⟩
  intro x hx u v hplane
  have hxL : ‖x‖ < transitionEnd := (hx.trans_lt hpd).trans (hd.trans_le (min_le_right _ _))
  exact DifferentialGeometry.Geometry.Neck.sectionalCurvature_pos hxL u v hplane

attribute [local instance] InsertionQuotient.quotientChartedSpace InsertionQuotient.quotientIsManifold

theorem normalizedDatum_positiveSideInsertionMetric_fixed_deep
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
    (d : normalizedDatum g x₀ δ k) {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    let hB := inv_pos.mpr d.precision_pos
    letI := radialCapAttachmentChartedSpace transitionEnd_pos hB
    letI := closedBallChartedSpace transitionEnd_pos
    ∀ (x : {x : InsertionQuotient.E3 // ‖x‖ ≤ transitionEnd}), x.val ∈ deepRegion A →
      ∀ (v w : TangentSpace (𝓡∂ 3) x),
      (scaleMetric (metricScalarAt g x₀) d.scalar_pos (d.positiveSideInsertionMetric hA hAB)).inner
        (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB) x)
        (mfderiv (𝓡∂ 3) (𝓡 3) (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB)) x v)
        (mfderiv (𝓡∂ 3) (𝓡 3) (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB)) x w) =
      (1 - Real.sqrt δ) * DifferentialGeometry.Geometry.Neck.metric.inner x.val
        (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : {x : InsertionQuotient.E3 // ‖x‖ ≤ transitionEnd} → InsertionQuotient.E3) x v)
        (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : {x : InsertionQuotient.E3 // ‖x‖ ≤ transitionEnd} → InsertionQuotient.E3) x w) := by
  let := closedBallChartedSpace transitionEnd_pos
  dsimp only
  intro x hx v w
  have hx' : ‖x.val‖ < conformalRadius (-7 * A / 4) := hx.trans_lt (fixed_radii_bounds A).2.2.2
  have h := d.positiveSideInsertionMetric_cap_of_inner hA hAB x hx' v w
  rw [scaleMetric_inner, h]
  field_simp [d.scalar_pos.ne']


def modelWindow (R : ℝ) : Opens InsertionQuotient.E3 :=
  ⟨{x | ‖x‖ < R}, isOpen_lt continuous_norm continuous_const⟩

theorem modelWindow_eq_intrinsic (R : ℝ) :
    (modelWindow R : Set InsertionQuotient.E3) = {x | (riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric 0 x).toReal < R} := by
  ext x
  change ‖x‖ < R ↔ (riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric 0 x).toReal < R
  rw [Geometry.Neck.StandardCap.distance_zero]

theorem modelWindow_le_insertionBall {R B : ℝ} (hfit : R ≤ transitionEnd + B) :
    modelWindow R ≤ Geometry.Neck.insertionBall B := fun _ hx => hx.trans_le hfit

def modelWindowMap {R B : ℝ} (hB : 0 < B) (hfit : R ≤ transitionEnd + B) :
    modelWindow R → InsertionQuotient hB :=
  (radialCapAttachmentDiffeomorph transitionEnd_pos hB).symm ∘
    Opens.inclusion (modelWindow_le_insertionBall hfit)

theorem modelWindowMap_realization {R B : ℝ} (hB : 0 < B) (hfit : R ≤ transitionEnd + B)
    (x : modelWindow R) :
    radialCapAttachmentDiffeomorph transitionEnd_pos hB (modelWindowMap hB hfit x) =
      Opens.inclusion (modelWindow_le_insertionBall hfit) x :=
  (radialCapAttachmentDiffeomorph transitionEnd_pos hB).apply_symm_apply _

private theorem restrictedChart_mem_maximalAtlas (U : Opens InsertionQuotient.E3) (hU : Nonempty U)
    (e : OpenPartialHomeomorph InsertionQuotient.E3 InsertionQuotient.E3) (he : e ∈ maximalAtlas (𝓡 3) ∞ InsertionQuotient.E3) :
    e.subtypeRestr hU ∈ maximalAtlas (𝓡 3) ∞ U := by
  apply DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (e ∘ (Subtype.val : U → InsertionQuotient.E3))
      (e.subtypeRestr hU).source
    exact (contMDiffOn_of_mem_maximalAtlas he).comp
      (contMDiff_subtype_val (U := U)).contMDiffOn
      (fun x hx => by simpa only [e.subtypeRestr_source hU] using hx)
  · intro z hz
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U (e.subtypeRestr hU).symm
      (e.subtypeRestr hU).target z).mp
    apply ((contMDiffOn_symm_of_mem_maximalAtlas he).mono
      (e.subtypeRestr_target_subset hU)).congr
      (fun w hw => e.subtypeRestr_symm_apply hU hw) z hz

private theorem smoothEmbedding_into_open
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (U : Opens InsertionQuotient.E3) (f : M → U)
    (hf : IsSmoothEmbedding I (𝓡 3) ∞ (fun x => (f x : InsertionQuotient.E3))) :
    IsSmoothEmbedding I (𝓡 3) ∞ f := by
  refine ⟨?_, (_root_.Topology.IsEmbedding.subtypeVal.of_comp_iff).mp hf.isEmbedding⟩
  obtain ⟨F, hF, hF', hfimm⟩ := hf.isImmersion
  let := hF
  let := hF'
  refine ⟨F, hF, hF', ?_⟩
  intro x
  let h := hfimm x
  have hU : Nonempty U := ⟨f x⟩
  let c := h.codChart.subtypeRestr hU
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    (show ContinuousAt f x from (continuous_induced_rng.mpr hf.contMDiff.continuous).continuousAt)
    h.equiv h.domChart c h.mem_domChart_source ?_ h.domChart_mem_maximalAtlas
    (restrictedChart_mem_maximalAtlas U hU h.codChart h.codChart_mem_maximalAtlas) ?_
  · simpa only [c, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using h.mem_codChart_source
  · exact h.writtenInCharts

private theorem smoothEmbedding_into_attachment {B : ℝ} (hB : 0 < B)
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → InsertionQuotient hB)
    (hf : IsSmoothEmbedding I (𝓡 3) ∞
      (radialCapAttachmentHomeomorph transitionEnd_pos hB ∘ f : M → Geometry.Neck.insertionBall B)) :
    letI := radialCapAttachmentChartedSpace transitionEnd_pos hB
    IsSmoothEmbedding I (𝓡 3) ∞ f := by
  let := radialCapAttachmentChartedSpace transitionEnd_pos hB
  let := radialCapAttachment_isManifold transitionEnd_pos hB
  let d := radialCapAttachmentDiffeomorph transitionEnd_pos hB
  refine ⟨?_, ((radialCapAttachmentHomeomorph transitionEnd_pos hB).isEmbedding.of_comp_iff).mp hf.isEmbedding⟩
  obtain ⟨F, hF, hF', hfimm⟩ := hf.isImmersion
  let := hF
  let := hF'
  refine ⟨F, hF, hF', ?_⟩
  intro x
  let h := hfimm x
  let c := d.toHomeomorph.toOpenPartialHomeomorph.trans h.codChart
  have hc : c ∈ maximalAtlas (𝓡 3) ∞ (InsertionQuotient hB) := by
    apply DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
        d.contMDiff.contMDiffOn (fun _ hy => hy.2)
    · change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (d.symm ∘ h.codChart.symm) c.target
      have hd : ContMDiffOn (𝓡 3) (𝓡 3) ∞ d.symm univ := d.symm.contMDiff.contMDiffOn
      exact hd.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).mono
          (fun _ hy => hy.1)) (fun _ _ => mem_univ _)
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    (show ContinuousAt f x from
      ((radialCapAttachmentHomeomorph transitionEnd_pos hB).isEmbedding.continuous_iff.mpr
        hf.contMDiff.continuous).continuousAt)
    h.equiv h.domChart c h.mem_domChart_source ⟨mem_univ _, h.mem_codChart_source⟩
    h.domChart_mem_maximalAtlas hc ?_
  exact h.writtenInCharts

theorem isSmoothEmbedding_modelWindowMap {R B : ℝ} (hB : 0 < B)
    (hfit : R ≤ transitionEnd + B) :
    IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (modelWindowMap hB hfit) := by
  apply smoothEmbedding_into_attachment hB
  have he : (radialCapAttachmentHomeomorph transitionEnd_pos hB ∘ modelWindowMap hB hfit :
      modelWindow R → Geometry.Neck.insertionBall B) = Opens.inclusion (modelWindow_le_insertionBall hfit) :=
    funext (modelWindowMap_realization hB hfit)
  rw [he]
  apply smoothEmbedding_into_open (Geometry.Neck.insertionBall B)
  exact IsSmoothEmbedding.of_opens (modelWindow R)

theorem modelWindowMap_mfderiv_realization {R B : ℝ} (hB : 0 < B)
    (hfit : R ≤ transitionEnd + B) (x : modelWindow R) (v : TangentSpace (𝓡 3) x) :
    mfderiv (𝓡 3) (𝓡 3) (radialCapAttachmentDiffeomorph transitionEnd_pos hB)
      (modelWindowMap hB hfit x) (mfderiv (𝓡 3) (𝓡 3) (modelWindowMap hB hfit) x v) = v := by
  let e := radialCapAttachmentDiffeomorph transitionEnd_pos hB
  have hj := (isSmoothEmbedding_modelWindowMap hB hfit).contMDiff
  have he : (e ∘ modelWindowMap hB hfit : modelWindow R → Geometry.Neck.insertionBall B) =
      Opens.inclusion (modelWindow_le_insertionBall hfit) :=
    funext (modelWindowMap_realization hB hfit)
  have hd := mfderiv_comp_apply x (e.contMDiff.mdifferentiableAt (by decide))
    (hj.mdifferentiableAt (by decide)) v
  erw [he, mfderiv_opens_incl] at hd
  exact hd.symm

theorem modelWindowMap_isLocalDiffeomorph {R B : ℝ} (hB : 0 < B)
    (hfit : R ≤ transitionEnd + B) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (modelWindowMap hB hfit) := by
  apply isLocalDiffeomorph_of_injective_mfderiv _ (isSmoothEmbedding_modelWindowMap hB hfit).contMDiff
  · intro x v w he
    have hv := modelWindowMap_mfderiv_realization hB hfit x v
    have hw := modelWindowMap_mfderiv_realization hB hfit x w
    rw [he] at hv
    exact hv.symm.trans hw
  · rfl

theorem modelWindowMap_agrees_cap {R B : ℝ} (hB : 0 < B) (hfit : R ≤ transitionEnd + B)
    (x : {x : InsertionQuotient.E3 // ‖x‖ ≤ transitionEnd}) (hx : ‖x.val‖ < R) :
    modelWindowMap hB hfit ⟨x.val, hx⟩ =
      adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB) x := by
  apply (radialCapAttachmentDiffeomorph transitionEnd_pos hB).injective
  erw [modelWindowMap_realization]
  apply Subtype.ext
  rfl

theorem fixed_deep_mem_modelWindow (A D : ℝ) (hD : 0 < D) :
    deepRegion A ⊆ modelWindow (D + 1) := by
  intro x hx
  have hd := (fixed_radii_bounds A).2.2.1.trans_le (min_le_left _ _)
  exact hx.trans_lt (hd.trans (by linarith))

theorem modelWindowMap_restrict {R S B : ℝ} (hB : 0 < B) (hRS : R ≤ S)
    (hfit : S ≤ transitionEnd + B) (x : modelWindow R) :
    modelWindowMap hB hfit (⟨x.val, x.property.trans_le hRS⟩ : modelWindow S) =
      modelWindowMap hB (hRS.trans hfit) x := rfl

def modelWindowPullback {R B : ℝ} (hB : 0 < B) (hfit : R ≤ transitionEnd + B)
    (g : SmoothRiemannianMetric (𝓡 3) (InsertionQuotient hB)) :
    SmoothRiemannianMetric (𝓡 3) (modelWindow R) :=
  pullbackMetricOfInjectiveLocalDiffeomorph g (modelWindowMap hB hfit)
    (modelWindowMap_isLocalDiffeomorph hB hfit)
    (isSmoothEmbedding_modelWindowMap hB hfit).isEmbedding.injective

theorem modelWindowPullback_inner {R B : ℝ} (hB : 0 < B) (hfit : R ≤ transitionEnd + B)
    (g : SmoothRiemannianMetric (𝓡 3) (InsertionQuotient hB))
    (x : modelWindow R) (v w : TangentSpace (𝓡 3) x) :
    (modelWindowPullback hB hfit g).inner x v w =
      g.inner (modelWindowMap hB hfit x)
        (mfderiv (𝓡 3) (𝓡 3) (modelWindowMap hB hfit) x v)
        (mfderiv (𝓡 3) (𝓡 3) (modelWindowMap hB hfit) x w) :=
  pullbackMetricOfInjectiveLocalDiffeomorph_inner _ _ _ _ _ _ _

theorem modelWindowPullback_restrict {R S B : ℝ} (hB : 0 < B) (hRS : R ≤ S)
    (hfit : S ≤ transitionEnd + B)
    (g : SmoothRiemannianMetric (𝓡 3) (InsertionQuotient hB)) :
    modelWindowPullback hB (hRS.trans hfit) g =
      (modelWindowPullback hB hfit g).restrictOpenOfSubset
        (fun _ hx => hx.trans_le hRS : modelWindow R ≤ modelWindow S) := by
  let hsub : modelWindow R ≤ modelWindow S := fun _ hx => hx.trans_le hRS
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  change (modelWindowPullback hB (hRS.trans hfit) g).inner x v w =
    (modelWindowPullback hB hfit g).inner (Opens.inclusion hsub x) v w
  have hmap : modelWindowMap hB (hRS.trans hfit) =
      modelWindowMap hB hfit ∘ Opens.inclusion hsub := rfl
  have hd : mfderiv (𝓡 3) (𝓡 3) (modelWindowMap hB (hRS.trans hfit)) x =
      mfderiv (𝓡 3) (𝓡 3) (modelWindowMap hB hfit) (Opens.inclusion hsub x) := by
    rw [hmap, mfderiv_comp x
      ((isSmoothEmbedding_modelWindowMap hB hfit).contMDiff.mdifferentiableAt (by decide))
      ((contMDiff_inclusion (I := 𝓡 3) (n := ∞) hsub).mdifferentiableAt (by decide)),
      mfderiv_opens_incl]
    rfl
  have hs := modelWindowPullback_inner hB (hRS.trans hfit) g x v w
  have hl := modelWindowPullback_inner hB hfit g (Opens.inclusion hsub x) v w
  rw [hd] at hs
  exact hs.trans hl.symm

theorem modelWindowPullback_insertedQuotientMetric {A B η R : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (hfit : R ≤ transitionEnd + B) :
    let hB : 0 < B := (mul_pos (by norm_num : (0 : ℝ) < 2) hA).trans hAB
    modelWindowPullback hB hfit (insertedQuotientMetric hA hAB hη h) =
      (Geometry.Neck.insertedMetric hA hAB hη h).restrictOpenOfSubset
        (modelWindow_le_insertionBall hfit) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [modelWindowPullback_inner]
  erw [insertedQuotientMetric_inner]
  erw [modelWindowMap_mfderiv_realization, modelWindowMap_mfderiv_realization,
    modelWindowMap_realization]
  rfl

theorem normalizedDatum_modelWindowPullback
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
    (d : DifferentialGeometry.Geometry.Neck.normalizedDatum g x₀ δ k) {A R : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹)
    (hfit : R ≤ transitionEnd + δ⁻¹) :
    modelWindowPullback (inv_pos.mpr d.precision_pos) hfit
      (scaleMetric (metricScalarAt g x₀) d.scalar_pos (d.positiveSideInsertionMetric hA hAB)) =
      (Geometry.Neck.insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric).restrictOpenOfSubset
        (modelWindow_le_insertionBall hfit) := by
  rw [d.positiveSideInsertionMetric_normalization]
  exact modelWindowPullback_insertedQuotientMetric hA hAB _ _ hfit

private local instance (O : Opens InsertionQuotient.E3) : SigmaCompactSpace O :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3) O.isOpen)

private theorem window_norm_le_ball {R B D : ℝ} (hfit : R ≤ transitionEnd + B)
    (g : SmoothRiemannianMetric (𝓡 3) (Geometry.Neck.insertionBall B)) (m : ℕ) :
    metricDerivENormSupOn
      {x : modelWindow R | (riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric 0 x.val).toReal < D} m
      (g.restrictOpenOfSubset (modelWindow_le_insertionBall hfit))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (modelWindow R)) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (modelWindow R)) ≤
    metricDerivENormSupOn {x : Geometry.Neck.insertionBall B | ‖x.val‖ ≤ transitionEnd + D} m
      g (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (Geometry.Neck.insertionBall B)) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (Geometry.Neck.insertionBall B)) := by
  apply (metricDerivENormSupOn_le_iff _ _ _ _ _ _).mpr
  intro j hj x hx
  have hn := DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat.metricDerivNorm_flat
    (modelWindow_le_insertionBall hfit) g (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (Geometry.Neck.insertionBall B))
    (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (Geometry.Neck.insertionBall B)) j x
  rw [SmoothRiemannianMetric.restrictOpen_flat] at hn
  rw [hn]
  apply ofReal_metricDerivNorm_le_sup _ m _ _ _ hj
  change ‖x.val‖ ≤ transitionEnd + D
  change (riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric 0 x.val).toReal < D at hx
  rw [Geometry.Neck.StandardCap.distance_zero] at hx
  linarith [transitionEnd_pos]

theorem exists_normalizedDatum_modelWindow_error_lt
    (A : ℝ) (hA : 0 < A) (D : ℝ) (hD : 0 < D) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ (hAB : 2 * A < δ⁻¹) (hfit : D + 1 ≤ transitionEnd + δ⁻¹),
        ∀ k : ℕ, m ≤ k →
        ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : DifferentialGeometry.Geometry.Neck.normalizedDatum g x₀ δ k),
        metricDerivENormSupOn
          {x : modelWindow (D + 1) | (riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric 0 x.val).toReal < D} m
          (modelWindowPullback (inv_pos.mpr d.precision_pos) hfit
            (scaleMetric (metricScalarAt g x₀) d.scalar_pos (d.positiveSideInsertionMetric hA hAB)))
          (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (modelWindow (D + 1))) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (modelWindow (D + 1))) <
          ENNReal.ofReal ε := by
  obtain ⟨δ₀, hδ₀, hhalf, hmod⟩ := DifferentialGeometry.Geometry.Neck.StandardCap.exists_normalizedDatum_insertedMetric_ball_error_lt
    A hA D hD.le m ε hε
  refine ⟨δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hδle
  obtain ⟨hAB, hDB, hb⟩ := hmod δ hδ hδle
  have hfit : D + 1 ≤ transitionEnd + δ⁻¹ := by linarith [transitionEnd_pos]
  refine ⟨hAB, hfit, ?_⟩
  intro k hmk E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  rw [normalizedDatum_modelWindowPullback]
  exact (window_norm_le_ball hfit _ m).trans_lt (hb k hmk g x₀ d)

end DifferentialGeometry.RicciFlow.Surgery.StandardCap
end
