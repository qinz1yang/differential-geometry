module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.NormalizedInsertionOrder
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticPinchingInsertion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.InsertionVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.NormalizedInsertionNorm
public import DifferentialGeometry.Geometry.Measure.PullbackOpen
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.WideStaticRequests
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure MeasureTheory
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow.StandardCap
abbrev FixedStaticInsertion.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FixedStaticInsertion.Cap := {x : FixedStaticInsertion.E3 // ‖x‖ ≤ transitionEnd}
local instance FixedStaticInsertion.instChartedSpaceEuclideanHalfSpaceOfNatNatCap : ChartedSpace (EuclideanHalfSpace 3) FixedStaticInsertion.Cap := closedBallChartedSpace transitionEnd_pos
local instance FixedStaticInsertion.instIsManifoldCap : IsManifold (𝓡∂ 3) ∞ FixedStaticInsertion.Cap := closedBall_isManifold transitionEnd_pos
local instance FixedStaticInsertion.instChartedSpaceE3InsertionQuotient {B : ℝ} {hB : 0 < B} : ChartedSpace FixedStaticInsertion.E3 (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
local instance FixedStaticInsertion.instIsManifoldInsertionQuotient {B : ℝ} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB

local instance FixedStaticInsertion.instMeasurableSpaceE3 : MeasurableSpace FixedStaticInsertion.E3 := borel FixedStaticInsertion.E3
local instance FixedStaticInsertion.instBorelSpaceE3 : BorelSpace FixedStaticInsertion.E3 := ⟨rfl⟩
private local instance FixedStaticInsertion.instMeasurableSpaceOpens (U : Opens FixedStaticInsertion.E3) : MeasurableSpace U := borel U
private local instance FixedStaticInsertion.instBorelSpaceOpens (U : Opens FixedStaticInsertion.E3) : BorelSpace U := ⟨rfl⟩
private local instance FixedStaticInsertion.instLocallyCompactSpaceOpens (U : Opens FixedStaticInsertion.E3) : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
local instance FixedStaticInsertion.quotientT2Space {B : ℝ} {hB : 0 < B} :
    T2Space (InsertionQuotient hB) := radialCapAttachment_t2Space transitionEnd_pos hB
local instance FixedStaticInsertion.quotientSecondCountable {B : ℝ} {hB : 0 < B} :
    SecondCountableTopology (InsertionQuotient hB) := radialCapAttachment_secondCountableTopology transitionEnd_pos hB
local instance FixedStaticInsertion.quotientLocallyCompact {B : ℝ} {hB : 0 < B} :
    LocallyCompactSpace (InsertionQuotient hB) := by
  let : LocallyCompactSpace {x : FixedStaticInsertion.E3 // ‖x‖ < transitionEnd + B} :=
    (isOpen_lt continuous_norm continuous_const).locallyCompactSpace
  exact (radialCapAttachmentHomeomorph transitionEnd_pos hB : InsertionQuotient hB ≃ₜ insertionBall B).isClosedEmbedding.locallyCompactSpace
local instance FixedStaticInsertion.quotientMeasurable {B : ℝ} {hB : 0 < B} :
    MeasurableSpace (InsertionQuotient hB) := borel (InsertionQuotient hB)
local instance FixedStaticInsertion.quotientBorel {B : ℝ} {hB : 0 < B} :
    BorelSpace (InsertionQuotient hB) := ⟨rfl⟩

abbrev FixedStaticInsertion.S2 := Metric.sphere (0 : FixedStaticInsertion.E3) 1
private def capTip : FixedStaticInsertion.Cap := ⟨0, by simpa using transitionEnd_pos.le⟩
def FixedStaticInsertion.capPoint {B : ℝ} (hB : 0 < B) (x : FixedStaticInsertion.Cap) : insertionBall B :=
  ⟨x.val, x.property.trans_lt (lt_add_of_pos_right transitionEnd hB)⟩
def FixedStaticInsertion.retainedPoint {B : ℝ} (q : FixedStaticInsertion.S2 × Ico (0 : ℝ) B) : insertionBall B :=
  ⟨(transitionEnd + q.2.val) • (q.1 : FixedStaticInsertion.E3), by
    change ‖(transitionEnd + q.2.val) • (q.1 : FixedStaticInsertion.E3)‖ < transitionEnd + B
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (add_pos_of_pos_of_nonneg transitionEnd_pos q.2.property.1),
      mem_sphere_zero_iff_norm.mp q.1.property, mul_one]
    linarith [q.2.property.2]⟩
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}


private theorem fixedStaticInsertion_original_cap_range {B : ℝ} (hB : 0 < B) :
    range (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB)) =
      (radialCapAttachmentDiffeomorph transitionEnd_pos hB) ⁻¹'
        {x : insertionBall B | ‖(x : FixedStaticInsertion.E3)‖ ≤ transitionEnd} := by
  let D : InsertionQuotient hB ≃ₘ⟮𝓡 3, 𝓡 3⟯ insertionBall B :=
    radialCapAttachmentDiffeomorph transitionEnd_pos hB
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    change ‖(D (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB) x) : FixedStaticInsertion.E3)‖ ≤ transitionEnd
    rw [show (D (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB) x) : FixedStaticInsertion.E3) = x.val from
      radialCapAttachmentHomeomorph_cap transitionEnd_pos hB x]
    exact x.property
  · intro hp
    let x : FixedStaticInsertion.Cap := ⟨(D p).val, hp⟩
    refine ⟨x, D.injective ?_⟩
    apply Subtype.ext
    exact radialCapAttachmentHomeomorph_cap transitionEnd_pos hB x

private theorem fixedStaticInsertion_precision_for_input_error (A : ℝ) (hA : 0 < A) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      2 * A < δ⁻¹ ∧ 1 < δ⁻¹ ∧ δ + Real.sqrt δ < ε := by
  have hc : Continuous (fun δ : ℝ => δ + Real.sqrt δ) := continuous_id.add Real.continuous_sqrt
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

private theorem fixedStaticInsertion_quotient_cap_volume_eq (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    riemannianVolumeMeasure (𝓡 3) (InsertionQuotient (inv_pos.mpr d.precision_pos))
      (d.positiveSideInsertionMetric hA hAB)
      (range (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary (inv_pos.mpr d.precision_pos)))) =
    riemannianVolumeMeasure (𝓡 3) (insertionBall δ⁻¹) (d.positiveSideCollapseMetric hA hAB)
      {x | ‖(x : FixedStaticInsertion.E3)‖ ≤ transitionEnd} := by
  rw [fixedStaticInsertion_original_cap_range, d.positiveSideInsertionMetric_eq_pullback_collapseMetric hA hAB]
  exact DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_pullbackOpen_preimage (d.positiveSideCollapseMetric hA hAB)
    (radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos))
    ((isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).measurableSet)

private theorem fixedStaticInsertion_cap_volume_bound (A : ℝ) (hA : 0 < A) :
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
              (2 * riemannianVolumeMeasure (𝓡 3) FixedStaticInsertion.E3 metric {x | ‖x‖ ≤ transitionEnd}) := by
  obtain ⟨ε, hε, hvolume⟩ := exists_insertedMetric_scaled_cap_volume_bound A hA
  obtain ⟨δ₀, hδ₀, hhalf, hprecision⟩ := fixedStaticInsertion_precision_for_input_error A hA ε hε
  refine ⟨δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hδle
  obtain ⟨hAB, hB, hsmall⟩ := hprecision δ hδ hδle
  refine ⟨hAB, ?_⟩
  intro k E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  dsimp only
  have hin : metricDerivENormSupOn
      {q : openCylinder δ⁻¹ | q.val.2 ∈ Icc (-2 * A) 0} 0 d.controlledMetric
      ((roundCylinderMetric (E := FixedStaticInsertion.E3) (n := 2)).restrictOpen (openCylinder δ⁻¹))
      ((roundCylinderMetric (E := FixedStaticInsertion.E3) (n := 2)).restrictOpen (openCylinder δ⁻¹)) < ENNReal.ofReal δ :=
    (metricDerivENormSupOn_mono (subset_univ _) (Nat.zero_le k) _ _ _).trans_lt d.controlledMetric_error_lt
  have hsum := ENNReal.add_lt_add_right (a := ENNReal.ofReal (Real.sqrt δ)) ENNReal.ofReal_ne_top hin
  rw [← ENNReal.ofReal_add hδ.le (Real.sqrt_nonneg _)] at hsum
  have herr := hsum.trans ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hsmall)
  have habs : |1 - Real.sqrt δ - 1| = Real.sqrt δ := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hv := hvolume δ⁻¹ hAB hB (1 - Real.sqrt δ) d.controlledMetric_cylinder_lower.1 d.controlledMetric
    (by simpa only [habs] using herr) (metricScalarAt g x₀) d.scalar_pos
  rw [fixedStaticInsertion_quotient_cap_volume_eq d hA hAB]
  exact hv

private theorem fixedStaticInsertion_wholeCap_metric_domination (A : ℝ) (hA : 0 < A) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ hAB : 2 * A < δ⁻¹, ∀ k : ℕ,
        ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k),
        let j := adjunctionCell (radialCapBoundary transitionEnd_pos)
          (retainedBoundary (inv_pos.mpr d.precision_pos))
        ∀ (x : FixedStaticInsertion.Cap) (v : TangentSpace (𝓡∂ 3) x),
          (scaleMetric (metricScalarAt g x₀) d.scalar_pos
            (d.oriented.positiveSideInsertionMetric hA hAB)).inner (j x)
            (mfderiv (𝓡∂ 3) (𝓡 3) j x v) (mfderiv (𝓡∂ 3) (𝓡 3) j x v) ≤
          2 * metric.inner x.val
            (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : FixedStaticInsertion.Cap → FixedStaticInsertion.E3) x v)
            (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : FixedStaticInsertion.Cap → FixedStaticInsertion.E3) x v) := by
  obtain ⟨δ₀, hδ₀, hhalf, hmod⟩ := exists_normalizedDatum_insertedMetric_ball_error_lt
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
  let u : TangentSpace (𝓡 3) q := mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : FixedStaticInsertion.Cap → FixedStaticInsertion.E3) x v
  have hq : q ∈ {z : insertionBall δ⁻¹ | ‖z.val‖ ≤ transitionEnd + 0} := by
    change ‖x.val‖ ≤ transitionEnd + 0
    simpa only [add_zero] using x.property
  have hu := (inner_bounds_of_metricDerivENormSupOn_lt
    (metric.restrictOpen (insertionBall δ⁻¹))
    (insertedMetric hA hAB d.oriented.controlledMetric_cylinder_lower.1 d.oriented.controlledMetric)
    hn hq u).2
  have hnonneg := metric_inner_self_nonneg (metric.restrictOpen (insertionBall δ⁻¹)) q u
  change (insertedMetric hA hAB d.oriented.controlledMetric_cylinder_lower.1 d.oriented.controlledMetric).inner q u u ≤
    2 * (metric.restrictOpen (insertionBall δ⁻¹)).inner q u u
  linarith

private theorem fixedStaticInsertion_ofReal_sqrt_inv_pow_three_eq_ofReal_rpow_neg_three_halves
    (Q : ℝ) (hQ : 0 < Q) :
    ENNReal.ofReal (Real.sqrt Q⁻¹) ^ 3 = ENNReal.ofReal (Q ^ (-3 / 2 : ℝ)) := by
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 3]
  congr 1
  calc
    (Real.sqrt Q⁻¹) ^ 3 = (Q⁻¹ ^ (1 / 2 : ℝ)) ^ (3 : ℕ) := by rw [Real.sqrt_eq_rpow]
    _ = Q⁻¹ ^ ((1 / 2 : ℝ) * 3) := (Real.rpow_mul_natCast (inv_nonneg.mpr hQ.le) _ 3).symm
    _ = Q ^ (-((1 / 2 : ℝ) * 3)) := (Real.rpow_neg_eq_inv_rpow Q _).symm
    _ = Q ^ (-3 / 2 : ℝ) := by congr 1; ring

private theorem fixedStaticInsertion_two_le_volume_constant : (2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
  have h : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  simpa only [Real.rpow_one] using h

private theorem fixedStaticInsertion_exists_wholeCap_metric_and_volume_bounds (A : ℝ) (hA : 0 < A) :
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
        (∀ (x : FixedStaticInsertion.Cap) (v : TangentSpace (𝓡∂ 3) x),
          (scaleMetric (metricScalarAt g x₀) d.scalar_pos out).inner (j x)
            (mfderiv (𝓡∂ 3) (𝓡 3) j x v) (mfderiv (𝓡∂ 3) (𝓡 3) j x v) ≤
          2 * metric.inner x.val
            (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : FixedStaticInsertion.Cap → FixedStaticInsertion.E3) x v)
            (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : FixedStaticInsertion.Cap → FixedStaticInsertion.E3) x v)) ∧
        riemannianVolumeMeasure (𝓡 3) (InsertionQuotient (inv_pos.mpr d.precision_pos)) out (range j) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ) * (metricScalarAt g x₀) ^ (-3 / 2 : ℝ)) *
            riemannianVolumeMeasure (𝓡 3) FixedStaticInsertion.E3 metric {x | ‖x‖ ≤ transitionEnd} := by
  obtain ⟨δd, hδd, hdhalf, hd⟩ := fixedStaticInsertion_wholeCap_metric_domination A hA
  obtain ⟨δv, hδv, _, hv⟩ := fixedStaticInsertion_cap_volume_bound A hA
  refine ⟨min δd δv, lt_min hδd hδv, (min_le_left _ _).trans_lt hdhalf, ?_⟩
  intro δ hδ hle
  obtain ⟨hAB, hd⟩ := hd δ hδ (hle.trans (min_le_left _ _))
  obtain ⟨_, hv⟩ := hv δ hδ (hle.trans (min_le_right _ _))
  refine ⟨hAB, ?_⟩
  intro k E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  refine ⟨hd k g x₀ d, ?_⟩
  have hvol := hv k g x₀ d.oriented
  rw [fixedStaticInsertion_ofReal_sqrt_inv_pow_three_eq_ofReal_rpow_neg_three_halves _ d.scalar_pos] at hvol
  have hcoeff : ENNReal.ofReal ((metricScalarAt g x₀) ^ (-3 / 2 : ℝ)) * 2 ≤
      ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ) * (metricScalarAt g x₀) ^ (-3 / 2 : ℝ)) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    calc
      _ ≤ ENNReal.ofReal ((metricScalarAt g x₀) ^ (-3 / 2 : ℝ)) *
          ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul' le_rfl (by simpa using ENNReal.ofReal_le_ofReal fixedStaticInsertion_two_le_volume_constant)
      _ = _ := mul_comm _ _
  exact (hvol.trans_eq (mul_assoc _ _ _).symm).trans (mul_le_mul' hcoeff le_rfl)

structure FixedStaticInsertionProperties (C : ℕ → ℝ)
    {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ} {m : ℕ} {ε : ℝ}
    (w : CanonicalStaticInsertionWitness d A hA D m ε) : Prop where
  additional : StaticInsertionAdditionalProperties C w
  wide_embedding : IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
    (wideModelMap (inv_pos.mpr d.precision_pos))
  wide_local : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
    (wideModelMap (inv_pos.mpr d.precision_pos))
  wide_cap : ∀ x : FixedStaticInsertion.Cap, wideModelMap (inv_pos.mpr d.precision_pos)
    (FixedStaticInsertion.capPoint (inv_pos.mpr d.precision_pos) x) = w.data.capMap x
  wide_retained : ∀ q : FixedStaticInsertion.S2 × Ico (0 : ℝ) δ⁻¹,
    wideModelMap (inv_pos.mpr d.precision_pos) (FixedStaticInsertion.retainedPoint q) = w.data.retainedInclusion q
  cap_metric : ∀ (x : FixedStaticInsertion.Cap) (v : TangentSpace (𝓡∂ 3) x),
    (scaleMetric (metricScalarAt g x₀) d.scalar_pos w.data.outMetric).inner (w.data.capMap x)
      (mfderiv (𝓡∂ 3) (𝓡 3) w.data.capMap x v) (mfderiv (𝓡∂ 3) (𝓡 3) w.data.capMap x v) ≤
      2 * metric.inner x.val
        (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : FixedStaticInsertion.Cap → FixedStaticInsertion.E3) x v)
        (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : FixedStaticInsertion.Cap → FixedStaticInsertion.E3) x v)
  cap_volume : riemannianVolumeMeasure (𝓡 3) (InsertionQuotient (inv_pos.mpr d.precision_pos))
    w.data.outMetric (range w.data.capMap) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ) * (metricScalarAt g x₀) ^ (-3 / 2 : ℝ)) *
        riemannianVolumeMeasure (𝓡 3) FixedStaticInsertion.E3 metric {x | ‖x‖ ≤ transitionEnd}

theorem exists_fixed_static_insertion :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧ ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∃ δBase : ℝ, 0 < δBase ∧ δBase < 1 / 2 ∧
      ∃ δRequest : StaticRequest → ℝ, (∀ P, 0 < δRequest P ∧ δRequest P ≤ δBase) ∧
      ∀ (δ : ℝ), 0 < δ → δ ≤ δBase → ∀ (k : ℕ) (hk : 8 ≤ k),
        ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k),
        ∃ w : CanonicalStaticInsertionWitness (d.lowerOrder hk) A hA 1 4 1,
          FixedStaticInsertionProperties C w ∧
          ∀ P : StaticRequest, δ ≤ δRequest P → max 8 P.order ≤ k →
            P.IsSatisfied w.data.outMetric (metricScalarAt g x₀) d.scalar_pos
              (insertionBall δ⁻¹) (wideModelMap (inv_pos.mpr d.precision_pos))
              (wideModelMap_isLocalDiffeomorph (inv_pos.mpr d.precision_pos))
              (wideModelMap_isSmoothEmbedding (inv_pos.mpr d.precision_pos)).isEmbedding.injective
              w.data.tip := by
  classical
  obtain ⟨C, hC, A, hA, hsmall, hmod⟩ := exists_staticInsertion_with_additional_properties
  obtain ⟨δb, hδb, hbhalf, hb⟩ := hmod 1 (by norm_num) 4 1 (by norm_num)
  obtain ⟨δv, hδv, _, hv⟩ := fixedStaticInsertion_exists_wholeCap_metric_and_volume_bounds A hA
  choose δR hδR hRhalf hR using fun P : StaticRequest => exists_wideModel_request_threshold A hA P
  refine ⟨C, hC, A, hA, hsmall, min δb δv, lt_min hδb hδv,
    (min_le_left _ _).trans_lt hbhalf, fun P => min (min δb δv) (δR P),
    fun P => ⟨lt_min (lt_min hδb hδv) (hδR P), min_le_left _ _⟩, ?_⟩
  intro δ hδ hle k hk E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  obtain ⟨w, hw⟩ := hb δ hδ (hle.trans (min_le_left _ _)) g x₀ (d.lowerOrder hk)
  obtain ⟨hAB, hv⟩ := hv δ hδ (hle.trans (min_le_right _ _))
  have hbounds := hv k g x₀ d
  have hmetric : w.data.outMetric = d.oriented.positiveSideInsertionMetric hA hAB :=
    w.properties.outMetric_eq.trans
      (d.oriented.lowerOrder_positiveSideInsertionMetric hk hA w.properties.cut_fit)
  have hcapMap := w.properties.capMap_eq.trans w.properties.capInclusion_eq
  refine ⟨w, ?_, ?_⟩
  · refine
      { additional := hw
        wide_embedding := wideModelMap_isSmoothEmbedding _
        wide_local := wideModelMap_isLocalDiffeomorph _
        wide_cap := ?_
        wide_retained := ?_
        cap_metric := ?_
        cap_volume := ?_ }
    · intro x
      rw [hcapMap]
      exact wideModelMap_cap _ x
    · intro q
      rw [w.properties.retainedInclusion_eq]
      exact wideModelMap_retained _ q
    · intro x v
      rw [hcapMap, hmetric]
      exact hbounds.1 x v
    · simpa only [hmetric, hcapMap] using hbounds.2
  · intro P hleP hPk
    obtain ⟨_, _, hreq⟩ := hR P δ hδ (hleP.trans (min_le_right _ _))
    have h := hreq k ((le_max_right 8 P.order).trans hPk) g x₀ d
    have htip : w.data.tip = adjunctionCell (radialCapBoundary transitionEnd_pos)
        (retainedBoundary (inv_pos.mpr d.precision_pos)) capTip :=
      w.properties.tip_eq.trans (congrFun w.properties.capInclusion_eq capTip)
    rw [hmetric, htip]
    exact h
end DifferentialGeometry.RicciFlow.StandardCap
