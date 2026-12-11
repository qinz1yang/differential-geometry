module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.NormalizedInsertion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs
public import DifferentialGeometry.Geometry.Neck.StandardCap.InsertionVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.QuotientCollapse
public import DifferentialGeometry.Geometry.Measure.PullbackOpen
public import DifferentialGeometry.Topology.Attachment.Defs
public import DifferentialGeometry.Geometry.Metric.DerivativeENorm
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs
import all DifferentialGeometry.Geometry.Neck.StandardCap.InsertionVolume
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.QuotientCollapse
import all DifferentialGeometry.Geometry.Measure.PullbackOpen
import all DifferentialGeometry.Topology.Attachment.Defs
import all DifferentialGeometry.Geometry.Metric.DerivativeENorm
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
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
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

open Set TopologicalSpace MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.Geometry.Neck.StandardCap
open scoped Manifold ContDiff ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3 := EuclideanSpace ℝ (Fin 3)

local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.instMeasurableSpaceE3 : MeasurableSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3 := borel DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.instBorelSpaceE3 : BorelSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3 := ⟨rfl⟩
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.instChartedSpaceInsertionQuotient {B : ℝ} {hB : 0 < B} : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3 (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.instIsManifoldInsertionQuotient {B : ℝ} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB

local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.instMeasurableSpaceInsertionQuotient {B : ℝ} {hB : 0 < B} : MeasurableSpace (InsertionQuotient hB) :=
  borel (InsertionQuotient hB)
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.instBorelSpaceInsertionQuotient {B : ℝ} {hB : 0 < B} : BorelSpace (InsertionQuotient hB) := ⟨rfl⟩

private theorem cap_volume_coefficient_le {Q Qloc : ℝ}
    (hQ : 0 < Q) (hlocal : Q / 2 ≤ Qloc) :
    2 * Qloc ^ (-3 / 2 : ℝ) ≤ 8 * Q ^ (-3 / 2 : ℝ) := by
  have hpower : Qloc ^ (-3 / 2 : ℝ) ≤ (Q / 2) ^ (-3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (half_pos hQ) hlocal (by norm_num)
  have hinv : ((2 : ℝ) ^ (-3 / 2 : ℝ))⁻¹ = (2 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
  have hscale : (Q / 2) ^ (-3 / 2 : ℝ) =
      Q ^ (-3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow hQ.le (by norm_num), div_eq_mul_inv, hinv]
  have htwo : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    calc
      _ ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  rw [hscale] at hpower
  calc
    _ ≤ 2 * (Q ^ (-3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hpower (by norm_num)
    _ ≤ 2 * (Q ^ (-3 / 2 : ℝ) * 4) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htwo (Real.rpow_nonneg hQ.le _)) (by norm_num)
    _ = _ := by ring

private abbrev VolumeCap := {x : DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3 // ‖x‖ ≤ transitionEnd}

private theorem staticWitnessVolume_original_cap_range {B : ℝ} (hB : 0 < B) :
    range (DifferentialGeometry.Topology.adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB)) =
      (radialCapAttachmentDiffeomorph transitionEnd_pos hB) ⁻¹'
        {x : insertionBall B | ‖(x : DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3)‖ ≤ transitionEnd} := by
  let D : InsertionQuotient hB ≃ₘ⟮𝓡 3, 𝓡 3⟯ insertionBall B :=
    radialCapAttachmentDiffeomorph transitionEnd_pos hB
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    change ‖(D (DifferentialGeometry.Topology.adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB) x) : DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3)‖ ≤ transitionEnd
    rw [show (D (DifferentialGeometry.Topology.adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB) x) : DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3) = x.val from
      radialCapAttachmentHomeomorph_cap transitionEnd_pos hB x]
    exact x.property
  · intro hp
    let x : VolumeCap := ⟨(D p).val, hp⟩
    refine ⟨x, D.injective ?_⟩
    apply Subtype.ext
    exact radialCapAttachmentHomeomorph_cap transitionEnd_pos hB x

private theorem staticWitnessVolume_precision_for_input_error (A : ℝ) (hA : 0 < A) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      2 * A < δ⁻¹ ∧ 1 < δ⁻¹ ∧ δ + Real.sqrt δ < ε := by
  have hc : Continuous (fun δ : ℝ => δ + Real.sqrt δ) := by fun_prop
  have he : ∀ᶠ δ : ℝ in nhds 0, δ + Real.sqrt δ < ε :=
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

section StaticWitnessVolumeGeometry
private local instance (U : Opens DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3) : MeasurableSpace U := borel U
private local instance (U : Opens DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3) : BorelSpace U := ⟨rfl⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

private theorem staticWitnessVolume_quotient_cap_volume_eq (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    riemannianVolumeMeasure (𝓡 3) (InsertionQuotient (inv_pos.mpr d.precision_pos))
      (d.positiveSideInsertionMetric hA hAB)
      (range (DifferentialGeometry.Topology.adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary (inv_pos.mpr d.precision_pos)))) =
    riemannianVolumeMeasure (𝓡 3) (insertionBall δ⁻¹) (d.positiveSideCollapseMetric hA hAB)
      {x | ‖(x : DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3)‖ ≤ transitionEnd} := by
  rw [staticWitnessVolume_original_cap_range, d.positiveSideInsertionMetric_eq_pullback_collapseMetric hA hAB]
  exact DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_pullbackOpen_preimage (d.positiveSideCollapseMetric hA hAB)
    (radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos))
    ((isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).measurableSet)
end StaticWitnessVolumeGeometry

private theorem staticWitnessVolume_exists_normalizedDatum_cap_volume_bound (A : ℝ) (hA : 0 < A) :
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
            (range (DifferentialGeometry.Topology.adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB))) ≤
            ENNReal.ofReal (Real.sqrt ((metricScalarAt g x₀)⁻¹)) ^ 3 *
              (2 * riemannianVolumeMeasure (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3 DifferentialGeometry.Geometry.Neck.metric {x | ‖x‖ ≤ transitionEnd}) := by
  obtain ⟨ε, hε, hvolume⟩ := exists_insertedMetric_scaled_cap_volume_bound A hA
  obtain ⟨δ₀, hδ₀, hhalf, hprecision⟩ := staticWitnessVolume_precision_for_input_error A hA ε hε
  refine ⟨δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hδle
  obtain ⟨hAB, hB, hsmall⟩ := hprecision δ hδ hδle
  refine ⟨hAB, ?_⟩
  intro k E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  dsimp only
  have hin : DifferentialGeometry.Geometry.Metric.metricDerivENormSupOn
      {q : openCylinder δ⁻¹ | q.val.2 ∈ Icc (-2 * A) 0} 0 d.controlledMetric
      ((DifferentialGeometry.Geometry.Metric.roundCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3) (n := 2)).restrictOpen (openCylinder δ⁻¹))
      ((DifferentialGeometry.Geometry.Metric.roundCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3) (n := 2)).restrictOpen (openCylinder δ⁻¹)) < ENNReal.ofReal δ :=
    (DifferentialGeometry.Geometry.Metric.metricDerivENormSupOn_mono (subset_univ _) (Nat.zero_le k) _ _ _).trans_lt d.controlledMetric_error_lt
  have hsum := ENNReal.add_lt_add_right (a := ENNReal.ofReal (Real.sqrt δ)) ENNReal.ofReal_ne_top hin
  rw [← ENNReal.ofReal_add hδ.le (Real.sqrt_nonneg _)] at hsum
  have herr := hsum.trans ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hsmall)
  have habs : |1 - Real.sqrt δ - 1| = Real.sqrt δ := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hv := hvolume δ⁻¹ hAB hB (1 - Real.sqrt δ) d.controlledMetric_cylinder_lower.1 d.controlledMetric
    (by simpa only [habs] using herr) (metricScalarAt g x₀) d.scalar_pos
  rw [staticWitnessVolume_quotient_cap_volume_eq d hA hAB]
  exact hv

private theorem staticWitnessVolume_ofReal_sqrt_inv_pow_three_eq_ofReal_rpow_neg_three_halves (Q : ℝ) (hQ : 0 < Q) :
    ENNReal.ofReal (Real.sqrt Q⁻¹) ^ 3 = ENNReal.ofReal (Q ^ (-3 / 2 : ℝ)) := by
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 3]
  congr 1
  calc
    (Real.sqrt Q⁻¹) ^ 3 = (Q⁻¹ ^ (1 / 2 : ℝ)) ^ (3 : ℕ) := by rw [Real.sqrt_eq_rpow]
    _ = Q⁻¹ ^ ((1 / 2 : ℝ) * 3) := (Real.rpow_mul_natCast (inv_nonneg.mpr hQ.le) _ 3).symm
    _ = Q ^ (-((1 / 2 : ℝ) * 3)) := (Real.rpow_neg_eq_inv_rpow Q _).symm
    _ = Q ^ (-3 / 2 : ℝ) := by congr 1; ring

theorem exists_canonicalStaticInsertionWitness_cap_volume_bound (A : ℝ) (hA : 0 < A) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ k : ℕ, ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
      ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k)
        (D : ℝ) (m : ℕ) (ε : ℝ) (w : CanonicalStaticInsertionWitness d A hA D m ε),
        riemannianVolumeMeasure (𝓡 3) (InsertionQuotient (inv_pos.mpr d.precision_pos))
          w.data.outMetric (range w.data.capMap) ≤
          ENNReal.ofReal (2 * (metricScalarAt g x₀) ^ (-3 / 2 : ℝ)) *
            riemannianVolumeMeasure (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3 DifferentialGeometry.Geometry.Neck.metric {x | ‖x‖ ≤ transitionEnd} := by
  obtain ⟨δ₀, hδ₀, hhalf, hvolume⟩ :=
    staticWitnessVolume_exists_normalizedDatum_cap_volume_bound A hA
  refine ⟨δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hle k E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d D m ε w
  obtain ⟨hAB, hv⟩ := hvolume δ hδ hle
  have hvol := hv k g x₀ d.oriented
  rw [staticWitnessVolume_ofReal_sqrt_inv_pow_three_eq_ofReal_rpow_neg_three_halves _ d.scalar_pos] at hvol
  rw [w.properties.outMetric_eq, w.properties.capMap_eq, w.properties.capInclusion_eq]
  have hfactor :
      ENNReal.ofReal ((metricScalarAt g x₀) ^ (-3 / 2 : ℝ)) *
          (2 * riemannianVolumeMeasure (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3 DifferentialGeometry.Geometry.Neck.metric {x | ‖x‖ ≤ transitionEnd}) =
        ENNReal.ofReal (2 * (metricScalarAt g x₀) ^ (-3 / 2 : ℝ)) *
          riemannianVolumeMeasure (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3 DifferentialGeometry.Geometry.Neck.metric {x | ‖x‖ ≤ transitionEnd} := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    rw [← mul_assoc, mul_comm _ (2 : ℝ≥0∞)]
  exact hvol.trans_eq hfactor

theorem exists_canonicalStaticInsertionWitness_cap_volume_bound_of_scalar_lower
    (A : ℝ) (hA : 0 < A) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ k : ℕ, ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
      ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k)
        (D : ℝ) (m : ℕ) (ε : ℝ) (w : CanonicalStaticInsertionWitness d A hA D m ε)
        (Q : ℝ), 0 < Q → Q / 2 ≤ metricScalarAt g x₀ →
        riemannianVolumeMeasure (𝓡 3) (InsertionQuotient (inv_pos.mpr d.precision_pos))
          w.data.outMetric (range w.data.capMap) ≤
          ENNReal.ofReal (8 * Q ^ (-3 / 2 : ℝ)) *
            riemannianVolumeMeasure (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessVolume.E3 DifferentialGeometry.Geometry.Neck.metric {x | ‖x‖ ≤ transitionEnd} := by
  obtain ⟨δ₀, hδ₀, hhalf, hvolume⟩ :=
    exists_canonicalStaticInsertionWitness_cap_volume_bound A hA
  refine ⟨δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hle k E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d D m ε w Q hQ hlocal
  exact (hvolume δ hδ hle k g x₀ d D m ε w).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (cap_volume_coefficient_le hQ hlocal)) le_rfl)

end DifferentialGeometry.RicciFlow.Surgery.StandardCap
