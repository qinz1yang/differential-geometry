module

public import DifferentialGeometry.Geometry.Curvature.Closure
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FixedRegions
import all Mathlib.Algebra.EuclideanDomain.Basic
import all Mathlib.Algebra.EuclideanDomain.Field
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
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
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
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
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

open DifferentialGeometry.Geometry.Coordinates DifferentialGeometry.Geometry.Neck

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.RicciFlow.StandardCap
abbrev FixedRegionMargin.E3 := EuclideanSpace ℝ (Fin 3)

theorem metricRm04_round_region {x : FixedRegionMargin.E3} (hx : ‖x‖ < Surgery.Topology.standardCapShift) (u v : FixedRegionMargin.E3) :
    metricRm04StandardAt StandardCap.metric x u v v u = (1 / 2 : ℝ) *
      (StandardCap.metric.inner x u u * StandardCap.metric.inner x v v - StandardCap.metric.inner x u v ^ 2) := by
  by_cases hx0 : x = 0
  · subst x
    rw [StandardCap.metricRm04_zero, StandardCap.metric_inner_zero, StandardCap.metric_inner_zero, StandardCap.metric_inner_zero]
  · have hr := norm_pos_iff.mpr hx0
    have ha := (warpingFunction_pos hr).ne'
    have hrad := radialSectionalValue_round hx
    rw [radialSectionalValue_of_pos hr] at hrad
    have htang := tangentialSectionalValue_round hx
    rw [tangentialSectionalValue_of_pos hr] at htang
    have hdd : deriv (deriv warpingFunction) ‖x‖ = -(1 / 2 : ℝ) * warpingFunction ‖x‖ := by
      have h := (div_eq_iff ha).mp hrad
      linarith
    have hd : 1 - deriv warpingFunction ‖x‖ ^ 2 = (1 / 2 : ℝ) * warpingFunction ‖x‖ ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 ha)).mp htang
    have hnum := metricRm04StdAt_radialBilinearField_plane StandardCap.metric (metric_eventually_radial hx0)
      contDiff_warpingFunction hx0 ha u v
    have hgram := DifferentialGeometry.Geometry.Metric.radialBilinearField_gramDet warpingFunction hx0 u v
    rw [StandardCap.metric_inner_of_ne_zero hx0, StandardCap.metric_inner_of_ne_zero hx0, StandardCap.metric_inner_of_ne_zero hx0]
    rw [hgram]
    erw [hnum]
    rw [hdd, hd]
    ring

theorem sectionalCurvature_round_region {x : FixedRegionMargin.E3} (hx : ‖x‖ < Surgery.Topology.standardCapShift) (u v : FixedRegionMargin.E3)
    (hplane : StandardCap.metric.inner x u u * StandardCap.metric.inner x v v - StandardCap.metric.inner x u v ^ 2 ≠ 0) :
    sectionalCurvature StandardCap.metric x u v = 1 / 2 := by
  exact (sectionalCurvature_eq_metricRm04StandardAt_div StandardCap.metric x u v).trans
    ((congrArg (fun t : ℝ => t /
      (StandardCap.metric.inner x u u * StandardCap.metric.inner x v v - StandardCap.metric.inner x u v ^ 2))
      (metricRm04_round_region hx u v)).trans (mul_div_cancel_right₀ _ hplane))

theorem fixed_positive_region_uniform_margin (A : ℝ) :
    ∀ x ∈ positiveRegion A, ∀ u v : TangentSpace (𝓡 3) x,
      StandardCap.metric.inner x u u * StandardCap.metric.inner x v v - StandardCap.metric.inner x u v ^ 2 ≠ 0 →
        sectionalCurvature StandardCap.metric x u v = 1 / 2 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hhalf : (1 / 2 : ℝ) ≤ Surgery.Topology.standardCapShift := by
    unfold Surgery.Topology.standardCapShift
    have hratio : 1 ≤ Real.pi / Real.sqrt 2 := (le_div_iff₀ hs).mpr (by linarith [Real.two_le_pi])
    linarith
  have hd : deepRadius A < 1 := (fixed_radii_bounds A).2.2.1.trans_le (min_le_left _ _)
  have hp : positiveRadius A < 1 / 2 := by
    unfold positiveRadius
    exact (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr hd
  intro x hx u v hplane
  exact sectionalCurvature_round_region ((hx.trans_lt hp).trans_le hhalf) u v hplane

local instance FixedRegionMargin.quotientChartedSpace {B : ℝ} {hB : 0 < B} :
    ChartedSpace FixedRegionMargin.E3 (InsertionQuotient hB) := radialCapAttachmentChartedSpace transitionEnd_pos hB
local instance FixedRegionMargin.quotientIsManifold {B : ℝ} {hB : 0 < B} :
    IsManifold (𝓡 3) ∞ (InsertionQuotient hB) := radialCapAttachment_isManifold transitionEnd_pos hB

private local instance (O : Opens FixedRegionMargin.E3) : SigmaCompactSpace O :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 3) O.isOpen)

private theorem insertedMetric_Rm_inner {A B η : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (hη : 0 < η) (h : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (x : insertionBall B) (hx : ‖x.val‖ < conformalRadius (-7 * A / 4))
    (u v w z : TangentSpace (𝓡 3) x) :
    metricRm04StandardAt (insertedMetric hA hAB hη h) x u v w z =
      η * metricRm04StandardAt StandardCap.metric x.val u v w z := by
  let U : Opens (insertionBall B) :=
    ⟨{y | ‖y.val‖ < conformalRadius (-7 * A / 4)},
      isOpen_lt continuous_subtype_val.norm continuous_const⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 3) U.isOpen)
  have heq : ∀ y : insertionBall B, y ∈ U → ∀ a b : TangentSpace (𝓡 3) y,
      (insertedMetric hA hAB hη h).inner y a b =
        (scaleMetric η hη (StandardCap.metric.restrictOpen (insertionBall B))).inner y a b := by
    intro y hy a b
    rw [scaleMetric_inner, SmoothRiemannianMetric.restrictOpen_inner]
    exact insertedMetric_inner_of_inner hA hAB hη h y hy a b
  have hc := DifferentialGeometry.Geometry.Curvature.metricRm04StdAt_eq_of_eqOn_closure
    (insertedMetric hA hAB hη h) (scaleMetric η hη (StandardCap.metric.restrictOpen (insertionBall B)))
    U heq x (subset_closure hx) u v w z
  rw [DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale, metricRm04StandardAt_restrictOpen, mfderiv_subtype_val] at hc
  exact hc

theorem normalizedDatum_positiveSideInsertionMetric_fixed_positive_sectional
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
    (d : DifferentialGeometry.Geometry.Neck.normalizedDatum g x₀ δ k) {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹)
    (x : {x : FixedRegionMargin.E3 // ‖x‖ ≤ transitionEnd}) (hx : x.val ∈ positiveRegion A) :
    let p := adjunctionCell (radialCapBoundary transitionEnd_pos)
      (retainedBoundary (inv_pos.mpr d.precision_pos)) x
    let out := d.positiveSideInsertionMetric hA hAB
    ∀ u v : TangentSpace (𝓡 3) p,
      out.inner p u u * out.inner p v v - out.inner p u v ^ 2 ≠ 0 →
        sectionalCurvature out p u v = metricScalarAt g x₀ / (2 * (1 - Real.sqrt δ)) := by
  let p := adjunctionCell (radialCapBoundary transitionEnd_pos)
    (retainedBoundary (inv_pos.mpr d.precision_pos)) x
  let out := d.positiveSideInsertionMetric hA hAB
  let e := radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos)
  let D := mfderiv (𝓡 3) (𝓡 3) e p
  let η := 1 - Real.sqrt δ
  let Q := metricScalarAt g x₀
  let c := Q⁻¹ * η
  have hη : 0 < η := d.controlledMetric_cylinder_lower.1
  have hQ : 0 < Q := d.scalar_pos
  have hpoint : (e p : FixedRegionMargin.E3) = x.val := rfl
  have hinner : ‖(e p : FixedRegionMargin.E3)‖ < conformalRadius (-7 * A / 4) := by
    rw [hpoint]
    exact (hx.trans_lt (fixed_radii_bounds A).2.1).trans (fixed_radii_bounds A).2.2.2
  have hm (a b : TangentSpace (𝓡 3) p) :
      out.inner p a b = c * StandardCap.metric.inner x.val (D a) (D b) := by
    change (scaleMetric Q⁻¹ (inv_pos.mpr hQ)
      (insertedQuotientMetric hA hAB hη d.controlledMetric)).inner p a b = _
    rw [scaleMetric_inner, insertedQuotientMetric_inner]
    have h := insertedMetric_inner_of_inner hA hAB hη d.controlledMetric (e p) hinner (D a) (D b)
    change Q⁻¹ * (insertedMetric hA hAB hη d.controlledMetric).inner (e p) (D a) (D b) = _
    rw [h]
    change Q⁻¹ * (η * StandardCap.metric.inner x.val (D a) (D b)) = c * StandardCap.metric.inner x.val (D a) (D b)
    ring
  dsimp only
  intro u v hplane
  let G := StandardCap.metric.inner x.val (D u) (D u) * StandardCap.metric.inner x.val (D v) (D v) -
    StandardCap.metric.inner x.val (D u) (D v) ^ 2
  have hgram : out.inner p u u * out.inner p v v - out.inner p u v ^ 2 = c ^ 2 * G := by
    rw [hm, hm, hm]
    dsimp only [G]
    ring
  have hG : G ≠ 0 := by
    intro h
    apply hplane
    change out.inner p u u * out.inner p v v - out.inner p u v ^ 2 = 0
    rw [hgram, h, mul_zero]
  have hs := fixed_positive_region_uniform_margin A x.val hx (D u) (D v) hG
  have hsrc : metricRm04StandardAt StandardCap.metric x.val (D u) (D v) (D v) (D u) = (1 / 2 : ℝ) * G :=
    (div_eq_iff hG).mp ((sectionalCurvature_eq_metricRm04StandardAt_div StandardCap.metric x.val (D u) (D v)).symm.trans hs)
  have hn : metricRm04StandardAt out p u v v u =
      c * metricRm04StandardAt StandardCap.metric x.val (D u) (D v) (D v) (D u) := by
    have hscale := DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale Q⁻¹ (inv_pos.mpr hQ)
      (insertedQuotientMetric hA hAB hη d.controlledMetric) p u v v u
    have hp := metricRm04Standard_pullback (insertedMetric hA hAB hη d.controlledMetric) e p u v v u
    have hb := insertedMetric_Rm_inner hA hAB hη d.controlledMetric (e p) hinner (D u) (D v) (D v) (D u)
    have hr : metricRm04StandardAt (insertedQuotientMetric hA hAB hη d.controlledMetric) p u v v u =
        η * metricRm04StandardAt StandardCap.metric x.val (D u) (D v) (D v) (D u) := hp.trans hb
    exact hscale.trans ((congrArg (fun t : ℝ => Q⁻¹ * t) hr).trans (by dsimp only [c]; ring))
  change sectionalCurvature out p u v = Q / (2 * η)
  rw [sectionalCurvature_eq_metricRm04StandardAt_div, hn, hsrc, hgram]
  dsimp only [c]
  field_simp [hG, hQ.ne', hη.ne']

end DifferentialGeometry.RicciFlow.StandardCap
