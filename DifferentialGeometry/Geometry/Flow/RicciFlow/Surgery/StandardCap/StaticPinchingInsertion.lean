module

public import DifferentialGeometry.Geometry.Curvature.Closure
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.ModelWindow
public import DifferentialGeometry.Geometry.Curvature.HamiltonIveyRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticThresholds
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
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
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
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.NormalizedInsertion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.NormalizedInsertionOrder
public import DifferentialGeometry.Geometry.Neck.StandardCap.InsertionVolume
public import DifferentialGeometry.Geometry.Neck.StandardCap.NormalizedInsertionNorm
public import DifferentialGeometry.Geometry.Measure.PullbackOpen
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.WideStaticRequests
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section

section
open DifferentialGeometry.Geometry.Coordinates DifferentialGeometry.Geometry.Neck

open Set Bundle Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap
abbrev StaticPinchingInsertion.FixedRegionMargin.E3 := EuclideanSpace ℝ (Fin 3)

theorem metricRm04_round_region {x : StaticPinchingInsertion.FixedRegionMargin.E3} (hx : ‖x‖ < ThreeManifold.EventData.standardCapShift) (u v : StaticPinchingInsertion.FixedRegionMargin.E3) :
    metricRm04StandardAt Neck.metric x u v v u = (1 / 2 : ℝ) *
      (Neck.metric.inner x u u * Neck.metric.inner x v v - Neck.metric.inner x u v ^ 2) := by
  by_cases hx0 : x = 0
  · subst x
    rw [Neck.metricRm04_zero, Neck.metric_inner_zero, Neck.metric_inner_zero, Neck.metric_inner_zero]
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
    have hnum := DifferentialGeometry.Geometry.Metric.metricRm04StdAt_radialBilinearField_plane Neck.metric (metric_eventually_radial hx0)
      contDiff_warpingFunction hx0 ha u v
    have hgram := DifferentialGeometry.Geometry.Metric.radialBilinearField_gramDet warpingFunction hx0 u v
    rw [Neck.metric_inner_of_ne_zero hx0, Neck.metric_inner_of_ne_zero hx0, Neck.metric_inner_of_ne_zero hx0]
    rw [hgram]
    erw [hnum]
    rw [hdd, hd]
    ring

theorem sectionalCurvature_round_region {x : StaticPinchingInsertion.FixedRegionMargin.E3} (hx : ‖x‖ < ThreeManifold.EventData.standardCapShift) (u v : StaticPinchingInsertion.FixedRegionMargin.E3)
    (hplane : Neck.metric.inner x u u * Neck.metric.inner x v v - Neck.metric.inner x u v ^ 2 ≠ 0) :
    sectionalCurvature Neck.metric x u v = 1 / 2 := by
  exact (Riemann.sectionalCurvature_eq_metricRm04StandardAt_div Neck.metric x u v).trans
    ((congrArg (fun t : ℝ => t /
      (Neck.metric.inner x u u * Neck.metric.inner x v v - Neck.metric.inner x u v ^ 2))
      (metricRm04_round_region hx u v)).trans (mul_div_cancel_right₀ _ hplane))

theorem fixed_positive_region_uniform_margin (A : ℝ) :
    ∀ x ∈ RicciFlow.Surgery.StandardCap.positiveRegion A, ∀ u v : TangentSpace (𝓡 3) x,
      Neck.metric.inner x u u * Neck.metric.inner x v v - Neck.metric.inner x u v ^ 2 ≠ 0 →
        sectionalCurvature Neck.metric x u v = 1 / 2 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hhalf : (1 / 2 : ℝ) ≤ ThreeManifold.EventData.standardCapShift := by
    unfold ThreeManifold.EventData.standardCapShift
    have hratio : 1 ≤ Real.pi / Real.sqrt 2 := (le_div_iff₀ hs).mpr (by linarith [Real.two_le_pi])
    linarith
  have hd : RicciFlow.Surgery.StandardCap.deepRadius A < 1 := (RicciFlow.Surgery.StandardCap.fixed_radii_bounds A).2.2.1.trans_le (min_le_left _ _)
  have hp : RicciFlow.Surgery.StandardCap.positiveRadius A < 1 / 2 := by
    unfold RicciFlow.Surgery.StandardCap.positiveRadius
    exact (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr hd
  intro x hx u v hplane
  exact sectionalCurvature_round_region ((hx.trans_lt hp).trans_le hhalf) u v hplane

local instance StaticPinchingInsertion.FixedRegionMargin.quotientChartedSpace {B : ℝ} {hB : 0 < B} :
    ChartedSpace FixedRegionMargin.E3 (RicciFlow.Surgery.StandardCap.InsertionQuotient hB) := radialCapAttachmentChartedSpace transitionEnd_pos hB
local instance StaticPinchingInsertion.FixedRegionMargin.quotientIsManifold {B : ℝ} {hB : 0 < B} :
    IsManifold (𝓡 3) ∞ (RicciFlow.Surgery.StandardCap.InsertionQuotient hB) := radialCapAttachment_isManifold transitionEnd_pos hB

private local instance (O : Opens StaticPinchingInsertion.FixedRegionMargin.E3) : SigmaCompactSpace O :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3) O.isOpen)

private theorem insertedMetric_Rm_inner {A B η : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (hη : 0 < η) (h : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (x : insertionBall B) (hx : ‖x.val‖ < conformalRadius (-7 * A / 4))
    (u v w z : TangentSpace (𝓡 3) x) :
    metricRm04StandardAt (insertedMetric hA hAB hη h) x u v w z =
      η * metricRm04StandardAt Neck.metric x.val u v w z := by
  let U : Opens (insertionBall B) :=
    ⟨{y | ‖y.val‖ < conformalRadius (-7 * A / 4)},
      isOpen_lt continuous_subtype_val.norm continuous_const⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3) U.isOpen)
  have heq : ∀ y : insertionBall B, y ∈ U → ∀ a b : TangentSpace (𝓡 3) y,
      (insertedMetric hA hAB hη h).inner y a b =
        (scaleMetric η hη (Neck.metric.restrictOpen (insertionBall B))).inner y a b := by
    intro y hy a b
    rw [scaleMetric_inner, SmoothRiemannianMetric.restrictOpen_inner]
    exact insertedMetric_inner_of_inner hA hAB hη h y hy a b
  have hc := DifferentialGeometry.Geometry.Curvature.metricRm04StdAt_eq_of_eqOn_closure
    (insertedMetric hA hAB hη h) (scaleMetric η hη (Neck.metric.restrictOpen (insertionBall B)))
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
    (x : {x : StaticPinchingInsertion.FixedRegionMargin.E3 // ‖x‖ ≤ transitionEnd}) (hx : x.val ∈ RicciFlow.Surgery.StandardCap.positiveRegion A) :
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
  have hpoint : (e p : StaticPinchingInsertion.FixedRegionMargin.E3) = x.val := rfl
  have hinner : ‖(e p : StaticPinchingInsertion.FixedRegionMargin.E3)‖ < conformalRadius (-7 * A / 4) := by
    rw [hpoint]
    exact (hx.trans_lt (RicciFlow.Surgery.StandardCap.fixed_radii_bounds A).2.1).trans (RicciFlow.Surgery.StandardCap.fixed_radii_bounds A).2.2.2
  have hm (a b : TangentSpace (𝓡 3) p) :
      out.inner p a b = c * Neck.metric.inner x.val (D a) (D b) := by
    change (scaleMetric Q⁻¹ (inv_pos.mpr hQ)
      (RicciFlow.Surgery.StandardCap.insertedQuotientMetric hA hAB hη d.controlledMetric)).inner p a b = _
    rw [scaleMetric_inner, RicciFlow.Surgery.StandardCap.insertedQuotientMetric_inner]
    have h := insertedMetric_inner_of_inner hA hAB hη d.controlledMetric (e p) hinner (D a) (D b)
    change Q⁻¹ * (insertedMetric hA hAB hη d.controlledMetric).inner (e p) (D a) (D b) = _
    rw [h]
    change Q⁻¹ * (η * Neck.metric.inner x.val (D a) (D b)) = c * Neck.metric.inner x.val (D a) (D b)
    ring
  dsimp only
  intro u v hplane
  let G := Neck.metric.inner x.val (D u) (D u) * Neck.metric.inner x.val (D v) (D v) -
    Neck.metric.inner x.val (D u) (D v) ^ 2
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
  have hsrc : metricRm04StandardAt Neck.metric x.val (D u) (D v) (D v) (D u) = (1 / 2 : ℝ) * G :=
    (div_eq_iff hG).mp ((Riemann.sectionalCurvature_eq_metricRm04StandardAt_div Neck.metric x.val (D u) (D v)).symm.trans hs)
  have hn : metricRm04StandardAt out p u v v u =
      c * metricRm04StandardAt Neck.metric x.val (D u) (D v) (D v) (D u) := by
    have hscale := DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale Q⁻¹ (inv_pos.mpr hQ)
      (RicciFlow.Surgery.StandardCap.insertedQuotientMetric hA hAB hη d.controlledMetric) p u v v u
    have hp := metricRm04Standard_pullback (insertedMetric hA hAB hη d.controlledMetric) e p u v v u
    have hb := insertedMetric_Rm_inner hA hAB hη d.controlledMetric (e p) hinner (D u) (D v) (D v) (D u)
    have hr : metricRm04StandardAt (RicciFlow.Surgery.StandardCap.insertedQuotientMetric hA hAB hη d.controlledMetric) p u v v u =
        η * metricRm04StandardAt Neck.metric x.val (D u) (D v) (D v) (D u) := hp.trans hb
    exact hscale.trans ((congrArg (fun t : ℝ => Q⁻¹ * t) hr).trans (by dsimp only [c]; ring))
  change sectionalCurvature out p u v = Q / (2 * η)
  rw [Riemann.sectionalCurvature_eq_metricRm04StandardAt_div, hn, hsrc, hgram]
  dsimp only [c]
  field_simp [hG, hQ.ne', hη.ne']

end DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap
end

section
open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap
abbrev StaticPinchingInsertion.E3 := EuclideanSpace ℝ (Fin 3)
abbrev StaticPinchingInsertion.Cap := {x : StaticPinchingInsertion.E3 // ‖x‖ ≤ transitionEnd}
local instance StaticPinchingInsertion.instChartedSpaceEuclideanHalfSpaceOfNatNatCap : ChartedSpace (EuclideanHalfSpace 3) StaticPinchingInsertion.Cap := closedBallChartedSpace transitionEnd_pos
private local instance : IsManifold (𝓡∂ 3) ∞ StaticPinchingInsertion.Cap := closedBall_isManifold transitionEnd_pos
local instance StaticPinchingInsertion.quotientChartedSpace {B : ℝ} {hB : 0 < B} :
    ChartedSpace StaticPinchingInsertion.E3 (RicciFlow.Surgery.StandardCap.InsertionQuotient hB) := radialCapAttachmentChartedSpace transitionEnd_pos hB
local instance StaticPinchingInsertion.quotientIsManifold {B : ℝ} {hB : 0 < B} :
    IsManifold (𝓡 3) ∞ (RicciFlow.Surgery.StandardCap.InsertionQuotient hB) := radialCapAttachment_isManifold transitionEnd_pos hB

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

structure StaticInsertionAdditionalProperties (C : ℕ → ℝ)
    {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ} {m : ℕ} {ε : ℝ}
    (w : RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ε) : Prop where
  deep_metric : ∀ (x : StaticPinchingInsertion.Cap), x.val ∈ RicciFlow.Surgery.StandardCap.deepRegion A → ∀ v u : TangentSpace (𝓡∂ 3) x,
    (scaleMetric (metricScalarAt g x₀) d.scalar_pos w.data.outMetric).inner (w.data.capMap x)
      (mfderiv (𝓡∂ 3) (𝓡 3) w.data.capMap x v) (mfderiv (𝓡∂ 3) (𝓡 3) w.data.capMap x u) =
    (1 - Real.sqrt δ) * Neck.metric.inner x.val
      (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : StaticPinchingInsertion.Cap → StaticPinchingInsertion.E3) x v)
      (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : StaticPinchingInsertion.Cap → StaticPinchingInsertion.E3) x u)
  positive_region : ∀ (x : StaticPinchingInsertion.Cap), x.val ∈ RicciFlow.Surgery.StandardCap.positiveRegion A →
    ∀ u v : TangentSpace (𝓡 3) (w.data.capMap x),
      w.data.outMetric.inner (w.data.capMap x) u u * w.data.outMetric.inner (w.data.capMap x) v v -
        w.data.outMetric.inner (w.data.capMap x) u v ^ 2 ≠ 0 →
      0 < sectionalCurvature w.data.outMetric (w.data.capMap x) u v
  hamiltonIvey : ∀ a : ℝ, 0 < a →
    (∀ q : openCylinder δ⁻¹,
      (metricScalarAt g (d.controlledMap q),
        2 * leastCurvatureOperatorEigenvalueAt g (d.controlledMap q)
          (metricAlgebraicCurvatureTensorAt g (d.controlledMap q))) ∈ fixedHamiltonIveyRegion a) →
    ∀ x, (metricScalarAt w.data.outMetric x,
      2 * leastCurvatureOperatorEigenvalueAt w.data.outMetric x
        (metricAlgebraicCurvatureTensorAt w.data.outMetric x)) ∈ fixedHamiltonIveyRegion a
  scalar_floor : ∀ L₀ : ℝ, L₀ ≤ 0 →
    (∀ q : openCylinder δ⁻¹, L₀ ≤ metricScalarAt g (d.controlledMap q)) →
    ∀ x, L₀ ≤ metricScalarAt w.data.outMetric x
  scalar_positive : ∀ x, 0 < metricScalarAt w.data.outMetric x
  cap_derivatives : ∀ x ∈ range w.data.capMap, ∀ j ≤ m,
    Real.sqrt (normSq0S w.data.outMetric x (4 + j) (iterCov w.data.outMetric 4 (metricRm04 w.data.outMetric) j x)) ≤
      C j * (metricScalarAt g x₀) ^ (1 + (j : ℝ) / 2)
  cap_scalar : ∀ x ∈ range w.data.capMap,
    0 < metricScalarAt w.data.outMetric x ∧ metricScalarAt w.data.outMetric x ≤ C 0 * metricScalarAt g x₀

theorem exists_staticInsertion_with_additional_properties :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧ ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ (m + 4)),
          ∃ w : RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ε,
            StaticInsertionAdditionalProperties C w := by
  obtain ⟨C, hC, A, hA, hsmall, hmod⟩ := StaticThresholds.exists_uniform_positiveCoordinate_static_estimates
  refine ⟨C, hC, A, hA, hsmall, ?_⟩
  intro D hD m ε hε
  obtain ⟨δ₀, hδ₀, hhalf, hb⟩ := hmod D hD m ε hε
  refine ⟨δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hle
  obtain ⟨hAB, hfit, htip, hbound⟩ := hb δ hδ hle
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  obtain ⟨hclose, hR, hHI, hder⟩ := hbound g x₀ d.oriented
  let w := RicciFlow.Surgery.StandardCap.canonicalStaticInsertionWitness d A hA D hD m ε hAB hfit htip hclose
  refine ⟨w, ?_⟩
  refine
    { deep_metric := RicciFlow.Surgery.StandardCap.normalizedDatum_positiveSideInsertionMetric_fixed_deep d.oriented hA hAB
      positive_region := ?_
      hamiltonIvey := ?_
      scalar_floor := fun L₀ hL₀ _ x => hL₀.trans (hR x).le
      scalar_positive := hR
      cap_derivatives := fun x hx => (hder x hx).1
      cap_scalar := fun x hx => ⟨hR x, (le_abs_self _).trans (hder x hx).2⟩ }
  · intro x hx u v hplane
    have he := normalizedDatum_positiveSideInsertionMetric_fixed_positive_sectional d.oriented hA hAB x hx u v hplane
    exact (div_pos d.scalar_pos
      (mul_pos (by norm_num) d.oriented.controlledMetric_cylinder_lower.1)).trans_eq he.symm
  · intro a ha hin
    apply hHI a ha
    intro q
    have he := d.oriented_controlledMap q
    rw [he]
    exact hin _
end DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap
end

section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian MeasureTheory
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Neck.StandardCap
open scoped Manifold ContDiff Topology ENNReal
open scoped EuclideanSpace
namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap
abbrev StaticPinchingInsertion.FixedStaticInsertion.E3 := EuclideanSpace ℝ (Fin 3)
abbrev StaticPinchingInsertion.FixedStaticInsertion.Cap := {x : FixedStaticInsertion.E3 // ‖x‖ ≤ transitionEnd}
local instance StaticPinchingInsertion.FixedStaticInsertion.instChartedSpaceEuclideanHalfSpaceOfNatNatCap : ChartedSpace (EuclideanHalfSpace 3) FixedStaticInsertion.Cap := closedBallChartedSpace transitionEnd_pos
local instance StaticPinchingInsertion.FixedStaticInsertion.instIsManifoldCap : IsManifold (𝓡∂ 3) ∞ FixedStaticInsertion.Cap := closedBall_isManifold transitionEnd_pos
local instance StaticPinchingInsertion.FixedStaticInsertion.instChartedSpaceE3InsertionQuotient {B : ℝ} {hB : 0 < B} : ChartedSpace FixedStaticInsertion.E3 (RicciFlow.Surgery.StandardCap.InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
local instance StaticPinchingInsertion.FixedStaticInsertion.instIsManifoldInsertionQuotient {B : ℝ} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (RicciFlow.Surgery.StandardCap.InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB

local instance StaticPinchingInsertion.FixedStaticInsertion.instMeasurableSpaceE3 : MeasurableSpace FixedStaticInsertion.E3 := borel FixedStaticInsertion.E3
local instance StaticPinchingInsertion.FixedStaticInsertion.instBorelSpaceE3 : BorelSpace FixedStaticInsertion.E3 := ⟨rfl⟩
private local instance StaticPinchingInsertion.FixedStaticInsertion.instMeasurableSpaceOpens (U : Opens StaticPinchingInsertion.FixedStaticInsertion.E3) : MeasurableSpace U := borel U
private local instance StaticPinchingInsertion.FixedStaticInsertion.instBorelSpaceOpens (U : Opens StaticPinchingInsertion.FixedStaticInsertion.E3) : BorelSpace U := ⟨rfl⟩

local instance StaticPinchingInsertion.FixedStaticInsertion.quotientMeasurable {B : ℝ} {hB : 0 < B} :
    MeasurableSpace (RicciFlow.Surgery.StandardCap.InsertionQuotient hB) := borel (RicciFlow.Surgery.StandardCap.InsertionQuotient hB)
local instance StaticPinchingInsertion.FixedStaticInsertion.quotientBorel {B : ℝ} {hB : 0 < B} :
    BorelSpace (RicciFlow.Surgery.StandardCap.InsertionQuotient hB) := ⟨rfl⟩

abbrev StaticPinchingInsertion.FixedStaticInsertion.S2 := Metric.sphere (0 : FixedStaticInsertion.E3) 1
private def capTip : StaticPinchingInsertion.FixedStaticInsertion.Cap := ⟨0, by simpa using transitionEnd_pos.le⟩
def StaticPinchingInsertion.FixedStaticInsertion.capPoint {B : ℝ} (hB : 0 < B) (x : FixedStaticInsertion.Cap) : insertionBall B :=
  ⟨x.val, x.property.trans_lt (lt_add_of_pos_right transitionEnd hB)⟩
def StaticPinchingInsertion.FixedStaticInsertion.retainedPoint {B : ℝ} (q : FixedStaticInsertion.S2 × Ico (0 : ℝ) B) : insertionBall B :=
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
        {x : insertionBall B | ‖(x : StaticPinchingInsertion.FixedStaticInsertion.E3)‖ ≤ transitionEnd} := by
  let D : RicciFlow.Surgery.StandardCap.InsertionQuotient hB ≃ₘ⟮𝓡 3, 𝓡 3⟯ insertionBall B :=
    radialCapAttachmentDiffeomorph transitionEnd_pos hB
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    change ‖(D (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB) x) : StaticPinchingInsertion.FixedStaticInsertion.E3)‖ ≤ transitionEnd
    rw [show (D (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB) x) : StaticPinchingInsertion.FixedStaticInsertion.E3) = x.val from
      radialCapAttachmentHomeomorph_cap transitionEnd_pos hB x]
    exact x.property
  · intro hp
    let x : StaticPinchingInsertion.FixedStaticInsertion.Cap := ⟨(D p).val, hp⟩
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
    riemannianVolumeMeasure (𝓡 3) (RicciFlow.Surgery.StandardCap.InsertionQuotient (inv_pos.mpr d.precision_pos))
      (d.positiveSideInsertionMetric hA hAB)
      (range (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary (inv_pos.mpr d.precision_pos)))) =
    riemannianVolumeMeasure (𝓡 3) (insertionBall δ⁻¹) (d.positiveSideCollapseMetric hA hAB)
      {x | ‖(x : StaticPinchingInsertion.FixedStaticInsertion.E3)‖ ≤ transitionEnd} := by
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
          riemannianVolumeMeasure (𝓡 3) (RicciFlow.Surgery.StandardCap.InsertionQuotient hB) (d.positiveSideInsertionMetric hA hAB)
            (range (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB))) ≤
            ENNReal.ofReal (Real.sqrt ((metricScalarAt g x₀)⁻¹)) ^ 3 *
              (2 * riemannianVolumeMeasure (𝓡 3) StaticPinchingInsertion.FixedStaticInsertion.E3 Neck.metric {x | ‖x‖ ≤ transitionEnd}) := by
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
      ((roundCylinderMetric (E := StaticPinchingInsertion.FixedStaticInsertion.E3) (n := 2)).restrictOpen (openCylinder δ⁻¹))
      ((roundCylinderMetric (E := StaticPinchingInsertion.FixedStaticInsertion.E3) (n := 2)).restrictOpen (openCylinder δ⁻¹)) < ENNReal.ofReal δ :=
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
        ∀ (x : StaticPinchingInsertion.FixedStaticInsertion.Cap) (v : TangentSpace (𝓡∂ 3) x),
          (scaleMetric (metricScalarAt g x₀) d.scalar_pos
            (d.oriented.positiveSideInsertionMetric hA hAB)).inner (j x)
            (mfderiv (𝓡∂ 3) (𝓡 3) j x v) (mfderiv (𝓡∂ 3) (𝓡 3) j x v) ≤
          2 * Neck.metric.inner x.val
            (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : StaticPinchingInsertion.FixedStaticInsertion.Cap → StaticPinchingInsertion.FixedStaticInsertion.E3) x v)
            (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : StaticPinchingInsertion.FixedStaticInsertion.Cap → StaticPinchingInsertion.FixedStaticInsertion.E3) x v) := by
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
  rw [d.oriented.positiveSideInsertionMetric_normalization, RicciFlow.Surgery.StandardCap.insertedQuotientMetric_cap]
  let q : insertionBall δ⁻¹ := ⟨x.val, x.property.trans_lt
    (lt_add_of_pos_right transitionEnd (inv_pos.mpr hδ))⟩
  let u : TangentSpace (𝓡 3) q := mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : StaticPinchingInsertion.FixedStaticInsertion.Cap → StaticPinchingInsertion.FixedStaticInsertion.E3) x v
  have hq : q ∈ {z : insertionBall δ⁻¹ | ‖z.val‖ ≤ transitionEnd + 0} := by
    change ‖x.val‖ ≤ transitionEnd + 0
    simpa only [add_zero] using x.property
  have hu := (inner_bounds_of_metricDerivENormSupOn_lt
    (Neck.metric.restrictOpen (insertionBall δ⁻¹))
    (insertedMetric hA hAB d.oriented.controlledMetric_cylinder_lower.1 d.oriented.controlledMetric)
    hn hq u).2
  have hnonneg := metric_inner_self_nonneg (Neck.metric.restrictOpen (insertionBall δ⁻¹)) q u
  change (insertedMetric hA hAB d.oriented.controlledMetric_cylinder_lower.1 d.oriented.controlledMetric).inner q u u ≤
    2 * (Neck.metric.restrictOpen (insertionBall δ⁻¹)).inner q u u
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
        (∀ (x : StaticPinchingInsertion.FixedStaticInsertion.Cap) (v : TangentSpace (𝓡∂ 3) x),
          (scaleMetric (metricScalarAt g x₀) d.scalar_pos out).inner (j x)
            (mfderiv (𝓡∂ 3) (𝓡 3) j x v) (mfderiv (𝓡∂ 3) (𝓡 3) j x v) ≤
          2 * Neck.metric.inner x.val
            (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : StaticPinchingInsertion.FixedStaticInsertion.Cap → StaticPinchingInsertion.FixedStaticInsertion.E3) x v)
            (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : StaticPinchingInsertion.FixedStaticInsertion.Cap → StaticPinchingInsertion.FixedStaticInsertion.E3) x v)) ∧
        riemannianVolumeMeasure (𝓡 3) (RicciFlow.Surgery.StandardCap.InsertionQuotient (inv_pos.mpr d.precision_pos)) out (range j) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ) * (metricScalarAt g x₀) ^ (-3 / 2 : ℝ)) *
            riemannianVolumeMeasure (𝓡 3) StaticPinchingInsertion.FixedStaticInsertion.E3 Neck.metric {x | ‖x‖ ≤ transitionEnd} := by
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
    (w : RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ε) : Prop where
  additional : StaticInsertionAdditionalProperties C w
  wide_embedding : IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
    (RicciFlow.Surgery.StandardCap.wideModelMap (inv_pos.mpr d.precision_pos))
  wide_local : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
    (RicciFlow.Surgery.StandardCap.wideModelMap (inv_pos.mpr d.precision_pos))
  wide_cap : ∀ x : StaticPinchingInsertion.FixedStaticInsertion.Cap, RicciFlow.Surgery.StandardCap.wideModelMap (inv_pos.mpr d.precision_pos)
    (StaticPinchingInsertion.FixedStaticInsertion.capPoint (inv_pos.mpr d.precision_pos) x) = w.data.capMap x
  wide_retained : ∀ q : StaticPinchingInsertion.FixedStaticInsertion.S2 × Ico (0 : ℝ) δ⁻¹,
    RicciFlow.Surgery.StandardCap.wideModelMap (inv_pos.mpr d.precision_pos) (StaticPinchingInsertion.FixedStaticInsertion.retainedPoint q) = w.data.retainedInclusion q
  cap_metric : ∀ (x : StaticPinchingInsertion.FixedStaticInsertion.Cap) (v : TangentSpace (𝓡∂ 3) x),
    (scaleMetric (metricScalarAt g x₀) d.scalar_pos w.data.outMetric).inner (w.data.capMap x)
      (mfderiv (𝓡∂ 3) (𝓡 3) w.data.capMap x v) (mfderiv (𝓡∂ 3) (𝓡 3) w.data.capMap x v) ≤
      2 * Neck.metric.inner x.val
        (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : StaticPinchingInsertion.FixedStaticInsertion.Cap → StaticPinchingInsertion.FixedStaticInsertion.E3) x v)
        (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : StaticPinchingInsertion.FixedStaticInsertion.Cap → StaticPinchingInsertion.FixedStaticInsertion.E3) x v)
  cap_volume : riemannianVolumeMeasure (𝓡 3) (RicciFlow.Surgery.StandardCap.InsertionQuotient (inv_pos.mpr d.precision_pos))
    w.data.outMetric (range w.data.capMap) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ) * (metricScalarAt g x₀) ^ (-3 / 2 : ℝ)) *
        riemannianVolumeMeasure (𝓡 3) StaticPinchingInsertion.FixedStaticInsertion.E3 Neck.metric {x | ‖x‖ ≤ transitionEnd}

theorem exists_fixed_static_insertion :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧ ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∃ δBase : ℝ, 0 < δBase ∧ δBase < 1 / 2 ∧
      ∃ δRequest : RicciFlow.Surgery.StandardCap.StaticRequest → ℝ, (∀ P, 0 < δRequest P ∧ δRequest P ≤ δBase) ∧
      ∀ (δ : ℝ), 0 < δ → δ ≤ δBase → ∀ (k : ℕ) (hk : 8 ≤ k),
        ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k),
        ∃ w : RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness (d.lowerOrder hk) A hA 1 4 1,
          FixedStaticInsertionProperties C w ∧
          ∀ P : RicciFlow.Surgery.StandardCap.StaticRequest, δ ≤ δRequest P → max 8 P.order ≤ k →
            P.IsSatisfied w.data.outMetric (metricScalarAt g x₀) d.scalar_pos
              (insertionBall δ⁻¹) (RicciFlow.Surgery.StandardCap.wideModelMap (inv_pos.mpr d.precision_pos))
              (RicciFlow.Surgery.StandardCap.wideModelMap_isLocalDiffeomorph (inv_pos.mpr d.precision_pos))
              (RicciFlow.Surgery.StandardCap.wideModelMap_isSmoothEmbedding (inv_pos.mpr d.precision_pos)).isEmbedding.injective
              w.data.tip := by
  classical
  obtain ⟨C, hC, A, hA, hsmall, hmod⟩ := exists_staticInsertion_with_additional_properties
  obtain ⟨δb, hδb, hbhalf, hb⟩ := hmod 1 (by norm_num) 4 1 (by norm_num)
  obtain ⟨δv, hδv, _, hv⟩ := fixedStaticInsertion_exists_wholeCap_metric_and_volume_bounds A hA
  choose δR hδR hRhalf hR using fun P : RicciFlow.Surgery.StandardCap.StaticRequest => RicciFlow.Surgery.StandardCap.exists_wideModel_request_threshold A hA P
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
        wide_embedding := RicciFlow.Surgery.StandardCap.wideModelMap_isSmoothEmbedding _
        wide_local := RicciFlow.Surgery.StandardCap.wideModelMap_isLocalDiffeomorph _
        wide_cap := ?_
        wide_retained := ?_
        cap_metric := ?_
        cap_volume := ?_ }
    · intro x
      rw [hcapMap]
      exact RicciFlow.Surgery.StandardCap.wideModelMap_cap _ x
    · intro q
      rw [w.properties.retainedInclusion_eq]
      exact RicciFlow.Surgery.StandardCap.wideModelMap_retained _ q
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
end DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap
end

section
open DifferentialGeometry.Geometry.Neck.StandardCap

open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap
abbrev StaticPinchingInsertion.StaticPinchingInsertionOrder.E3 := EuclideanSpace ℝ (Fin 3)
local instance StaticPinchingInsertion.StaticPinchingInsertionOrder.quotientChartedSpace {B : ℝ} {hB : 0 < B} :
    ChartedSpace StaticPinchingInsertionOrder.E3 (RicciFlow.Surgery.StandardCap.InsertionQuotient hB) := radialCapAttachmentChartedSpace transitionEnd_pos hB
local instance StaticPinchingInsertion.StaticPinchingInsertionOrder.quotientIsManifold {B : ℝ} {hB : 0 < B} :
    IsManifold (𝓡 3) ∞ (RicciFlow.Surgery.StandardCap.InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB

theorem exists_uniform_positiveCoordinate_static_estimates_of_m_add_four_le :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧ ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ (hAB : 2 * A < δ⁻¹) (hfit : D + 1 ≤ transitionEnd + δ⁻¹),
          collapseTip A ∈ Ioo (-δ⁻¹) (-2 * A - transitionEnd) ∧
          ∀ (k : ℕ), m + 4 ≤ k →
          ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
            [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
            [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
            [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
            ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k),
              let out := d.positiveSideInsertionMetric hA hAB
              metricDerivENormSupOn
                {x : RicciFlow.Surgery.StandardCap.modelWindow (D + 1) | (riemannianEDistOf metric 0 x.val).toReal < D} m
                (RicciFlow.Surgery.StandardCap.modelWindowPullback (inv_pos.mpr d.precision_pos) hfit
                  (scaleMetric (metricScalarAt g x₀) d.scalar_pos out))
                (metric.restrictOpen (RicciFlow.Surgery.StandardCap.modelWindow (D + 1)))
                (metric.restrictOpen (RicciFlow.Surgery.StandardCap.modelWindow (D + 1))) <
                ENNReal.ofReal ε ∧
              (∀ x, 0 < metricScalarAt out x) ∧
              (∀ a : ℝ, 0 < a →
                (∀ q : openCylinder δ⁻¹,
                  (metricScalarAt g (d.controlledMap q),
                    2 * leastCurvatureOperatorEigenvalueAt g (d.controlledMap q)
                      (metricAlgebraicCurvatureTensorAt g (d.controlledMap q))) ∈
                    fixedHamiltonIveyRegion a) →
                ∀ x, (metricScalarAt out x,
                  2 * leastCurvatureOperatorEigenvalueAt out x
                    (metricAlgebraicCurvatureTensorAt out x)) ∈
                  fixedHamiltonIveyRegion a) ∧
              ∀ q : RicciFlow.Surgery.StandardCap.InsertionQuotient (inv_pos.mpr d.precision_pos),
                q ∈ range (adjunctionCell (radialCapBoundary transitionEnd_pos)
                  (retainedBoundary (inv_pos.mpr d.precision_pos))) →
                (∀ j ≤ m, Real.sqrt (normSq0S out q (4 + j) (iterCov out 4 (metricRm04 out) j q)) ≤
                  C j * (metricScalarAt g x₀) ^ (1 + (j : ℝ) / 2)) ∧
                  |metricScalarAt out q| ≤ C 0 * metricScalarAt g x₀ := by
  obtain ⟨C, hC, hder⟩ := StaticThresholds.exists_normalizedDatum_positiveSideInsertionMetric_cap_derivative_bounds
  obtain ⟨A, hA, hAsmall, δp, hδp, hδphalf, hpin⟩ :=
    StaticThresholds.exists_normalizedDatum_positiveSideInsertionMetric_pinching
  refine ⟨C, hC, A, hA, hAsmall, ?_⟩
  intro D hD m ε hε
  obtain ⟨δw, hδw, _, hwin⟩ := RicciFlow.Surgery.StandardCap.exists_normalizedDatum_modelWindow_error_lt A hA D hD m ε hε
  obtain ⟨δc, hδc, _, hcurv⟩ := hder A hA m
  let δt := (2 * A + 5 * transitionEnd / 2 + 3)⁻¹
  have hδt : 0 < δt := inv_pos.mpr (by linarith [transitionEnd_pos])
  let δ₀ := min δp (min δw (min δc δt))
  have hδ₀ : 0 < δ₀ := lt_min hδp (lt_min hδw (lt_min hδc hδt))
  refine ⟨δ₀, hδ₀, (min_le_left _ _).trans_lt hδphalf, ?_⟩
  intro δ hδ hle
  have hp : δ ≤ δp := hle.trans (min_le_left _ _)
  have hw : δ ≤ δw := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc : δ ≤ δc :=
    hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht : δ ≤ δt :=
    hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hAB, hb⟩ := hpin δ hδ hp
  obtain ⟨_, hfit, hwbound⟩ := hwin δ hδ hw
  obtain ⟨_, hcbound⟩ := hcurv δ hδ hc
  refine ⟨hAB, hfit, collapseTip_mem_buffer hA hδ ht, ?_⟩
  intro k hk E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  obtain ⟨hR, hHI⟩ := hb k (by omega) g x₀ d
  exact ⟨hwbound k (by omega) g x₀ d, hR, hHI, hcbound k (by omega) g x₀ d⟩

theorem exists_staticInsertion_with_additional_properties_of_m_add_four_le :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧ ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (k : ℕ), m + 4 ≤ k →
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k),
          ∃ w : RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ε,
            StaticInsertionAdditionalProperties C w := by
  obtain ⟨C, hC, A, hA, hsmall, hmod⟩ :=
    exists_uniform_positiveCoordinate_static_estimates_of_m_add_four_le
  refine ⟨C, hC, A, hA, hsmall, ?_⟩
  intro D hD m ε hε
  obtain ⟨δ₀, hδ₀, hhalf, hb⟩ := hmod D hD m ε hε
  refine ⟨δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hle
  obtain ⟨hAB, hfit, htip, hbound⟩ := hb δ hδ hle
  intro k hk E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  obtain ⟨hclose, hR, hHI, hder⟩ := hbound k hk g x₀ d.oriented
  let w := RicciFlow.Surgery.StandardCap.canonicalStaticInsertionWitness d A hA D hD m ε hAB hfit htip hclose
  refine ⟨w, ?_⟩
  refine
    { deep_metric := RicciFlow.Surgery.StandardCap.normalizedDatum_positiveSideInsertionMetric_fixed_deep d.oriented hA hAB
      positive_region := ?_
      hamiltonIvey := ?_
      scalar_floor := fun L₀ hL₀ _ x => hL₀.trans (hR x).le
      scalar_positive := hR
      cap_derivatives := fun x hx => (hder x hx).1
      cap_scalar := fun x hx => ⟨hR x, (le_abs_self _).trans (hder x hx).2⟩ }
  · intro x hx u v hplane
    have he := normalizedDatum_positiveSideInsertionMetric_fixed_positive_sectional
      d.oriented hA hAB x hx u v hplane
    exact (div_pos d.scalar_pos
      (mul_pos (by norm_num) d.oriented.controlledMetric_cylinder_lower.1)).trans_eq he.symm
  · intro a ha hin
    apply hHI a ha
    intro q
    have he := d.oriented_controlledMap q
    rw [he]
    exact hin _

end DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap
end

section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap
universe u v w
abbrev StaticPinchingInsertion.FixedRecenteredInsertion.E3 := EuclideanSpace ℝ (Fin 3)
local instance StaticPinchingInsertion.FixedRecenteredInsertion.instChartedSpaceInsertionQuotient {B : ℝ} {hB : 0 < B} :
    ChartedSpace FixedRecenteredInsertion.E3 (RicciFlow.Surgery.StandardCap.InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
local instance StaticPinchingInsertion.FixedRecenteredInsertion.instIsManifoldInsertionQuotient {B : ℝ} {hB : 0 < B} :
    IsManifold (𝓡 3) ∞ (RicciFlow.Surgery.StandardCap.InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB

theorem exists_fixed_recentered_insertion :
    ∃ c : ℝ, 4 ≤ c ∧ ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∃ δBase : ℝ, 0 < δBase ∧ δBase < 1 / 4 ∧
      ∃ δRequest : RicciFlow.Surgery.StandardCap.StaticRequest → ℝ, (∀ P, 0 < δRequest P ∧ δRequest P ≤ δBase) ∧
      ∀ (δ : ℝ), 0 < δ → δ ≤ δBase → ∀ (k : ℕ) (hk : 8 ≤ k),
      ∀ {E : Type u} {H : Type v} {M : Type w}
        [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k)
          (σ : ℝ) (hσ : σ ^ 2 = 1),
        ∃ hfit : (c * δ)⁻¹ + 1 ≤ δ⁻¹,
        ∃ drec : normalizedDatum g (d.offsetPoint hσ) (c * δ) k,
          drec.map = d.recenteringMap hσ hfit ∧ drec.retainedSide = true ∧
          |metricScalarAt g (d.offsetPoint hσ) / metricScalarAt g x₀ - 1| ≤ c * δ ∧
        ∃ out : RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness (drec.lowerOrder hk) A hA 1 4 1,
          FixedStaticInsertionProperties C out ∧
          ∀ P : RicciFlow.Surgery.StandardCap.StaticRequest, δ ≤ δRequest P → max 8 P.order ≤ k →
            P.IsSatisfied out.data.outMetric (metricScalarAt g (d.offsetPoint hσ)) drec.scalar_pos
              (insertionBall (c * δ)⁻¹) (RicciFlow.Surgery.StandardCap.wideModelMap (inv_pos.mpr drec.precision_pos))
              (RicciFlow.Surgery.StandardCap.wideModelMap_isLocalDiffeomorph (inv_pos.mpr drec.precision_pos))
              (RicciFlow.Surgery.StandardCap.wideModelMap_isSmoothEmbedding (inv_pos.mpr drec.precision_pos)).isEmbedding.injective
              out.data.tip := by
  obtain ⟨c, δrec, hc, hδrec, hrec⟩ := exists_fixed_offset_recentering.{u, v, w}
  obtain ⟨C, hC, A, hA, hsmall, δb, hδb, _, δR, hδR, hb⟩ := exists_fixed_static_insertion.{u, v, w}
  have hcpos : 0 < c := lt_of_lt_of_le (by norm_num) hc
  let δ₀ := min δrec (min (δb / c) (1 / 8))
  have hδ₀ : 0 < δ₀ := lt_min hδrec (lt_min (div_pos hδb hcpos) (by norm_num))
  refine ⟨c, hc, C, hC, A, hA, hsmall, δ₀, hδ₀,
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num),
    fun P => min δ₀ (δR P / c),
    fun P => ⟨lt_min hδ₀ (div_pos (hδR P).1 hcpos), min_le_left _ _⟩, ?_⟩
  intro δ hδ hle k hk E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d σ hσ
  have hrecSmall : δ ≤ δrec := hle.trans (min_le_left _ _)
  have hbaseSmall : c * δ ≤ δb := by
    have h : δ ≤ δb / c := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (mul_comm c δ) ▸ (le_div_iff₀ hcpos).mp h
  obtain ⟨hfit, drec, hmap, hside, hratio⟩ :=
    hrec E H I M g x₀ δ k d (by omega) hrecSmall σ hσ
  obtain ⟨out, hout, hreq⟩ := hb (c * δ) (mul_pos hcpos hδ) hbaseSmall k hk
    g (d.offsetPoint hσ) drec
  refine ⟨hfit, drec, hmap, hside, hratio, out, hout, ?_⟩
  intro P hleP hPk
  apply hreq P _ hPk
  have h : δ ≤ δR P / c := hleP.trans (min_le_right _ _)
  exact (mul_comm c δ) ▸ (le_div_iff₀ hcpos).mp h
end DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap
end
