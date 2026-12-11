module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CanonicalCapChart
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CanonicalStaticProfile
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapWitnessReparametrization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapChildGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapQuotientIdentification
public import DifferentialGeometry.Geometry.Metric.Pullback.Composition
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.Image
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold Background.ThreeModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric Background.ThreeModel M} {x₀ : M} {δ : ℝ} {k : ℕ}
  {d : normalizedDatum g x₀ δ k}
  {fixed : StaticCap.StaticCapScaffold} {D : ℝ} {m : ℕ} {ε : ℝ}



variable (w : CanonicalStaticInsertionWitness d fixed.collarLength fixed.collar_pos D m ε)

def toStaticCapWitness (hD : 0 < D) :
    DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapWitness
      d.oriented.toNormalizedNeck fixed D m ε := by
  letI := neckRetainedCollarChartedSpace d.precision_pos
  letI := neckRetainedCollar_isManifold d.precision_pos
  letI := ThreeManifold.Surgery.threeBallChartedSpace
  letI := ThreeManifold.Surgery.threeBall_isManifold
  letI := standardCapCoreChartedSpace
  letI := standardCapCore_isManifold
  letI := w.properties.secondCountable
  letI := uliftChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (InsertionQuotient (inv_pos.mpr d.precision_pos))
  letI := isManifold_ulift Background.ThreeModel (InsertionQuotient (inv_pos.mpr d.precision_pos))
  letI := staticCapInsertionQuotientChartedSpace d.precision_pos
  let e : InsertionQuotient (inv_pos.mpr d.precision_pos) ≃ₘ⟮Background.ThreeModel, Background.ThreeModel⟯
      ULift.{u} (InsertionQuotient (inv_pos.mpr d.precision_pos)) :=
    uliftDiffeomorph Background.ThreeModel _
  let up : C(InsertionQuotient (inv_pos.mpr d.precision_pos),
      ULift.{u} (InsertionQuotient (inv_pos.mpr d.precision_pos))) := ⟨e, e.continuous⟩
  let liftedMetric := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross w.data.outMetric e.symm
  refine
    { radius_pos := hD
      accuracy_pos := w.accuracy_pos
      Output := ULift.{u} (InsertionQuotient (inv_pos.mpr d.precision_pos))
      outputTopology := inferInstance
      outputCharts := inferInstance
      outputSmooth := inferInstance
      outputHausdorff := inferInstance
      outputCountable := e.toHomeomorph.symm.secondCountableTopology
      attaching := Diffeomorph.refl (𝓡 2) (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) ∞
      quotientCharts := staticCapInsertionQuotientChartedSpace d.precision_pos
      quotientSmooth := staticCapInsertionQuotient_isManifold d.precision_pos
      quotientPresentation :=
        (staticCapQuotientDiffeomorphInsertionQuotient d.precision_pos).trans e
      retainedCharts := inferInstance
      retainedSmooth := inferInstance
      retained_induced := neckRetainedCollar_inclusion_isSmoothEmbedding d.precision_pos
      ballCharts := inferInstance
      ballSmooth := inferInstance
      ball_induced := ThreeManifold.Surgery.isSmoothEmbedding_threeBall_inclusion
      retained := up.comp w.retainedMap
      cap := up.comp w.cap
      retained_smooth := isSmoothEmbedding_diffeomorph_comp _ _ _ w.retainedMap_isSmoothEmbedding e
      cap_smooth := isSmoothEmbedding_diffeomorph_comp _ _ _ w.cap_smooth e
      retained_quotient := ?_
      cap_quotient := ?_
      cover := ?_
      overlap := ?_
      boundary_eq := fun y => congrArg e (w.cap_boundary y)
      tip := e w.data.tip
      tip_interior := ?_
      metric := liftedMetric
      retainedMetric := w.retainedMetric
      retained_metric_output := ?_
      retained_metric_input := w.retained_metric_input_neck
      window := up.comp w.window
      window_smooth := isSmoothEmbedding_diffeomorph_comp _ _ _ w.window_smooth e
      window_tip := fun hx => congrArg e (w.window_tip hx)
      windowMetric := w.windowMetric
      window_inner := ?_
      window_closeness := w.window_closeness
      modelCoreCharts := inferInstance
      modelCoreSmooth := inferInstance
      modelCore_induced := standardCapCore_induced
      capChart := up.comp w.capChart
      capChart_smooth := isSmoothEmbedding_diffeomorph_comp _ _ _ w.capChart_smooth e
      capChart_range := ?_
      capChart_boundary := fun y hx => congrArg e (w.capChart_boundary y hx)
      capChart_tip := fun hx => congrArg e (w.capChart_tip hx)
      window_deep := fun x _ hx hc => congrArg e (w.windowMap_eq_capChart x hx hc)
      tipCoordinate := w.data.profileTip
      tipCoordinate_lower := w.properties.profileTip_location.1
      tipCoordinate_upper := w.properties.profileTip_location.2
      radial := w.data.profile
      radial_continuous := w.properties.profile_smooth.continuous.continuousOn
      radial_monotone := w.properties.profile_monotone.monotoneOn _
      radial_range := w.properties.profile_mapsTo
      radial_smooth := w.properties.profile_smooth.contDiffOn
      radial_tip := w.properties.profile_tip
      radial_boundary := w.properties.profile_zero
      radial_derivative := fun z hz => w.profile_derivWithin_mem_Icc ⟨hz.1.le, hz.2⟩
      radial_tip_germ := w.profile_tip_germ
      radial_collar := fun z hz => w.profile_collar_eq_standardCapRadiusOfZ hz
      collapse := up.comp w.collapse
      collapse_locallyLipschitz := ?_
      collapse_retained := fun x hz => congrArg e (w.collapse_retained x hz)
      collapse_tip := fun x hz => congrArg e (w.collapse_tip x hz)
      collapse_radial := fun x hlo hhi hx => congrArg e (w.collapse_radial x hlo hhi hx)
      collapse_length := ?_ }
  · intro x
    apply congrArg e
    change w.data.retainedInclusion _ = _
    erw [staticCapQuotientDiffeomorphInsertionQuotient_retained, w.properties.retainedInclusion_eq]
  · intro x
    apply congrArg e
    change w.data.capInclusion _ = _
    erw [staticCapQuotientDiffeomorphInsertionQuotient_cap, w.properties.capInclusion_eq]
    rfl
  · change range (e ∘ w.retainedMap) ∪ range (e ∘ w.cap) = univ
    rw [range_comp, range_comp, ← image_union, w.retainedMap_range, w.cap_range,
      union_comm, w.properties.inclusions_cover, image_univ]
    exact e.surjective.range_eq
  · change range (e ∘ w.retainedMap) ∩ range (e ∘ w.cap) =
      range (e ∘ (w.cap ∘ sphereToThreeBall))
    rw [range_comp e w.retainedMap, range_comp e w.cap,
      range_comp e (w.cap ∘ sphereToThreeBall)]
    have hi : Injective (e : InsertionQuotient (inv_pos.mpr d.precision_pos) →
        ULift.{u} (InsertionQuotient (inv_pos.mpr d.precision_pos))) := e.injective
    rw [← image_inter hi, w.retainedMap_range, w.cap_range, inter_comm,
      w.properties.inclusions_inter]
    rfl
  · obtain ⟨x, hx, he⟩ := w.cap_tip_interior
    exact ⟨x, hx, congrArg e he⟩
  · intro x V W
    change w.retainedMetric.inner x V W =
      liftedMetric.inner (e (w.retainedMap x))
        (mfderiv (𝓡∂ 3) Background.ThreeModel (e ∘ w.retainedMap) x V)
        (mfderiv (𝓡∂ 3) Background.ThreeModel (e ∘ w.retainedMap) x W)
    rw [DifferentialGeometry.Geometry.Metric.pullbackMetricCross_symm_comp_inner
      w.data.outMetric e w.retainedMap w.retainedMap_contMDiff]
    exact w.retained_metric_output x V W
  · intro x V W
    change w.windowMetric.inner x V W = metricScalarAt g x₀ *
      liftedMetric.inner (e (w.window x))
        (mfderiv Background.ThreeModel Background.ThreeModel (e ∘ w.window) x V)
        (mfderiv Background.ThreeModel Background.ThreeModel (e ∘ w.window) x W)
    rw [DifferentialGeometry.Geometry.Metric.pullbackMetricCross_symm_comp_inner
      w.data.outMetric e w.window w.window_smooth.contMDiff]
    exact w.window_inner x V W
  · change range (e ∘ w.capChart) = range (e ∘ w.cap)
    rw [range_comp, range_comp, w.capChart_range_cap]
  · intro x
    obtain ⟨U, hU, L, hL⟩ := w.collapse_locallyLipschitz x
    refine ⟨U, hU, L, ?_⟩
    intro y hy z hz
    change riemannianEDistOf liftedMetric (e (w.collapse y)) (e (w.collapse z)) ≤ _
    rw [DifferentialGeometry.Geometry.Metric.edistOf_pullbackMetricCross]
    simp only [Diffeomorph.symm_apply_apply]
    exact hL y hy z hz
  · intro γ a b _ hγ _
    have h := w.collapse_length γ a b hγ
    change DifferentialGeometry.Geometry.riemannianCurveVariation liftedMetric
      (e ∘ w.collapse ∘ γ) a b ≤
        Geometry.Metric.CurveVariation.riemannianCurveLength g (fun t => d.oriented.map (γ t).1) a b
    unfold DifferentialGeometry.Geometry.riemannianCurveVariation
    simp only [liftedMetric, Function.comp_apply,
      DifferentialGeometry.Geometry.Metric.edistOf_pullbackMetricCross,
      Diffeomorph.symm_apply_apply]
    exact h

theorem window_eq_retainedMap (x : StaticCap.neckRetainedCollar δ)
    (hx : (DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ StaticCap.standardCapWindow D) :
    w.window ⟨(DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), hx⟩ =
      w.retainedMap x := by
  change w.data.windowMap _ = w.data.retainedInclusion (x.val.1, ⟨x.val.2, x.property⟩)
  rw [w.properties.windowMap_eq, w.properties.retainedInclusion_eq]
  apply (radialCapAttachmentDiffeomorph transitionEnd_pos
    (inv_pos.mpr d.precision_pos)).injective
  apply Subtype.ext
  have hwindow := congrArg (fun y : insertionBall δ⁻¹ => (y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace))
    (modelWindowMap_realization (inv_pos.mpr d.precision_pos) w.properties.window_fit
      ⟨(DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), hx⟩)
  exact hwindow.trans
    (radialCapAttachmentHomeomorph_retained transitionEnd_pos
      (inv_pos.mpr d.precision_pos) (x.val.1, ⟨x.val.2, x.property⟩)).symm

theorem toStaticCapWitness_hasRadialCoordinates (hD : 0 < D) :
    (w.toStaticCapWitness hD).HasRadialCoordinates := by
  constructor
  · intro x hx hc
    change ULift.up (w.window ⟨x, hx⟩) = ULift.up (w.capChart ⟨x, hc⟩)
    exact congrArg ULift.up (w.windowMap_eq_capChart x hx hc)
  · intro x hx
    change ULift.up (w.window ⟨(DifferentialGeometry.Geometry.Neck.standardCapL + x.val.2) • (x.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), hx⟩) =
      ULift.up (w.retainedMap x)
    exact congrArg ULift.up (w.window_eq_retainedMap x hx)


end DifferentialGeometry.RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness
