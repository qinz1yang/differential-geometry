module

public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.CarrierC1RegularityJointMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalAction
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Commute
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import all Mathlib.MeasureTheory.Measure.Filter
import all Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.VectorBundle.Constructions

public section

noncomputable section

open Set Filter Manifold MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff Topology Interval

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

private theorem closedSolution_lagrangian_ae_eq_of_projection
    (L : G.TerminalLimitMetric) (W : TopologicalSpace.Opens G.terminalRegularOpen)
    {T u d : ℝ} (hu : 0 ≤ u) (hTu : T - u ^ 2 = s)
    (η : ℝ → W) (γ : ℝ → P.Carrier)
    (hdiff : ∀ᵐ r ∂volume.restrict (Icc u d), MDifferentiableAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel η r)
    (hproj : EqOn (fun r => (η r).val.val) γ (Icc u d)) :
    lRegularizedLagrangian (L.closedSolution W) T η =ᵐ[volume.restrict (Icc u d)]
      lRegularizedLagrangian G.flow T γ := by
  rw [← restrict_Ioo_eq_restrict_Icc] at hdiff ⊢
  filter_upwards [hdiff, ae_restrict_mem measurableSet_Ioo] with r hdr hr
  have hr0 : 0 ≤ r := hu.trans hr.1.le
  have htr : T - r ^ 2 < s := by nlinarith [sq_lt_sq₀ hu hr0 |>.2 hr.1]
  let p : W → P.Carrier := fun z => z.val.val
  let hp := isLocalDiffeomorph_comp
    (isLocalDiffeomorph_subtype_val (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) G.terminalRegularOpen)
    (isLocalDiffeomorph_subtype_val (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) W)
  have hm : (L.closedSolution W).metric (T - r ^ 2) =
      (G.flow.localPullback p hp).metric (T - r ^ 2) := by
    change (L.closedSolution W).metric (T - r ^ 2) =
      localPullMetric (G.flow.metric (T - r ^ 2)) p hp
    rw [L.closedSolution_before W htr,
      ← localPullMetric_subtype_val, ← localPullMetric_subtype_val, localPullMetric_comp]
    rfl
  have heq : p ∘ η =ᶠ[𝓝 r] γ := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact hproj ⟨hx.1.le, hx.2.le⟩
  have hvel : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (p ∘ η) r = DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) γ r := by
    exact congrArg (fun L => L (1 : ℝ))
      (heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := DifferentialGeometry.Topology.Manifold.Background.ThreeModel))
  calc
    _ = lRegularizedLagrangian (G.flow.localPullback p hp) T η r := by
      unfold lRegularizedLagrangian DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar
      rw [hm]
    _ = lRegularizedLagrangian G.flow T (p ∘ η) r :=
      lRegularizedLagrangian_localPullback G.flow p hp T hdr
    _ = _ := by
      simp only [lRegularizedLagrangian]
      rw [heq.self_of_nhds, hvel]

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

end

set_option autoImplicit false
noncomputable section

open Set Filter Manifold MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff Topology Interval

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe uIncomingC1
variable {P : OrientedThreeStage.{uIncomingC1}} {a s : ℝ} {G : P.IncomingSlab a s}

private theorem TerminalLimitMetric.exists_contMDiffOn_one_terminal_collar_of_action_minimal
    (L : G.TerminalLimitMetric) {T u v : ℝ} {α : ℝ → P.Carrier}
    (hu : 0 ≤ u) (huv : u < v) (hTu : T - u ^ 2 = s) (ha : a ≤ T - v ^ 2)
    (hα : Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel α u v)
    (hint : IntervalIntegrable (lRegularizedLagrangian G.flow T α) volume u v)
    (hterminal : α u ∈ G.terminalRegularOpen)
    (hmin : ∀ β : ℝ → P.Carrier,
      Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel β u v →
      IntervalIntegrable (lRegularizedLagrangian G.flow T β) volume u v →
      β u = α u → β v = α v →
      lRegularizedAction G.flow T α u v ≤ lRegularizedAction G.flow T β u v) :
    ∃ d ∈ Ioo u v, ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α (Icc u d) := by
  obtain ⟨d, hd, hds, η, hη, hproj, had, hS, hclock, _, hact, _, hηint⟩ :=
    L.exists_absolutelyContinuous_closedSolution_collar hu huv hTu ha hα hterminal
  let W : TopologicalSpace.Opens G.terminalRegularOpen := ⊤
  let S := L.closedSolution W
  let : SigmaCompactSpace G.terminalRegularOpen :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen.isOpen)
  let : SigmaCompactSpace W :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel W.isOpen)
  let : TopologicalSpace.MetrizableSpace W := Manifold.metrizableSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel W
  have hreg (r : ℝ) (hr : r ∈ Ioo u d) :
      T - r ^ 2 ∈ (Analysis.TimeInterval.RealTimeInterval.closed (T - d ^ 2) s hds.le).regular := by
    change T - d ^ 2 < T - r ^ 2 ∧ T - r ^ 2 < s
    have hr0 := hu.trans hr.1.le
    constructor
    · nlinarith [sq_lt_sq₀ hr0 (hr0.trans hr.2.le) |>.2 hr.2]
    · nlinarith [sq_lt_sq₀ hu hr0 |>.2 hr.1]
  have hg := L.extendedMetric_restrictOpen_jointContMDiffOn W had hds
  have hminη : ∀ δ : ℝ → W, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 δ →
      δ u = η u → δ d = η d →
      lRegularizedAction S T η u d ≤ lRegularizedAction S T δ u d := by
    intro δ hδ hδu hδd
    let β : ℝ → P.Carrier := fun r => (δ r).val.val
    have hβ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 β :=
      contMDiff_subtype_val.comp (contMDiff_subtype_val.comp hδ)
    have hδint : IntervalIntegrable (lRegularizedLagrangian S T δ) volume u d := by
      have hc := lRegularizedLagrangian_continuousOn_carrier S hS δ hδ
      exact (hc.comp (f := fun r : ℝ => (T, r))
        (continuous_const.prodMk continuous_id).continuousOn hclock).intervalIntegrable_of_Icc hd.1.le
    have hlag := closedSolution_lagrangian_ae_eq_of_projection L W (d := d) hu hTu δ β
      (Filter.Eventually.of_forall fun r => hδ.mdifferentiable one_ne_zero r)
      (fun _ _ => rfl)
    have hlag' : lRegularizedLagrangian S T δ =ᵐ[volume.restrict (Ι u d)]
        lRegularizedLagrangian G.flow T β := by
      rw [uIoc_of_le hd.1.le]
      exact ae_mono (Measure.restrict_mono_set volume Ioc_subset_Icc_self) hlag
    have hβint := (intervalIntegrable_congr_ae hlag').mp hδint
    have hδact : lRegularizedAction S T δ u d = lRegularizedAction G.flow T β u d :=
      intervalIntegral.integral_congr_ae_restrict hlag'
    have hβu : β u = α u := by
      dsimp only [β]
      rw [hδu]
      exact hproj ⟨le_rfl, hd.1.le⟩
    have hβd : β d = α d := by
      dsimp only [β]
      rw [hδd]
      exact hproj ⟨hd.1.le, le_rfl⟩
    rw [hact, hδact]
    exact lRegularizedAction_minimal_on_subinterval_of_absolutelyContinuousOnInterval
      G.flow T u u d v le_rfl hd.1.le hd.2.le α hα hint hmin β
      (Manifold.absolutelyContinuousOnInterval_of_contMDiffOn hβ.contMDiffOn)
      hβint hβu hβd
  have hηC1 := lMinCurve_c1_of_absolutelyContinuousOnInterval_of_jointContMDiffOn_metric
    S hS T u d hd.1 η hη (hηint hint) (Icc (T - d ^ 2) s)
    Subset.rfl hclock hreg hg hminη
  have hprojC1 : ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1
      (fun r => (η r).val.val) (Icc u d) :=
    contMDiff_subtype_val.comp_contMDiffOn
      (contMDiff_subtype_val.comp_contMDiffOn hηC1)
  exact ⟨d, hd, hprojC1.congr hproj.symm⟩

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe uIncomingClosedC1
variable {P : OrientedThreeStage.{uIncomingClosedC1}} {a s : ℝ}

theorem contMDiffOn_one_of_action_minimal
    (G : P.IncomingSlab a s) {T u v : ℝ} {alpha : ℝ → P.Carrier}
    (huv : u < v)
    (hclock : ∀ r ∈ Icc u v, T - r ^ 2 ∈ Ico a s)
    (halpha : Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel alpha u v)
    (hint : IntervalIntegrable (lRegularizedLagrangian G.flow T alpha) volume u v)
    (hmin : ∀ beta : ℝ → P.Carrier,
      Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel beta u v →
      IntervalIntegrable (lRegularizedLagrangian G.flow T beta) volume u v →
      beta u = alpha u → beta v = alpha v →
      lRegularizedAction G.flow T alpha u v ≤ lRegularizedAction G.flow T beta u v) :
    ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 alpha (Icc u v) := by
  let : TopologicalSpace.MetrizableSpace P.Carrier := Manifold.metrizableSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier
  have hreg (r : ℝ) (hr : r ∈ Ioo u v) :
      T - r ^ 2 ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).regular := by
    change a < T - r ^ 2 ∧ T - r ^ 2 < s
    have hlower : a < T - r ^ 2 := by
      by_cases hr0 : 0 ≤ r
      · have hsq := (sq_lt_sq₀ hr0 (hr0.trans hr.2.le)).mpr hr.2
        have hv := hclock v ⟨huv.le, le_rfl⟩
        linarith only [hsq, hv.1]
      · have hu0 := hr.1.trans (lt_of_not_ge hr0)
        have hsq : r ^ 2 < u ^ 2 := by
          simpa only [neg_sq] using
            (sq_lt_sq₀ (neg_nonneg.mpr (lt_of_not_ge hr0).le)
              (neg_nonneg.mpr hu0.le)).mpr (neg_lt_neg hr.1)
        have hu := hclock u ⟨le_rfl, huv.le⟩
        linarith only [hsq, hu.1]
    exact ⟨hlower, (hclock r (Ioo_subset_Icc_self hr)).2⟩
  apply lMinCurve_c1_of_absolutelyContinuousOnInterval_of_jointContMDiffOn_metric
    G.flow G.equation T u v huv alpha halpha hint (Ico a s) Subset.rfl
    hclock hreg G.smoothUpTo.jointContMDiffOn
  intro beta hbeta hbu hbv
  have hbetaInt : IntervalIntegrable (lRegularizedLagrangian G.flow T beta) volume u v := by
    have hc := lRegularizedLagrangian_continuousOn_carrier G.flow G.equation beta hbeta
    exact (hc.comp (f := fun r : ℝ => (T, r))
      (continuous_const.prodMk continuous_id).continuousOn hclock).intervalIntegrable_of_Icc huv.le
  exact hmin beta (Manifold.absolutelyContinuousOnInterval_of_contMDiffOn hbeta.contMDiffOn)
    hbetaInt hbu hbv

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe uIncomingFullC1
variable {P : OrientedThreeStage.{uIncomingFullC1}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.contMDiffOn_one_of_action_minimal
    (L : G.TerminalLimitMetric) {T u v : ℝ} {alpha : ℝ → P.Carrier}
    (hu : 0 ≤ u) (huv : u < v) (hTu : T - u ^ 2 = s) (ha : a ≤ T - v ^ 2)
    (halpha : Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel alpha u v)
    (hint : IntervalIntegrable (lRegularizedLagrangian G.flow T alpha) volume u v)
    (hterminal : alpha u ∈ G.terminalRegularOpen)
    (hmin : ∀ beta : ℝ → P.Carrier,
      Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel beta u v →
      IntervalIntegrable (lRegularizedLagrangian G.flow T beta) volume u v →
      beta u = alpha u → beta v = alpha v →
      lRegularizedAction G.flow T alpha u v ≤ lRegularizedAction G.flow T beta u v) :
    ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 alpha (Icc u v) := by
  obtain ⟨d, hd, hprefix⟩ :=
    L.exists_contMDiffOn_one_terminal_collar_of_action_minimal hu huv hTu ha halpha hint hterminal hmin
  obtain ⟨c, huc, hcd⟩ := exists_between hd.1
  have hcv : c < v := hcd.trans hd.2
  have hclock (r : ℝ) (hr : r ∈ Icc c v) : T - r ^ 2 ∈ Ico a s := by
    have hr0 := hu.trans (huc.le.trans hr.1)
    have hsqv := (sq_le_sq₀ hr0 (hr0.trans hr.2)).mpr hr.2
    have hsqu := (sq_lt_sq₀ hu hr0).mpr (huc.trans_le hr.1)
    exact ⟨by linarith only [ha, hsqv], by linarith only [hTu, hsqu]⟩
  have halphaTail : Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel alpha c v :=
    Manifold.absolutelyContinuousOnInterval_mono halpha (by
      simpa only [uIcc_of_le hcv.le, uIcc_of_le huv.le] using Icc_subset_Icc huc.le le_rfl)
  have hintTail : IntervalIntegrable (lRegularizedLagrangian G.flow T alpha) volume c v :=
    hint.mono_set (by
      simpa only [uIcc_of_le hcv.le, uIcc_of_le huv.le] using Icc_subset_Icc huc.le le_rfl)
  have hminTail := lRegularizedAction_minimal_on_subinterval_of_absolutelyContinuousOnInterval
    G.flow T u c v v huc.le hcv.le le_rfl alpha halpha hint hmin
  have htail := G.contMDiffOn_one_of_action_minimal hcv
    hclock halphaTail hintTail hminTail
  intro r hr
  by_cases hrd : r < d
  · apply (hprefix r ⟨hr.1, hrd.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hrd)] with x hx hxd
    exact ⟨hx.1, hxd.le⟩
  · have hcr : c < r := hcd.trans_le (not_lt.mp hrd)
    apply (htail r ⟨hcr.le, hr.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hcr)] with x hx hcx
    exact ⟨hcx.le, hx.2⟩

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

end
