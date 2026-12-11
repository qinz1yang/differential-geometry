module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.LocalPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Localization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.CurveSpeedCalculus
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.ReducedAction
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Topology.LocallyConstant.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Minimizer.Domain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.SmoothExtension
public import DifferentialGeometry.Topology.Manifold.ZeroDimensional
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFootprint
public import DifferentialGeometry.Geometry.Metric.CurveEnergy.Minimizing
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.Compactness.Paracompact
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.VectorBundle.Constructions

public section

section

noncomputable section

open Set Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

universe u

variable (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
  (i : Fin H.eventCount) (hle : first ≤ i.castSucc)

private theorem lift_smooth_curve_eqOn
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val))
    (α : ℝ → (H.stage i.castSucc).Carrier) (hα : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ α)
    (b : ℝ) (hb : 0 < b)
    (hstay : ∀ s ∈ Icc 0 b, α s ∈ Subtype.val '' interior K) :
    ∃ β : ℝ → H.backwardSurvivorFootprintInterior first i hle K,
      ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ β ∧
      EqOn (fun s => (H.backwardSurvivorFootprintMap first i hle K (β s)).val) α (Icc 0 b) := by
  let U : Set (H.stage i.castSucc).Carrier := Subtype.val '' interior K
  have hU : IsOpen U :=
    (H.event i).incoming.terminalRegularOpen.isOpen.isOpenMap_subtype_val _ isOpen_interior
  obtain ⟨ρ, lo, hi, hlo, hhi, hρ, hρid, _, hρrange⟩ :=
    DifferentialGeometry.exists_smooth_time_clamp_range_subset
      (hU.preimage hα.continuous) hb hstay
  have hρsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ρ := hρ.contMDiff
  have hmem (s : ℝ) : α (ρ s) ∈ (H.event i).incoming.terminalRegularOpen := by
    obtain ⟨x, _, hx⟩ := hρrange s
    rw [← hx]
    exact x.property
  let F : ℝ → (H.event i).incoming.terminalRegularOpen := fun s => ⟨α (ρ s), hmem s⟩
  have hF : range F ⊆ interior K := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨x, hx, heq⟩ := hρrange s
    have hxF : x = F s := Subtype.ext heq
    exact hxF ▸ hx
  have hFsmooth : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ F := by
    apply (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff
      (H.event i).incoming.terminalRegularOpen F).mp
    exact hα.comp hρsm
  let β := H.backwardSurvivorFootprintLift first i hle K htrace F hF
  refine ⟨β, H.backwardSurvivorFootprintLift_contMDiff first i hle K htrace F hF hFsmooth, ?_⟩
  intro s hs
  change α (ρ s) = α s
  rw [hρid ⟨hlo.le.trans hs.1, hs.2.trans hhi.le⟩]
  rfl

theorem exists_stage_reducedAction_minimizer_in_backwardSurvivorFootprint
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val))
    (C T b r : ℝ) (hb : 0 < b)
    (hleft : H.time i.castSucc < T - b ^ 2) (hright : T < H.time i.succ)
    (hRm : ∀ t ∈ Icc (T - b ^ 2) T, ∀ x : (H.stage i.castSucc).Carrier,
      normSq0S ((H.event i).incoming.flow.metric t) x 4
        ((H.event i).incoming.flow.rm04 t x) ≤ C)
    (x y : (H.stage i.castSucc).Carrier)
    (α₀ : ℝ → (H.stage i.castSucc).Carrier)
    (hα₀ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α₀) (h₀ : α₀ 0 = x) (h₁ : α₀ b = y)
    (hball : {z | riemannianEDistOf ((H.event i).incoming.flow.metric T) x z <
      ENNReal.ofReal r} ⊆ Subtype.val '' interior K)
    (hgap : Real.sqrt b * Real.sqrt
      (Real.exp (18 * Real.sqrt C * b ^ 2) *
        (Real.exp (18 * Real.sqrt C * b ^ 2) *
          curveEnergy ((H.event i).incoming.flow.metric T) α₀ 0 b +
          72 * b ^ 3 * Real.sqrt C)) < r) :
    ∃ β : ℝ → H.backwardSurvivorFootprintInterior first i hle K,
      ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ β ∧
      (H.backwardSurvivorFootprintMap first i hle K (β 0)).val = x ∧
      (H.backwardSurvivorFootprintMap first i hle K (β b)).val = y ∧
      LGeometry.Cost.reducedAction (H.event i).incoming.flow.metric T (b ^ 2)
        (squareRootReparametrization
          (fun s => (H.backwardSurvivorFootprintMap first i hle K (β s)).val)) =
        LGeometry.Cost.reducedLength (H.event i).incoming.flow.metric T LGeometry.Cost.isRegularizedAdmissible
          x (b ^ 2) y := by
  have hreg : Icc (T - b ^ 2) T ⊆
      (Analysis.TimeInterval.RealTimeInterval.closedOpen (H.time i.castSucc) (H.time i.succ)
        (H.event i).incoming.lt).regular :=
    fun t ht => ⟨hleft.trans_le ht.1, ht.2.trans_lt hright⟩
  have hgap' : Real.sqrt b * Real.sqrt
      (Real.exp (2 * (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * Real.sqrt C * b ^ 2) *
        (Real.exp (2 * (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * Real.sqrt C * b ^ 2) *
          curveEnergy ((H.event i).incoming.flow.metric T) α₀ 0 b +
          8 * b ^ 3 * (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * Real.sqrt C)) < r := by
    have hn : (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 = 9 := by norm_num [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
    rw [hn]
    have h18 : (2 : ℝ) * 9 = 18 := by norm_num
    have h72 : 8 * b ^ 3 * 9 * Real.sqrt C = 72 * b ^ 3 * Real.sqrt C := by ring
    simpa only [h18, h72] using hgap
  obtain ⟨α, hα, h0, h1, hmin, hstay⟩ := exists_contMDiff_lCost_minimizer_in_ball_of_curvature_bound
    (H.event i).incoming.flow (H.event i).incoming.equation C T b r hb hreg hRm
      x y α₀ hα₀ h₀ h₁ hgap'
  obtain ⟨β, hβ, heq⟩ := lift_smooth_curve_eqOn H first i hle K htrace α hα b hb
    (fun s hs => hball (hstay s hs))
  refine ⟨β, hβ, (heq ⟨le_rfl, hb.le⟩).trans h0,
    (heq ⟨hb.le, le_rfl⟩).trans h1, ?_⟩
  rw [LGeometry.Cost.reducedAction_eq_lLength, LGeometry.Cost.reducedLength_eq_lCost,
    lLength_squareRootReparametrization_eq_lRegularizedAction _ _ _ _ (sq_nonneg b),
    Real.sqrt_sq hb.le]
  rw [lLength_squareRootReparametrization_eq_lRegularizedAction _ _ _ _ (sq_nonneg b),
    Real.sqrt_sq hb.le] at hmin
  rw [← hmin]
  apply lRegularizedAction_congr
  intro s hs
  have hs' : s ∈ Ioo 0 b := by simpa only [uIoo_of_le hb.le] using hs
  exact heq ⟨hs'.1.le, hs'.2.le⟩

theorem reducedAction_backwardSurvivorFootprintMap
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K))
    (hmetric : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      S.metric t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K))
    (T b : ℝ) (hb : 0 ≤ b)
    (hleft : H.time i.castSucc ≤ T - b ^ 2) (hright : T < H.time i.succ)
    (β : ℝ → H.backwardSurvivorFootprintInterior first i hle K)
    (hβ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 β) :
    LGeometry.Cost.reducedAction S.metric T (b ^ 2) (squareRootReparametrization β) =
      LGeometry.Cost.reducedAction (H.event i).incoming.flow.metric T (b ^ 2)
        (squareRootReparametrization
          (fun s => (H.backwardSurvivorFootprintMap first i hle K (β s)).val)) := by
  let p : H.backwardSurvivorFootprintInterior first i hle K → (H.stage i.castSucc).Carrier :=
    fun z => (H.backwardSurvivorFootprintMap first i hle K z).val
  have hp : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ p :=
    DifferentialGeometry.isLocalDiffeomorph_comp
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (H.event i).incoming.terminalRegularOpen)
      (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K)
  have hdp (z : H.backwardSurvivorFootprintInterior first i hle K) :
      mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel p z = ContinuousLinearMap.id ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := by
    have h1 := DifferentialGeometry.mfderiv_subtypeVal_comp (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (H.backwardSurvivorFootprintMap first i hle K) z
    have h2 := mfderiv_comp z
      ((H.backwardSurvivorTerminalFaceMap_contMDiff first i hle).mdifferentiable (by simp) z.val)
      ((contMDiff_subtype_val : ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        (Subtype.val : H.backwardSurvivorFootprintInterior first i hle K →
          H.backwardSurvivorTerminalFace first i hle)).mdifferentiable (by simp) z)
    change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel p z =
      mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorFootprintMap first i hle K) z at h1
    rw [h1]
    change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorTerminalFaceMap first i hle ∘ Subtype.val) z = _
    rw [h2, H.backwardSurvivorTerminalFaceMap_mfderiv, DifferentialGeometry.mfderiv_subtype_val]
    rfl
  have hm (s : ℝ) (hs : s ∈ Icc 0 b) :
      S.metric (T - s ^ 2) =
        ((H.event i).incoming.flow.localPullback p hp).metric (T - s ^ 2) := by
    have hs2 : s ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hs.1 hb).mpr hs.2
    rw [hmetric _ ⟨by linarith, by linarith [sq_nonneg s]⟩,
      H.backwardSurvivorTerminalFaceMetric_before first i hle
        (by linarith [sq_nonneg s] : T - s ^ 2 < H.time i.succ)]
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.localPullback_metric, localPullMetric_inner, hdp]
    rfl
  rw [LGeometry.Cost.reducedAction_eq_lLength, LGeometry.Cost.reducedAction_eq_lLength,
    lLength_squareRootReparametrization_eq_lRegularizedAction _ _ _ _ (sq_nonneg b),
    lLength_squareRootReparametrization_eq_lRegularizedAction _ _ _ _ (sq_nonneg b),
    Real.sqrt_sq hb]
  unfold lRegularizedAction
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc 0 b := by simpa only [uIcc_of_le hb] using hs
  calc
    _ = lRegularizedLagrangian ((H.event i).incoming.flow.localPullback p hp) T β s := by
      unfold lRegularizedLagrangian DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar
      rw [hm s hs']
    _ = _ := lRegularizedLagrangian_localPullback (H.event i).incoming.flow p hp T
      (hβ.mdifferentiable one_ne_zero s)

theorem exists_backwardSurvivor_reducedAction_minimizer
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val))
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K))
    (hmetric : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      S.metric t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K))
    (C T b r : ℝ) (hb : 0 < b)
    (hleft : H.time i.castSucc < T - b ^ 2) (hright : T < H.time i.succ)
    (hRm : ∀ t ∈ Icc (T - b ^ 2) T, ∀ x : (H.stage i.castSucc).Carrier,
      normSq0S ((H.event i).incoming.flow.metric t) x 4
        ((H.event i).incoming.flow.rm04 t x) ≤ C)
    (x y : (H.stage i.castSucc).Carrier)
    (α₀ : ℝ → (H.stage i.castSucc).Carrier)
    (hα₀ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α₀) (h₀ : α₀ 0 = x) (h₁ : α₀ b = y)
    (hball : {z | riemannianEDistOf ((H.event i).incoming.flow.metric T) x z <
      ENNReal.ofReal r} ⊆ Subtype.val '' interior K)
    (hgap : Real.sqrt b * Real.sqrt
      (Real.exp (18 * Real.sqrt C * b ^ 2) *
        (Real.exp (18 * Real.sqrt C * b ^ 2) *
          curveEnergy ((H.event i).incoming.flow.metric T) α₀ 0 b +
          72 * b ^ 3 * Real.sqrt C)) < r) :
    ∃ β : ℝ → H.backwardSurvivorFootprintInterior first i hle K,
      ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ β ∧
      (H.backwardSurvivorFootprintMap first i hle K (β 0)).val = x ∧
      (H.backwardSurvivorFootprintMap first i hle K (β b)).val = y ∧
      LGeometry.Cost.reducedAction S.metric T (b ^ 2) (squareRootReparametrization β) =
        LGeometry.Cost.reducedLength (H.event i).incoming.flow.metric T LGeometry.Cost.isRegularizedAdmissible
          x (b ^ 2) y := by
  obtain ⟨β, hβ, h0, h1, hmin⟩ :=
    H.exists_stage_reducedAction_minimizer_in_backwardSurvivorFootprint first i hle K htrace
      C T b r hb hleft hright hRm x y α₀ hα₀ h₀ h₁ hball hgap
  refine ⟨β, hβ, h0, h1, ?_⟩
  rw [H.reducedAction_backwardSurvivorFootprintMap first i hle K S hmetric T b hb.le
    hleft.le hright β (hβ.of_le (by simp))]
  exact hmin

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end

noncomputable section

open Set Manifold Bundle Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

universe u

variable (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
  (i : Fin H.eventCount) (hle : first ≤ i.castSucc)

private theorem exists_positive_time_scale (C r d : ℝ) (hr : 0 < r) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b : ℝ, 0 < b → b < ε →
      b ^ 2 < d ∧ 18 * Real.sqrt C * b ^ 2 ≤ Real.log 2 ∧
        288 * b ^ 4 * Real.sqrt C ≤ r ^ 2 := by
  have h1 : ∀ᶠ b : ℝ in 𝓝 0, b ^ 2 < d :=
    (continuousAt_id.pow 2).eventually (gt_mem_nhds (by simpa using hd))
  have h2 : ∀ᶠ b : ℝ in 𝓝 0, 18 * Real.sqrt C * b ^ 2 < Real.log 2 :=
    (continuousAt_const.mul (continuousAt_id.pow 2)).eventually
      (gt_mem_nhds (by simpa using (Real.log_pos (by norm_num : (1 : ℝ) < 2))))
  have h3 : ∀ᶠ b : ℝ in 𝓝 0, 288 * b ^ 4 * Real.sqrt C < r ^ 2 :=
    ((continuousAt_const.mul (continuousAt_id.pow 4)).mul continuousAt_const).eventually
      (gt_mem_nhds (by simpa using sq_pos_of_pos hr))
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and h3))
  refine ⟨ε, hε, fun b hb hbε => ?_⟩
  have hdist : dist b (0 : ℝ) < ε := by simpa only [Real.dist_eq, sub_zero, abs_of_pos hb] using hbε
  exact ⟨(hall hdist).1, (hall hdist).2.1.le, (hall hdist).2.2.le⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_pos_ball_subset_backwardSurvivorFootprint
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (T : ℝ) (p : (H.event i).incoming.terminalRegularOpen) (hp : p ∈ interior K) :
    ∃ r : ℝ, 0 < r ∧
      {z | riemannianEDistOf ((H.event i).incoming.flow.metric T) p.val z <
        ENNReal.ofReal r} ⊆ Subtype.val '' interior K := by
  let g := (H.event i).incoming.flow.metric T
  let _ : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (H.stage i.castSucc).Carrier :=
    IsManifold.of_le (n := ∞) (by decide)
  let _ : RiemannianBundle (fun z : (H.stage i.castSucc).Carrier => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
      (fun z : (H.stage i.castSucc).Carrier => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let _ : PseudoEMetricSpace (H.stage i.castSucc).Carrier :=
    PseudoEMetricSpace.ofRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.castSucc).Carrier
  have hU : IsOpen (Subtype.val '' interior K : Set (H.stage i.castSucc).Carrier) :=
    (H.event i).incoming.terminalRegularOpen.isOpen.isOpenMap_subtype_val _ isOpen_interior
  obtain ⟨ε, hε, hball⟩ := EMetric.mem_nhds_iff.mp (hU.mem_nhds ⟨p, hp, rfl⟩)
  have hpos : (0 : ℝ≥0∞) < min ε 1 := lt_min hε zero_lt_one
  have hfinite : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨(min ε 1).toReal, ENNReal.toReal_pos hpos.ne' hfinite, ?_⟩
  intro z hz
  apply hball
  change edist z p.val < ε
  rw [edist_comm]
  change riemannianEDistOf g p.val z < ε
  exact hz.trans_le (by rw [ENNReal.ofReal_toReal hfinite]; exact min_le_left _ _)

theorem exists_backwardSurvivor_reducedAction_minimizer_of_distance_le
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val))
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K))
    (hmetric : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      S.metric t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K))
    (C T b r : ℝ) (hb : 0 < b) (hr : 0 < r)
    (hleft : H.time i.castSucc < T - b ^ 2) (hright : T < H.time i.succ)
    (hRm : ∀ t ∈ Icc (T - b ^ 2) T, ∀ x : (H.stage i.castSucc).Carrier,
      normSq0S ((H.event i).incoming.flow.metric t) x 4
        ((H.event i).incoming.flow.rm04 t x) ≤ C)
    (x y : (H.stage i.castSucc).Carrier)
    (hdist : riemannianEDistOf ((H.event i).incoming.flow.metric T) x y ≤
      ENNReal.ofReal (r / 4))
    (htime : 18 * Real.sqrt C * b ^ 2 ≤ Real.log 2)
    (hsmall : 288 * b ^ 4 * Real.sqrt C ≤ r ^ 2)
    (hball : {z | riemannianEDistOf ((H.event i).incoming.flow.metric T) x z <
      ENNReal.ofReal r} ⊆ Subtype.val '' interior K)
 :
    ∃ β : ℝ → H.backwardSurvivorFootprintInterior first i hle K,
      ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ β ∧
      (H.backwardSurvivorFootprintMap first i hle K (β 0)).val = x ∧
      (H.backwardSurvivorFootprintMap first i hle K (β b)).val = y ∧
      LGeometry.Cost.reducedAction S.metric T (b ^ 2) (squareRootReparametrization β) =
        LGeometry.Cost.reducedLength (H.event i).incoming.flow.metric T LGeometry.Cost.isRegularizedAdmissible
          x (b ^ 2) y := by
  have hn : (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 = 9 := by norm_num [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have htime' : 2 * (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * Real.sqrt C * b ^ 2 ≤
      Real.log 2 := by simpa only [hn, show (2 : ℝ) * 9 = 18 by norm_num] using htime
  have hsmall' : 32 * b ^ 4 * (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * Real.sqrt C ≤ r ^ 2 := by
    rw [hn]
    have heq : 32 * b ^ 4 * 9 * Real.sqrt C = 288 * b ^ 4 * Real.sqrt C := by ring
    simpa only [heq] using hsmall
  obtain ⟨α₀, hα₀, h0, h1, _, hgap⟩ := _root_.DifferentialGeometry.Geometry.Metric.CurveEnergy.exists_contMDiff_curve_energy_eq_and_radius_bound
    ((H.event i).incoming.flow.metric T) (RiemannianMetricComplete.of_compact _)
      C b r hb hr x y hdist htime' hsmall'
  have hgap' : Real.sqrt b * Real.sqrt
      (Real.exp (18 * Real.sqrt C * b ^ 2) *
        (Real.exp (18 * Real.sqrt C * b ^ 2) *
          curveEnergy ((H.event i).incoming.flow.metric T) α₀ 0 b +
          72 * b ^ 3 * Real.sqrt C)) < r := by
    rw [hn] at hgap
    have h18 : (2 : ℝ) * 9 = 18 := by norm_num
    have h72 : 8 * b ^ 3 * 9 * Real.sqrt C = 72 * b ^ 3 * Real.sqrt C := by ring
    simpa only [h18, h72] using hgap
  exact H.exists_backwardSurvivor_reducedAction_minimizer first i hle K htrace S hmetric
    C T b r hb hleft hright hRm x y α₀ (hα₀.of_le (by simp)) h0 h1 hball hgap'

theorem exists_radius_time_backwardSurvivor_reducedAction_minimizer
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first i.castSucc hle x.val))
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K))
    (hmetric : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      S.metric t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K))
    (C T : ℝ) (hleft : H.time i.castSucc < T) (hright : T < H.time i.succ)
    (hRm : ∀ t ∈ Icc (H.time i.castSucc) T, ∀ z : (H.stage i.castSucc).Carrier,
      normSq0S ((H.event i).incoming.flow.metric t) z 4
        ((H.event i).incoming.flow.rm04 t z) ≤ C)
    (p : (H.event i).incoming.terminalRegularOpen) (hp : p ∈ interior K) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ ∀ b : ℝ, 0 < b → b < ε →
      ∀ y : (H.stage i.castSucc).Carrier,
      riemannianEDistOf ((H.event i).incoming.flow.metric T) p.val y ≤
        ENNReal.ofReal (r / 4) →
      ∃ β : ℝ → H.backwardSurvivorFootprintInterior first i hle K,
        ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ β ∧
        (H.backwardSurvivorFootprintMap first i hle K (β 0)).val = p.val ∧
        (H.backwardSurvivorFootprintMap first i hle K (β b)).val = y ∧
        LGeometry.Cost.reducedAction S.metric T (b ^ 2) (squareRootReparametrization β) =
          LGeometry.Cost.reducedLength (H.event i).incoming.flow.metric T LGeometry.Cost.isRegularizedAdmissible
            p.val (b ^ 2) y := by
  obtain ⟨r, hr, hball⟩ := H.exists_pos_ball_subset_backwardSurvivorFootprint i K T p hp
  obtain ⟨ε, hε, hscale⟩ := exists_positive_time_scale C r (T - H.time i.castSucc) hr
    (sub_pos.mpr hleft)
  refine ⟨r, ε, hr, hε, ?_⟩
  intro b hb hbε y hdist
  obtain ⟨ht, htime, hsmall⟩ := hscale b hb hbε
  have hleft' : H.time i.castSucc < T - b ^ 2 := by linarith
  exact H.exists_backwardSurvivor_reducedAction_minimizer_of_distance_le first i hle K htrace S
    hmetric C T b r hb hr hleft' hright
    (fun t ht z => hRm t ⟨hleft'.le.trans ht.1, ht.2⟩ z) p.val y
    hdist htime hsmall hball

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
