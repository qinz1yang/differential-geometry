module

public import Mathlib.LinearAlgebra.StdBasis
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.ClosedIntervalExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.FiniteAdaptedJointVariationPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.AbsoluteContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.InterleavedJoins
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.PhysicalCollarReserve
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.SmoothPhysicalCollarSupportPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.SmoothSurvivorJoins
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.SmoothSurvivorRepresentatives
public import DifferentialGeometry.Topology.Manifold.SmoothInterval
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.PhysicalCollarReserve
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open Set Filter _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators Interval

universe u v z uSmoothJoin uPositiveStages uStageSmooth

private theorem exists_global_smooth_stage_representative_of_regularizedExtendedAction_eq_regularizedCost
    (H : ObservedHistory.{uStageSmooth})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T B u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last))
    (hpast : T - v ^ 2 ∈ H.stageDomain first)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hgammaAC : ∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))
    (hgammaInt : ∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (gamma j)) volume
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))
    (hgammaNodes : ∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (hmin : H.regularizedExtendedAction first last T B u v gamma =
      H.regularizedCost first last hle T B u v
        (gamma ⟨last, hle, le_rfl⟩ u) (gamma ⟨first, le_rfl, hle⟩ v))
    (j : H.StageInterval first last) {a b : ℝ} (hab : a ≤ b)
    (hleft : H.regularizedStageStart T u j.val < a)
    (hright : b < H.regularizedStageEnd T v j.val) :
    ∃ (D : Analysis.TimeInterval.RealTimeInterval)
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage j.val).Carrier)),
      IsSolutionOn S D ∧
      (∀ t, S.metric t = H.stageMetric j.val t) ∧
      (∀ (eta : ℝ → (H.stage j.val).Carrier) (r : ℝ),
        H.stageRegularizedLagrangian j.val T eta r = lRegularizedLagrangian S T eta r) ∧
      (∀ (eta : ℝ → (H.stage j.val).Carrier) (c d : ℝ),
        H.stageRegularizedAction j.val T eta c d = lRegularizedAction S T eta c d) ∧
      (∀ r ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
        T - r ^ 2 ∈ D.regular) ∧
      ∃ beta : ℝ → (H.stage j.val).Carrier, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ beta ∧
        (∀ r ∈ Icc a b, beta =ᶠ[𝓝 r] gamma j) ∧
        IsLRegularizedGeodesicOn S D T beta (Icc a b) ∧
        lRegularizedAction S T beta a b = H.stageRegularizedAction j.val T (gamma j) a b := by
  have hsub : Icc a b ⊆ Ioo (H.regularizedStageStart T u j.val)
      (H.regularizedStageEnd T v j.val) :=
    fun _ hr => ⟨hleft.trans_le hr.1, hr.2.trans_lt hright⟩
  have hflow : ∃ (D : Analysis.TimeInterval.RealTimeInterval)
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage j.val).Carrier)),
      IsSolutionOn S D ∧
      (∀ t, S.metric t = H.stageMetric j.val t) ∧
      (∀ (eta : ℝ → (H.stage j.val).Carrier) (r : ℝ),
        H.stageRegularizedLagrangian j.val T eta r = lRegularizedLagrangian S T eta r) ∧
      IsLRegularizedGeodesicOn S D T (gamma j)
        (Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) := by
    rcases j with ⟨k, hk⟩
    cases k using Fin.lastCases with
    | last =>
      have hp := H.mapsTo_regularizedStage_Ioo_Ioo T u v (Fin.last H.eventCount)
        (hsub ⟨le_rfl, hab⟩)
      have hfinal : H.time (Fin.last H.eventCount) < H.horizon := by
        simpa only [H.stageEndTime_last] using hp.1.trans hp.2
      have hlast : last = Fin.last H.eventCount :=
        le_antisymm (Fin.le_last last) hk.2
      subst last
      refine ⟨_, (H.finalSlab hfinal).flow, (H.finalSlab hfinal).equation, ?_,
        H.stageRegularizedLagrangian_last hfinal T, ?_⟩
      · intro t
        simp only [stageMetric, Fin.lastCases_last, dite_eq_left hfinal]
      · exact H.regularizedGeodesicOn_stage_of_regularizedExtendedAction_eq_regularizedCost
          first hfinal hu huv (by simpa only [H.stageEndTime_last] using hupper)
          hpast hscalar gamma hgammaAC hgammaInt (fun i hf => hgammaNodes i hf (Fin.le_last _)) hmin
    | cast i =>
      refine ⟨_, (H.event i).incoming.flow, (H.event i).incoming.equation, ?_,
        H.stageRegularizedLagrangian_castSucc i T, ?_⟩
      · intro t
        simp only [stageMetric, Fin.lastCases_castSucc]
      · exact H.regularizedGeodesicOn_incoming_stage_of_regularizedExtendedAction_eq_regularizedCost
          first last hle hu huv hupper hpast hscalar gamma hgammaAC hgammaInt hgammaNodes hmin
          i hk.1 hk.2
  obtain ⟨D, S, hS, hmetric, hlag, hgeo⟩ := hflow
  have haction (eta : ℝ → (H.stage j.val).Carrier) (c d : ℝ) :
      H.stageRegularizedAction j.val T eta c d = lRegularizedAction S T eta c d := by
    unfold stageRegularizedAction lRegularizedAction
    exact intervalIntegral.integral_congr (fun r _ => hlag eta r)
  have hclock (r : ℝ)
      (hr : r ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) :
      T - r ^ 2 ∈ D.regular := (hgeo r hr).1
  have hsmooth := hgeo.contMDiffOn hS isOpen_Ioo
  let U := (fun t : ℝ => a + t) ⁻¹'
    Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)
  have hU : IsOpen U := isOpen_Ioo.preimage (continuous_const.add continuous_id)
  have hLU : ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun t => gamma j (a + t)) U :=
    hsmooth.comp (contMDiff_const.add contMDiff_id).contMDiffOn (fun _ ht => ht)
  have hseg : Icc (0 : ℝ) (b - a) ⊆ U := by
    intro t ht
    exact hsub ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨eta, heta, hgerm⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_global_smooth_curve_eq_near_interval
      (sub_nonneg.mpr hab) hU hseg hLU
  let beta : ℝ → (H.stage j.val).Carrier := fun t => eta (t - a)
  have hbeta : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ beta :=
    heta.comp (contMDiff_id.sub contMDiff_const)
  have hbetaEq (r : ℝ) (hr : r ∈ Icc a b) : beta =ᶠ[𝓝 r] gamma j := by
    have heq := (hgerm (r - a) ⟨by linarith [hr.1], by linarith [hr.2]⟩).comp_tendsto
      (continuous_id.sub continuous_const).continuousAt.tendsto
    filter_upwards [heq] with t ht
    have hsum : a + (t - a) = t := by ring
    simpa only [beta, Function.comp_apply, Pi.sub_apply, id_eq, hsum] using ht
  have hgeoAB : IsLRegularizedGeodesicOn S D T (gamma j) (Icc a b) :=
    fun r hr => hgeo r (hsub hr)
  refine ⟨D, S, hS, hmetric, hlag, haction, hclock, beta, hbeta, hbetaEq,
    hgeoAB.congr_of_eventuallyEq hbetaEq, ?_⟩
  rw [haction]
  apply lRegularizedAction_congr
  intro r hr
  rw [uIoo_of_le hab] at hr
  exact (hbetaEq r ⟨hr.1.le, hr.2.le⟩).eq_of_nhds

theorem exists_smooth_prefix_stage_representatives
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T B v : ℝ} (hv : 0 < v)
    (hupper : T ∈ Icc (H.time last) (H.stageEndTime last))
    (hpast : T - v ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first))
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ r ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - r ^ 2)) x)
    (gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hgammaAC : ∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val))
    (hgammaInt : ∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (gamma j)) volume
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val))
    (hgammaNodes : ∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (hmin : H.regularizedExtendedAction first last T B 0 v gamma =
      H.regularizedCost first last hle T B 0 v
        (gamma ⟨last, hle, le_rfl⟩ 0) (gamma ⟨first, le_rfl, hle⟩ v))
    (cut : Fin (H.eventCount + 1)) (hcl : cut ≤ last) :
    let J := H.StageInterval first cut;
    let gammaCut : (x : J) → ℝ → (H.stage x.val).Carrier :=
      fun x => gamma ⟨x.val, x.property.1, x.property.2.trans hcl⟩;
    ∀ lo hi : J → ℝ,
      (∀ x, H.regularizedStageStart T 0 x.val < lo x ∧ lo x ≤ hi x ∧
        hi x < H.regularizedStageEnd T v x.val) →
    ∃ (DO : J → Analysis.TimeInterval.RealTimeInterval)
      (SO : (x : J) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage x.val).Carrier))
      (alpha : (x : J) → ℝ → (H.stage x.val).Carrier) (low high : J → ℝ),
      (∀ x, IsSolutionOn (SO x) (DO x)) ∧
      (∀ x t, (SO x).metric t = H.stageMetric x.val t) ∧
      (∀ x, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (alpha x)) ∧
      (∀ x, ∀ r ∈ Icc (lo x) (hi x), alpha x =ᶠ[𝓝 r] gammaCut x) ∧
      (∀ x, EqOn (alpha x) (gammaCut x) (Icc (lo x) (hi x))) ∧
      (∀ x, IsLRegularizedGeodesicOn (SO x) (DO x) T (alpha x) (Icc (lo x) (hi x))) ∧
      (∀ x, low x < lo x ∧ hi x < high x) ∧
      (∀ x, ∀ r ∈ Ioo (low x) (high x), T - r ^ 2 ∈ (DO x).regular) ∧
      (∀ x, EqOn (lRegularizedLagrangian (SO x) T (alpha x))
        (H.stageRegularizedLagrangian x.val T (gammaCut x)) (Icc (lo x) (hi x))) ∧
      (∀ x, lRegularizedAction (SO x) T (alpha x) (lo x) (hi x) =
        H.stageRegularizedAction x.val T (gammaCut x) (lo x) (hi x)) ∧
      (∀ x (weight : ℝ → ℝ),
        (∫ r in (lo x)..(hi x), weight r * lRegularizedLagrangian (SO x) T (alpha x) r) =
          ∫ r in (lo x)..(hi x), weight r * H.stageRegularizedLagrangian x.val T (gammaCut x) r) := by
  classical
  intro J gammaCut lo hi hgap
  have hupper0 : T - (0 : ℝ) ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := by
    simpa only [zero_pow two_ne_zero, sub_zero] using hupper
  have hpastD := H.mem_stageDomain_of_mem_Ioo hpast
  have hproducer (x : J) :=
    H.exists_global_smooth_stage_representative_of_regularizedExtendedAction_eq_regularizedCost
      first last hle le_rfl hv.le hupper0 hpastD hscalar gamma hgammaAC hgammaInt hgammaNodes hmin
      ⟨x.val, x.property.1, x.property.2.trans hcl⟩ (hgap x).2.1 (hgap x).1 (hgap x).2.2
  choose DO SO hSO hmetric hlag haction hclock alpha hsmooth hgerm hgeo hact using hproducer
  let low (x : J) := (H.regularizedStageStart T 0 x.val + lo x) / 2
  let high (x : J) := (hi x + H.regularizedStageEnd T v x.val) / 2
  have hmargin (x : J) : low x < lo x ∧ hi x < high x := by
    dsimp only [low, high]
    constructor <;> linarith [(hgap x).1, (hgap x).2.2]
  have hreg (x : J) (r : ℝ) (hr : r ∈ Ioo (low x) (high x)) :
      T - r ^ 2 ∈ (DO x).regular := by
    apply hclock x r
    dsimp only [low, high] at hr
    constructor <;> linarith [(hgap x).1, (hgap x).2.2, hr.1, hr.2]
  have hdensity (x : J) : EqOn (lRegularizedLagrangian (SO x) T (alpha x))
      (H.stageRegularizedLagrangian x.val T (gammaCut x)) (Icc (lo x) (hi x)) := by
    intro r hr
    rw [hlag x]
    have heq := hgerm x r hr
    have hvel : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alpha x) r = DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gammaCut x) r := by
      unfold DifferentialGeometry.Geometry.Metric.Defs.lVelocity
      rw [heq.mfderiv_eq]
      rfl
    unfold lRegularizedLagrangian
    rw [hvel, heq.self_of_nhds]
  refine ⟨DO, SO, alpha, low, high, hSO, hmetric, hsmooth, hgerm,
    fun x r hr => (hgerm x r hr).self_of_nhds, hgeo, hmargin, hreg, hdensity, hact, ?_⟩
  intro x weight
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (hgap x).2.1] at hr
  exact congrArg (fun z : ℝ => weight r * z) (hdensity x hr)

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open Set Filter _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators Interval

universe u uP

private theorem smoothCollar_tailIndex_lt (n : ℕ) : 2 * n + 1 < 2 * n + 3 := by
  omega

private theorem smoothCollar_newIndex_lt {n : ℕ} (k : Fin n) :
    2 * k.val + 1 < 2 * n + 3 := by
  omega

private theorem smoothCollar_oldIndex_lt {n : ℕ} (k : Fin n) :
    2 * k.val + 2 < 2 * n + 3 := by
  omega

theorem exists_smooth_physical_collar_geometry_of_attained_action
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T B v : ℝ} (hv : 0 < v)
    (hupper : T ∈ Ioc (H.time last) (H.stageEndTime last))
    (hpast : T - v ^ (2 : ℕ) ∈ Ioo (H.time first) (H.stageEndTime first))
    (hscalar : ∀ j (t : ℝ), t ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j t) x)
    (gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hgammaAC : ∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val))
    (hgammaInt : ∀ j,
      IntervalIntegrable (H.stageRegularizedLagrangian j.val T (gamma j)) volume
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val))
    (hgammaNodes : ∀ (i : Fin H.eventCount)
      (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (hmin : H.regularizedExtendedAction first last T B 0 v gamma =
      H.regularizedCost first last hle T B 0 v
        (gamma ⟨last, hle, le_rfl⟩ 0) (gamma ⟨first, le_rfl, hle⟩ v))
    (hC1Atv : ContMDiffAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1
      (gamma ⟨first, le_rfl, hle⟩) v)
    (hcross : ∀ (i : Fin H.eventCount)
      (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      (H.event i).RegularCrossing
        (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
          (Real.sqrt (T - H.time i.succ)))
        (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
          (Real.sqrt (T - H.time i.succ)))) :
    let J := H.StageInterval first last;
    let E := {i : Fin H.eventCount // first ≤ i.castSucc ∧ i.succ ≤ last};
    let jo (i : E) : J := ⟨i.val.castSucc, i.property.1,
      i.val.castSucc_le_succ.trans i.property.2⟩;
    let jn (i : E) : J := ⟨i.val.succ,
      i.property.1.trans i.val.castSucc_le_succ, i.property.2⟩;
    let jf : J := ⟨first, le_rfl, hle⟩;
    let jl : J := ⟨last, hle, le_rfl⟩;
    let N := last.val - first.val;
    ∃ (DT : Analysis.TimeInterval.RealTimeInterval)
      (ST : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage first).Carrier))
      (b lowT highT : ℝ) (alphaT : ℝ → (H.stage first).Carrier),
      IsSolutionOn ST DT ∧
      (∀ t, ST.metric t = H.stageMetric first t) ∧
      0 < b ∧ b < v ∧
      (H.regularizedStageStart T 0 first + H.regularizedStageEnd T v first) / 2 < b ∧
      lowT < b ∧ v < highT ∧
      (∀ r ∈ Ioo lowT highT, T - r ^ (2 : ℕ) ∈ DT.regular) ∧
      ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ alphaT ∧
      IsLRegularizedGeodesicOn ST DT T alphaT (Icc b v) ∧
      EqOn alphaT (gamma jf) (Icc b v) ∧
      alphaT =ᶠ[𝓝 b] gamma jf ∧
      alphaT v = gamma jf v ∧
      DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alphaT v =
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma jf) v ∧
      lRegularizedAction ST T alphaT b v =
        H.stageRegularizedAction first T (gamma jf) b v ∧
      ∃ (C D : E → ℝ) (hCs : ∀ i, C i < H.time i.val.succ)
        (hsD : ∀ i, H.time i.val.succ < D i)
        (W : (i : E) → TopologicalSpace.Opens (H.event i.val).incoming.terminalRegularOpen)
        (FC : (i : E) → PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.event i.val).incoming.terminalRegularOpen (H.stage i.val.succ).Carrier ∞)
        (SS : (i : E) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W i))
        (hold : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
          (fun z : W i => z.val.val))
        (hnew : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
          (fun z : W i => FC i z.val))
        (c0 d0 : E → ℝ) (eta : (i : E) → ℝ → W i),
        (∀ i,
          0 < Real.sqrt (T - H.time i.val.succ) ∧
          Real.sqrt (T - H.time i.val.succ) < v ∧
          H.time i.val.castSucc < C i ∧ D i < H.stageEndTime i.val.succ ∧
          (FC i).source = W i ∧ IsSolutionOn (SS i) (Analysis.TimeInterval.RealTimeInterval.closed (C i) (D i) ((hCs i).trans (hsD i)).le) ∧
          (∀ z : W i, (H.event i.val).RegularCrossing z.val.val (FC i z.val)) ∧
          (∀ t ∈ Ico (C i) (H.time i.val.succ), (SS i).metric t =
            localPullMetric (H.stageMetric i.val.castSucc t)
              (fun z : W i => z.val.val) (hold i)) ∧
          (∀ t ∈ Icc (H.time i.val.succ) (D i), (SS i).metric t =
            localPullMetric (H.stageMetric i.val.succ t)
              (fun z : W i => FC i z.val) (hnew i)) ∧
          (SS i).metric (H.time i.val.succ) =
            (H.event i.val).terminal.metric.restrictOpen (W i) ∧
          0 < c0 i ∧ c0 i < Real.sqrt (T - H.time i.val.succ) ∧
          Real.sqrt (T - H.time i.val.succ) < d0 i ∧ d0 i < v ∧
          H.regularizedStageStart T 0 i.val.succ < c0 i ∧
          d0 i < H.regularizedStageEnd T v i.val.castSucc ∧
          (∀ r ∈ Icc (c0 i) (d0 i), T - r ^ (2 : ℕ) ∈ Ioo (C i) (D i)) ∧
          Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (eta i) (c0 i) (d0 i) ∧
          ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (eta i) (Icc (c0 i) (d0 i)) ∧
          IsLRegularizedGeodesicOn (SS i) (Analysis.TimeInterval.RealTimeInterval.closed (C i) (D i) ((hCs i).trans (hsD i)).le) T (eta i) (Ioo (c0 i) (d0 i)) ∧
          EqOn ((fun z : W i => FC i z.val) ∘ eta i) (gamma (jn i))
            (Icc (c0 i) (Real.sqrt (T - H.time i.val.succ))) ∧
          EqOn ((fun z : W i => z.val.val) ∘ eta i) (gamma (jo i))
            (Icc (Real.sqrt (T - H.time i.val.succ)) (d0 i)) ∧
          IntervalIntegrable (lRegularizedLagrangian (SS i) T (eta i))
            volume (c0 i) (d0 i) ∧
          lRegularizedAction (SS i) T (eta i) (c0 i) (d0 i) =
            H.stageRegularizedAction i.val.succ T (gamma (jn i)) (c0 i)
              (Real.sqrt (T - H.time i.val.succ)) +
            H.stageRegularizedAction i.val.castSucc T (gamma (jo i))
              (Real.sqrt (T - H.time i.val.succ)) (d0 i)) ∧
        ∃ (j : Fin (N + 1) ≃ J) (e : Fin N ≃ E)
          (c d : E → ℝ) (a0 : ℝ),
          j 0 = jl ∧ j (Fin.last N) = jf ∧
          (∀ k, j k.castSucc = jn (e k) ∧ j k.succ = jo (e k)) ∧
          0 < a0 ∧ a0 < b ∧
          (∀ i, a0 < c i ∧ c i < Real.sqrt (T - H.time i.val.succ) ∧
            Real.sqrt (T - H.time i.val.succ) < d i ∧ d i < b ∧
            Icc (c i) (d i) ⊆ Ioo (c0 i) (d0 i)) ∧
          H.regularizedStageStart T 0 last = 0 ∧
          H.regularizedStageEnd T v first = v ∧
          (∀ x : J, H.regularizedStageStart T 0 x.val <
            H.regularizedStageEnd T v x.val) ∧
          ∃ (lowS highS : E → ℝ) (alphaS : (i : E) → ℝ → W i),
      ((∀ i, lowS i < c i ∧ d i < highS i) ∧
      (∀ i, ∀ r ∈ Ioo (lowS i) (highS i),
        T - r ^ (2 : ℕ) ∈
          (Analysis.TimeInterval.RealTimeInterval.closed (C i) (D i) ((hCs i).trans (hsD i)).le).regular) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (alphaS i)) ∧
      (∀ i, ∀ r ∈ Icc (c i) (d i), alphaS i =ᶠ[𝓝 r] eta i) ∧
      (∀ i, IsLRegularizedGeodesicOn (SS i) (Analysis.TimeInterval.RealTimeInterval.closed (C i) (D i) ((hCs i).trans (hsD i)).le) T (alphaS i) (Icc (c i) (d i))) ∧
      (∀ i, EqOn ((fun z : W i => FC i z.val) ∘ alphaS i) (gamma (jn i))
        (Icc (c i) (Real.sqrt (T - H.time i.val.succ)))) ∧
      (∀ i, EqOn ((fun z : W i => z.val.val) ∘ alphaS i) (gamma (jo i))
        (Icc (Real.sqrt (T - H.time i.val.succ)) (d i))) ∧
      (∀ i, ((fun z : W i => FC i z.val) ∘ alphaS i) =ᶠ[𝓝 (c i)] gamma (jn i)) ∧
      (∀ i, ((fun z : W i => z.val.val) ∘ alphaS i) =ᶠ[𝓝 (d i)] gamma (jo i)) ∧
      (∀ i, EqOn (lRegularizedLagrangian (SS i) T (alphaS i))
        (lRegularizedLagrangian (SS i) T (eta i)) (Icc (c i) (d i))) ∧
      (∀ i, IntervalIntegrable (lRegularizedLagrangian (SS i) T (alphaS i)) volume (c i) (d i)) ∧
      (∀ i, lRegularizedAction (SS i) T (alphaS i) (c i) (d i) =
        H.stageRegularizedAction i.val.succ T (gamma (jn i)) (c i)
          (Real.sqrt (T - H.time i.val.succ)) +
        H.stageRegularizedAction i.val.castSucc T (gamma (jo i))
          (Real.sqrt (T - H.time i.val.succ)) (d i)) ∧
      (∀ i (weight : ℝ → ℝ), ContinuousOn weight (Icc (c i) (d i)) →
        IntervalIntegrable (fun r => weight r * lRegularizedLagrangian (SS i) T (alphaS i) r)
          volume (c i) (d i) ∧
        IntervalIntegrable (fun r => weight r * H.stageRegularizedLagrangian i.val.succ T
          (gamma (jn i)) r) volume (c i) (Real.sqrt (T - H.time i.val.succ)) ∧
        IntervalIntegrable (fun r => weight r * H.stageRegularizedLagrangian i.val.castSucc T
          (gamma (jo i)) r) volume (Real.sqrt (T - H.time i.val.succ)) (d i) ∧
        (∫ r in (c i)..(d i), weight r * lRegularizedLagrangian (SS i) T (alphaS i) r) =
          (∫ r in (c i)..Real.sqrt (T - H.time i.val.succ), weight r *
            H.stageRegularizedLagrangian i.val.succ T (gamma (jn i)) r) +
          ∫ r in Real.sqrt (T - H.time i.val.succ)..(d i), weight r *
            H.stageRegularizedLagrangian i.val.castSucc T (gamma (jo i)) r)) ∧
          ∀ a ∈ Ioo 0 a0,
            ∃ (lo hi : J → ℝ) (s : Fin (2 * N + 3) → ℝ),
              StrictMono s ∧ s 0 = a ∧ s (Fin.last (2 * N + 2)) = v ∧
              s ⟨2 * N + 1, by omega⟩ = b ∧
              (∀ k, s ⟨2 * k.val, by omega⟩ = lo (j k) ∧
                s ⟨2 * k.val + 1, by omega⟩ = hi (j k)) ∧
              (∀ k, s ⟨2 * k.val + 1, by omega⟩ = c (e k) ∧
                s ⟨2 * k.val + 2, by omega⟩ = d (e k)) ∧
              lo jl = a ∧ hi jf = b ∧
              (∀ i, hi (jn i) = c i ∧ lo (jo i) = d i) ∧
              (∀ x : J, H.regularizedStageStart T 0 x.val < lo x ∧ lo x < hi x ∧
                hi x < H.regularizedStageEnd T v x.val) ∧
              T - a ^ (2 : ℕ) ∈ Icc (H.time last) (H.stageEndTime last) ∧
              (∀ x : J, H.regularizedStageStart T a x.val ≤ lo x ∧ lo x ≤ hi x ∧
                hi x ≤ H.regularizedStageEnd T v x.val) ∧
              Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jl) 0 a ∧
              ∃ (DO : J → Analysis.TimeInterval.RealTimeInterval)
      (SO : (x : J) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage x.val).Carrier))
      (alphaO : (x : J) → ℝ → (H.stage x.val).Carrier) (lowO highO : J → ℝ),
      ((∀ x, IsSolutionOn (SO x) (DO x)) ∧
      (∀ x t, (SO x).metric t = H.stageMetric x.val t) ∧
      (∀ x, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (alphaO x)) ∧
      (∀ x, ∀ r ∈ Icc (lo x) (hi x), alphaO x =ᶠ[𝓝 r] gamma x) ∧
      (∀ x, EqOn (alphaO x) (gamma x) (Icc (lo x) (hi x))) ∧
      (∀ x, IsLRegularizedGeodesicOn (SO x) (DO x) T (alphaO x) (Icc (lo x) (hi x))) ∧
      (∀ x, lowO x < lo x ∧ hi x < highO x) ∧
      (∀ x, ∀ r ∈ Ioo (lowO x) (highO x), T - r ^ (2 : ℕ) ∈ (DO x).regular) ∧
      (∀ x, EqOn (lRegularizedLagrangian (SO x) T (alphaO x))
        (H.stageRegularizedLagrangian x.val T (gamma x)) (Icc (lo x) (hi x))) ∧
      (∀ x, lRegularizedAction (SO x) T (alphaO x) (lo x) (hi x) =
        H.stageRegularizedAction x.val T (gamma x) (lo x) (hi x)) ∧
      (∀ x (weight : ℝ → ℝ),
        (∫ r in (lo x)..(hi x), weight r * lRegularizedLagrangian (SO x) T (alphaO x) r) =
          ∫ r in (lo x)..(hi x), weight r * H.stageRegularizedLagrangian x.val T (gamma x) r)) ∧
    let DS : E → Analysis.TimeInterval.RealTimeInterval := fun i =>
      Analysis.TimeInterval.RealTimeInterval.closed (C i) (D i) ((hCs i).trans (hsD i)).le;
    let Tag := Fin (N + 1) ⊕ (Fin N ⊕ Fin 1);
    let M0 : Tag → Type u := PieceCarrier H first last j e (fun k => W (e k));
    let D0 : Tag → Analysis.TimeInterval.RealTimeInterval := Sum.elim (fun k => DO (j k))
      (Sum.elim (fun k => DS (e k)) (fun _ => DT));
    let S0 : (k : Tag) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M0 k) :=
      Sum.rec (fun k => SO (j k)) (Sum.rec (fun k => SS (e k)) (fun _ => ST));
    let alpha0 : (k : Tag) → ℝ → M0 k :=
      Sum.rec (fun k => alphaO (j k)) (Sum.rec (fun k => alphaS (e k)) (fun _ => alphaT));
    let Q := interleavedPieceEquiv N;
    let M : Fin (2 * N + 2) → Type u := fun i => M0 (Q.symm i);
    let Dpiece : Fin (2 * N + 2) → Analysis.TimeInterval.RealTimeInterval := fun i => D0 (Q.symm i);
    let S : (i : Fin (2 * N + 2)) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M i) :=
      fun i => S0 (Q.symm i);
    let alpha : (i : Fin (2 * N + 2)) → ℝ → M i := fun i => alpha0 (Q.symm i);
    let lowFlat : Fin (2 * N + 2) → ℝ := fun i =>
      Sum.elim (fun k => lowO (j k))
        (Sum.elim (fun k => lowS (e k)) (fun _ => lowT)) (Q.symm i);
    let highFlat : Fin (2 * N + 2) → ℝ := fun i =>
      Sum.elim (fun k => highO (j k))
        (Sum.elim (fun k => highS (e k)) (fun _ => highT)) (Q.symm i);
      (∀ i, IsSolutionOn (S i) (Dpiece i)) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (alpha i)) ∧
      (∀ i, lowFlat i < s i.castSucc ∧ s i.succ < highFlat i) ∧
      (∀ i r, r ∈ Ioo (lowFlat i) (highFlat i) → T - r ^ (2 : ℕ) ∈ (Dpiece i).regular) ∧
      (∀ i, IsLRegularizedGeodesicOn (S i) (Dpiece i) T (alpha i) (Icc (s i.castSucc) (s i.succ))) ∧
    ∃ Phi : (i : Fin (2 * N + 1)) →
      PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (M i.castSucc) (M i.succ) ∞,
      (∀ i : Fin (2 * N + 1),
        let r := s i.castSucc.succ;
        alpha i.castSucc r ∈ (Phi i).source ∧
        Phi i (alpha i.castSucc r) = alpha i.succ r ∧
        (Phi i : M i.castSucc → M i.succ) ∘ alpha i.castSucc =ᶠ[𝓝 r] alpha i.succ ∧
        (∀ x ∈ (Phi i).source, ∀ V W : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
          ((S i.castSucc).metric (T - r ^ (2 : ℕ))).inner x V W =
            ((S i.succ).metric (T - r ^ (2 : ℕ))).inner (Phi i x)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i : M i.castSucc → M i.succ) x V)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i : M i.castSucc → M i.succ) x W)) ∧
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i : M i.castSucc → M i.succ)
          (alpha i.castSucc r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alpha i.castSucc) r) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
            DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alpha i.succ) r ∧
        (S i.castSucc).scalar (T - r ^ (2 : ℕ)) (alpha i.castSucc r) =
          (S i.succ).scalar (T - r ^ (2 : ℕ)) (alpha i.succ r) ∧
        lRegularizedLagrangian (S i.castSucc) T (alpha i.castSucc) r =
          lRegularizedLagrangian (S i.succ) T (alpha i.succ) r) ∧
      ∀ (P : Type uP) (f : (i : Fin (2 * N + 2)) → P × ℝ → M i),
    let g := (Equiv.piCongrLeft' (fun k => P × ℝ → M0 k) Q).symm f;
    let ordinary : (x : J) → P × ℝ → (H.stage x.val).Carrier :=
      (Equiv.piCongrLeft' (fun x : J => P × ℝ → (H.stage x.val).Carrier) j.symm).symm
        (fun k => g (.inl k));
    let survivor : (i : E) → P × ℝ → W i :=
      (Equiv.piCongrLeft' (fun i : E => P × ℝ → W i) e.symm).symm
        (fun k => g (.inr (.inl k)));
    let tail : P × ℝ → (H.stage first).Carrier := g (.inr (.inr 0));
      ∀ z : P,
        (∀ i : Fin (2 * N + 1),
          f i.castSucc (z, s i.castSucc.succ) ∈ (Phi i).source ∧
          Phi i (f i.castSucc (z, s i.castSucc.succ)) =
            f i.succ (z, s i.succ.castSucc)) →
        (∀ i, ordinary (jn i) (z, hi (jn i)) = FC i (survivor i (z, hi (jn i))).val) ∧
        (∀ i, ordinary (jo i) (z, lo (jo i)) = (survivor i (z, lo (jo i))).val.val) ∧
        ordinary jf (z, hi jf) = tail (z, hi jf) := by
  classical
  intro J E jo jn jf jl N
  have hres0 := H.exists_physical_collar_reserve_of_attained_action first last hle hv
    hupper hpast hscalar gamma hgammaAC hgammaInt hgammaNodes hmin hC1Atv hcross
  obtain ⟨DT, ST, b, lowT, highT, alphaT, htailData1⟩ := hres0
  obtain ⟨hST, hmetricT, hb0, hbv, hmb, hlowT, hhighT, hregT, htailData2⟩ := htailData1
  obtain ⟨hsmT, hgeoT, hcenterT, hGermT, hvalueT, hvelocityT, hactionT, hres1⟩ := htailData2
  obtain ⟨C, D, hCs, hsD, W, FC, SS, hcollarData⟩ := hres1
  obtain ⟨hold, hnew, c0, d0, eta, hraw, hres2⟩ := hcollarData
  obtain ⟨j, e, c, d, a0, hreserveData1⟩ := hres2
  obtain ⟨hj0, hjLast, hjEvent, ha0, ha0b, hreserveData2⟩ := hreserveData1
  obtain ⟨hcollar, hstart, hend, hpositive, hpieces⟩ := hreserveData2
  have hSS := fun i : E => (hraw i).2.2.2.2.2.1
  have hmetricOld := fun i : E => (hraw i).2.2.2.2.2.2.2.1
  have hmetricNew := fun i : E => (hraw i).2.2.2.2.2.2.2.2.1
  have hrawPhysical := fun i : E => (hraw i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hACeta := fun i : E => (hraw i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGeoeta := fun i : E => (hraw i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hProjNew := fun i : E => (hraw i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hProjOld := fun i : E => (hraw i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hInteta := fun i : E => (hraw i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsurvivorCut (i : E) : 0 ≤ c i ∧
      c i < Real.sqrt (T - H.time i.val.succ) ∧
      Real.sqrt (T - H.time i.val.succ) < d i ∧ Icc (c i) (d i) ⊆ Ioo (c0 i) (d0 i) := by
    rcases hcollar i with ⟨hac, hcw, hwd, _, hsub⟩
    exact ⟨(ha0.trans hac).le, hcw, hwd, hsub⟩
  have hsurv0 := H.exists_smooth_prefix_survivor_representatives first last last le_rfl
    gamma T C D hCs hsD W FC SS hold hnew c0 d0 c d eta hSS hmetricOld hmetricNew
    hACeta hInteta hGeoeta hProjNew hProjOld hsurvivorCut hrawPhysical
  obtain ⟨lowS, highS, alphaS, hsurvivorData⟩ := hsurv0
  have hmarginS := hsurvivorData.1
  have hregS := hsurvivorData.2.1
  have hsmS := hsurvivorData.2.2.1
  have hgeoS := hsurvivorData.2.2.2.2.1
  have hGermNew := hsurvivorData.2.2.2.2.2.2.2.1
  have hGermOld := hsurvivorData.2.2.2.2.2.2.2.2.1
  refine ⟨DT, ST, b, lowT, highT, alphaT, hST, hmetricT, hb0, hbv, hmb,
    hlowT, hhighT, hregT, hsmT, hgeoT, hcenterT, hGermT, hvalueT, hvelocityT,
    hactionT, ?_⟩
  refine ⟨C, D, hCs, hsD, W, FC, SS, hold, hnew, c0, d0, eta, hraw, ?_⟩
  refine ⟨j, e, c, d, a0, hj0, hjLast, hjEvent, ha0, ha0b, hcollar, hstart,
    hend, hpositive, ?_⟩
  refine ⟨lowS, highS, alphaS, hsurvivorData, ?_⟩
  intro a ha
  have hpieceData0 := hpieces a ha
  obtain ⟨lo, hi, s, hpieceData1⟩ := hpieceData0
  obtain ⟨hs, hs0, hsv, hsb, hsO, hsS, hpieceData2⟩ := hpieceData1
  obtain ⟨hlo, hhi, hjoin, hgap, hupperCut, hboundsCut, hprefixAC⟩ := hpieceData2
  have hupperClosed : T ∈ Icc (H.time last) (H.stageEndTime last) :=
    ⟨hupper.1.le, hupper.2⟩
  have hscalarClock : ∀ x : J,
      ∀ r ∈ Ioo (H.regularizedStageStart T 0 x.val) (H.regularizedStageEnd T v x.val),
      ∀ y : (H.stage x.val).Carrier,
        -B ≤ metricScalarAt (H.stageMetric x.val (T - r ^ (2 : ℕ))) y := by
    intro x r hr y
    exact hscalar x.val (T - r ^ (2 : ℕ)) (H.mapsTo_regularizedStage_Ioo T 0 v x.val hr) y
  have hord0 := H.exists_smooth_prefix_stage_representatives first last hle hv
    hupperClosed hpast hscalarClock gamma hgammaAC hgammaInt hgammaNodes hmin last le_rfl
    lo hi (fun x => ⟨(hgap x).1, (hgap x).2.1.le, (hgap x).2.2⟩)
  obtain ⟨DO, SO, alphaO, lowO, highO, hordinaryData⟩ := hord0
  have hSO := hordinaryData.1
  have hmetricO := hordinaryData.2.1
  have hsmO := hordinaryData.2.2.1
  have hGermO := hordinaryData.2.2.2.1
  have hgeoO := hordinaryData.2.2.2.2.2.1
  have hmarginO := hordinaryData.2.2.2.2.2.2.1
  have hregO := hordinaryData.2.2.2.2.2.2.2.1
  refine ⟨lo, hi, s, hs, hs0, hsv, hsb, hsO, hsS, hlo, hhi, hjoin, hgap,
    hupperCut, hboundsCut, hprefixAC, ?_⟩
  refine ⟨DO, SO, alphaO, lowO, highO, hordinaryData, ?_⟩
  intro DS Tag M0 D0 S0 alpha0 Q M Dpiece S alpha lowFlat highFlat
  have hbounds (x : J) : H.regularizedStageStart T 0 x.val ≤ lo x ∧ lo x ≤ hi x ∧
      hi x ≤ H.regularizedStageEnd T v x.val :=
    ⟨(hgap x).1.le, (hgap x).2.1.le, (hgap x).2.2.le⟩
  have hstrict (i : E) : hi (jn i) < Real.sqrt (T - H.time i.val.succ) ∧
      Real.sqrt (T - H.time i.val.succ) < lo (jo i) := by
    rw [(hjoin i).1, (hjoin i).2]
    exact ⟨(hcollar i).2.1, (hcollar i).2.2.1⟩
  have hphysical (i : E) (r : ℝ) (hr : r ∈ Icc (hi (jn i)) (lo (jo i))) :
      T - r ^ (2 : ℕ) ∈ Ioo (C i) (D i) := by
    rw [(hjoin i).1, (hjoin i).2] at hr
    exact hrawPhysical i r (Ioo_subset_Icc_self ((hcollar i).2.2.2.2 hr))
  have hGermNew' (i : E) : ((fun z : W i => FC i z.val) ∘ alphaS i)
      =ᶠ[𝓝 (hi (jn i))] gamma (jn i) := by
    have h := hGermNew i
    rw [← (hjoin i).1] at h
    exact h
  have hGermOld' (i : E) : ((fun z : W i => z.val.val) ∘ alphaS i)
      =ᶠ[𝓝 (lo (jo i))] gamma (jo i) := by
    have h := hGermOld i
    rw [← (hjoin i).2] at h
    exact h
  have hOL (k : Fin (N + 1)) : s (Q (.inl k)).castSucc = lo (j k) := (hsO k).1
  have hOR (k : Fin (N + 1)) : s (Q (.inl k)).succ = hi (j k) := (hsO k).2
  have hSL (k : Fin N) : s (Q (.inr (.inl k))).castSucc = hi (jn (e k)) :=
    (hsS k).1.trans (hjoin (e k)).1.symm
  have hSR (k : Fin N) : s (Q (.inr (.inl k))).succ = lo (jo (e k)) :=
    (hsS k).2.trans (hjoin (e k)).2.symm
  have hjn (k : Fin N) : j k.castSucc = jn (e k) := (hjEvent k).1
  have hjo (k : Fin N) : j k.succ = jo (e k) := (hjEvent k).2
  have hc (i : E) : 0 ≤ hi (jn i) :=
    (Real.sqrt_nonneg _).trans ((hbounds (jn i)).1.trans (hbounds (jn i)).2.1)
  have hjoins0 := fun i : E =>
    H.exists_smooth_survivor_directed_joins i.val
      ((H.time_strictMono.monotone i.property.2).trans hupperClosed.1) (hc i)
      (hstrict i).1 (hstrict i).2 (W i) (FC i) (SS i) (SO (jn i)) (SO (jo i))
      (hold i) (hnew i) (hmetricO (jn i)) (hmetricO (jo i)) (hmetricOld i) (hmetricNew i)
      (hphysical i _ ⟨le_rfl, ((hstrict i).1.trans (hstrict i).2).le⟩)
      (hphysical i _ ⟨((hstrict i).1.trans (hstrict i).2).le, le_rfl⟩)
      (alphaS i) (alphaO (jn i)) (gamma (jn i)) (alphaO (jo i)) (gamma (jo i))
      ((hsmS i).mdifferentiableAt (by simp)) ((hsmS i).mdifferentiableAt (by simp))
      (hGermNew' i) (hGermOld' i)
      (hGermO (jn i) _ ⟨(hbounds (jn i)).2.1, le_rfl⟩)
      (hGermO (jo i) _ ⟨le_rfl, (hbounds (jo i)).2.1⟩)
  choose Fn0 Fo0 hEqN0 hEqO0 hgeomN0 hgeomO0 using hjoins0
  have hN (i : E) (x : J) (hx : x = jn i) (r : ℝ) (hr : r = hi (jn i)) :
      ∃ F : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W i) (H.stage x.val).Carrier ∞,
        EqOn (fun z : W i => cast (congrArg (fun x : J => (H.stage x.val).Carrier) hx.symm)
          (FC i z.val)) F F.source ∧
        (alphaO x) r ∈ F.symm.source ∧
        (F.symm : _ → _) ∘ (alphaO x) =ᶠ[𝓝 r] (alphaS i) ∧
        (∀ y ∈ F.symm.source, ∀ V W : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          ((SO x).metric (T - r ^ (2 : ℕ))).inner y V W =
            ((SS i).metric (T - r ^ (2 : ℕ))).inner (F.symm y)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.symm : _ → _) y V)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.symm : _ → _) y W)) ∧
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.symm : _ → _) ((alphaO x) r)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alphaO x) r) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
            DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alphaS i) r ∧
        (SO x).scalar (T - r ^ (2 : ℕ)) ((alphaO x) r) =
          (SS i).scalar (T - r ^ (2 : ℕ)) ((alphaS i) r) ∧
        lRegularizedLagrangian (SO x) T (alphaO x) r =
          lRegularizedLagrangian (SS i) T (alphaS i) r := by
    subst x
    subst r
    exact ⟨Fn0 i, hEqN0 i, hgeomN0 i⟩
  have hO (i : E) (x : J) (hx : x = jo i) (r : ℝ) (hr : r = lo (jo i)) :
      ∃ F : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W i) (H.stage x.val).Carrier ∞,
        EqOn (fun z : W i => cast (congrArg (fun x : J => (H.stage x.val).Carrier) hx.symm)
          z.val.val) F F.source ∧
        (alphaS i) r ∈ F.source ∧
        (F : _ → _) ∘ (alphaS i) =ᶠ[𝓝 r] (alphaO x) ∧
        (∀ y ∈ F.source, ∀ V W : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          ((SS i).metric (T - r ^ (2 : ℕ))).inner y V W =
            ((SO x).metric (T - r ^ (2 : ℕ))).inner (F y)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F : _ → _) y V)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F : _ → _) y W)) ∧
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F : _ → _) ((alphaS i) r)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alphaS i) r) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
            DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (alphaO x) r ∧
        (SS i).scalar (T - r ^ (2 : ℕ)) ((alphaS i) r) =
          (SO x).scalar (T - r ^ (2 : ℕ)) ((alphaO x) r) ∧
        lRegularizedLagrangian (SS i) T (alphaS i) r =
          lRegularizedLagrangian (SO x) T (alphaO x) r := by
    subst x
    subst r
    exact ⟨Fo0 i, hEqO0 i, hgeomO0 i⟩
  have hnewJoins := fun k : Fin N => hN (e k) (j k.castSucc) (hjn k)
    (s (interleavedPieceEquiv N (.inr (.inl k))).castSucc) (hSL k)
  choose Fn hEqn hgeomNew using hnewJoins
  have holdJoins := fun k : Fin N => hO (e k) (j k.succ) (hjo k)
    (s (interleavedPieceEquiv N (.inr (.inl k))).succ) (hSR k)
  choose Fo hEqo hgeomOld using holdJoins
  have htail : alphaO jf =ᶠ[𝓝 (hi jf)] alphaT :=
    (hGermO jf (hi jf) ⟨(hbounds jf).2.1, le_rfl⟩).trans (by
      have h := hGermT.symm
      rw [← hhi] at h
      exact h)
  have hTL : s (Fin.last (2 * N + 1)).castSucc = hi jf := hsb.trans hhi.symm
  have hTLlit : s ⟨2 * N + 1, smoothCollar_tailIndex_lt N⟩ = hi jf := hTL
  let newProjection (k : Fin N) (z : W (e k)) : (H.stage (j k.castSucc).val).Carrier :=
    cast (congrArg (fun x : J => (H.stage x.val).Carrier) (hjn k).symm) (FC (e k) z.val)
  let oldProjection (k : Fin N) (z : W (e k)) : (H.stage (j k.succ).val).Carrier :=
    cast (congrArg (fun x : J => (H.stage x.val).Carrier) (hjo k).symm) z.val.val
  have hjfirst : (j (Fin.last N)).val = first := congrArg Subtype.val hjLast
  have hinterleavedJoins := H.exists_interleaved_joins first last
    j e hjfirst (fun k => W (e k))
    (fun k => SO (j k)) (fun k => SS (e k)) ST (hmetricO (j (Fin.last N))) hmetricT
    (fun k => alphaO (j k)) (fun k => alphaS (e k)) alphaT T s Fn Fo
    newProjection oldProjection hEqn hEqo
    (by
      have heq : HEq (hjfirst ▸ alphaO (j (Fin.last N))) (alphaO jf) :=
        eqRec_heq_iff.mpr (congr_arg_heq alphaO hjLast)
      rw [eq_of_heq heq]
      rw [← hTLlit] at htail
      exact htail) hgeomNew hgeomOld
  obtain ⟨Phi, hPhi, _, _, _, hcompat⟩ := hinterleavedJoins
  have hqTail : Q (.inr (.inr 0)) = Fin.last (2 * N + 1) :=
    (interleavedPieceEquiv_values N).2.2
  let low0 : Tag → ℝ := Sum.elim (fun k => lowO (j k))
    (Sum.elim (fun k => lowS (e k)) (fun _ => lowT))
  let high0 : Tag → ℝ := Sum.elim (fun k => highO (j k))
    (Sum.elim (fun k => highS (e k)) (fun _ => highT))
  have hSol0 (k : Tag) : IsSolutionOn (S0 k) (D0 k) := by
    rcases k with k | (k | k)
    · exact hSO (j k)
    · exact hSS (e k)
    · exact hST
  have hsm0 (k : Tag) : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (alpha0 k) := by
    rcases k with k | (k | k)
    · exact hsmO (j k)
    · exact hsmS (e k)
    · exact hsmT
  have hlo0 (k : Tag) : low0 k < s (Q k).castSucc := by
    rcases k with k | (k | k)
    · simpa only [low0, Sum.elim, hOL] using (hmarginO (j k)).1
    · change lowS (e k) < s (Q (.inr (.inl k))).castSucc
      rw [hSL, (hjoin (e k)).1]
      exact (hmarginS (e k)).1
    · have hk : k = 0 := Subsingleton.elim _ _
      subst k
      change lowT < s (Q (.inr (.inr 0))).castSucc
      rw [hqTail, hTL, hhi]
      exact hlowT
  have hhi0 (k : Tag) : s (Q k).succ < high0 k := by
    rcases k with k | (k | k)
    · simpa only [high0, Sum.elim, hOR] using (hmarginO (j k)).2
    · change s (Q (.inr (.inl k))).succ < highS (e k)
      rw [hSR, (hjoin (e k)).2]
      exact (hmarginS (e k)).2
    · have hk : k = 0 := Subsingleton.elim _ _
      subst k
      change s (Q (.inr (.inr 0))).succ < highT
      rw [hqTail, Fin.succ_last, hsv]
      exact hhighT
  have hreg0 (k : Tag) : ∀ r ∈ Ioo (low0 k) (high0 k), T - r ^ (2 : ℕ) ∈ (D0 k).regular := by
    rcases k with k | (k | k)
    · exact hregO (j k)
    · exact hregS (e k)
    · exact hregT
  have hgeo0 (k : Tag) : IsLRegularizedGeodesicOn (S0 k) (D0 k) T (alpha0 k)
      (Icc (s (Q k).castSucc) (s (Q k).succ)) := by
    rcases k with k | (k | k)
    · intro r hr
      rw [hOL, hOR] at hr
      exact hgeoO (j k) r hr
    · intro r hr
      rw [hSL, hSR, (hjoin (e k)).1, (hjoin (e k)).2] at hr
      exact hgeoS (e k) r hr
    · have hk : k = 0 := Subsingleton.elim _ _
      subst k
      change IsLRegularizedGeodesicOn ST DT T alphaT
        (Icc (s (Q (.inr (.inr 0))).castSucc) (s (Q (.inr (.inr 0))).succ))
      rw [hqTail, hTL, hhi, Fin.succ_last, hsv]
      exact hgeoT
  refine ⟨(fun i => hSol0 (Q.symm i)), (fun i => hsm0 (Q.symm i)), ?_,
    (fun i => hreg0 (Q.symm i)), ?_, Phi, hPhi, ?_⟩
  · intro i
    constructor
    · simpa only [Q.apply_symm_apply] using hlo0 (Q.symm i)
    · simpa only [Q.apply_symm_apply] using hhi0 (Q.symm i)
  · intro i
    simpa only [Q.apply_symm_apply] using hgeo0 (Q.symm i)
  · intro P f g ordinary survivor tail z hf
    let f0 : (i : Fin (2 * N + 2)) → ℝ → ℝ → M i := fun i _ r => f i (z, r)
    let g0 := (Equiv.piCongrLeft' (fun k => ℝ → ℝ → M0 k) Q).symm f0
    have hg0eq (i : Fin (2 * N + 2)) : g0 (Q.symm i) = f0 i :=
      Equiv.piCongrLeft'_symm_apply_apply _ _ _ _
    have hgeq (i : Fin (2 * N + 2)) : g (Q.symm i) = f i :=
      Equiv.piCongrLeft'_symm_apply_apply _ _ _ _
    have hg0 (k : Tag) (r : ℝ) : g0 k 0 r = g k (z, r) := by
      obtain ⟨i, rfl⟩ := Q.symm.surjective k
      rw [hg0eq, hgeq]
    obtain ⟨hN, hO, hT⟩ := hcompat f0 0 (fun i => hf i)
    have hOeq (k) : ordinary (j k) = g (.inl k) :=
      Equiv.piCongrLeft'_symm_apply_apply _ _ _ _
    have hSeq (k) : survivor (e k) = g (.inr (.inl k)) :=
      Equiv.piCongrLeft'_symm_apply_apply _ _ _ _
    change (∀ k : Fin N,
      newProjection k (g0 (.inr (.inl k)) 0 (s ⟨2 * k.val + 1, smoothCollar_newIndex_lt k⟩)) =
        g0 (.inl k.castSucc) 0 (s ⟨2 * k.val + 1, smoothCollar_newIndex_lt k⟩)) at hN
    change (∀ k : Fin N,
      oldProjection k (g0 (.inr (.inl k)) 0 (s ⟨2 * k.val + 2, smoothCollar_oldIndex_lt k⟩)) =
        g0 (.inl k.succ) 0 (s ⟨2 * k.val + 2, smoothCollar_oldIndex_lt k⟩)) at hO
    change HEq (g0 (.inl (Fin.last N)) 0 (s ⟨2 * N + 1, smoothCollar_tailIndex_lt N⟩))
      (g0 (.inr (.inr 0)) 0 (s ⟨2 * N + 1, smoothCollar_tailIndex_lt N⟩)) at hT
    simp only [hg0] at hN hO hT
    refine ⟨?_, ?_, ?_⟩
    · intro i
      obtain ⟨k, rfl⟩ := e.surjective i
      have hh := (heq_of_eq (hN k)).symm.trans (cast_heq _ _)
      change HEq (g (.inl k.castSucc) (z, s ⟨2 * k.val + 1, smoothCollar_newIndex_lt k⟩))
        (FC (e k) (g (.inr (.inl k)) (z, s ⟨2 * k.val + 1, smoothCollar_newIndex_lt k⟩)).val) at hh
      have hc : s ⟨2 * k.val + 1, smoothCollar_newIndex_lt k⟩ = hi (jn (e k)) := hSL k
      rw [hc, ← hOeq, ← hSeq] at hh
      exact eq_of_heq ((congr_arg_heq
        (fun x => ordinary x (z, hi (jn (e k)))) (hjn k).symm).trans hh)
    · intro i
      obtain ⟨k, rfl⟩ := e.surjective i
      have hh := (heq_of_eq (hO k)).symm.trans (cast_heq _ _)
      change HEq (g (.inl k.succ) (z, s ⟨2 * k.val + 2, smoothCollar_oldIndex_lt k⟩))
        ((g (.inr (.inl k)) (z, s ⟨2 * k.val + 2, smoothCollar_oldIndex_lt k⟩)).val.val) at hh
      have hc : s ⟨2 * k.val + 2, smoothCollar_oldIndex_lt k⟩ = lo (jo (e k)) := hSR k
      rw [hc, ← hOeq, ← hSeq] at hh
      exact eq_of_heq ((congr_arg_heq
        (fun x => ordinary x (z, lo (jo (e k)))) (hjo k).symm).trans hh)
    · have hh := hT
      change HEq (g (.inl (Fin.last N)) (z, s ⟨2 * N + 1, smoothCollar_tailIndex_lt N⟩))
        (tail (z, s ⟨2 * N + 1, smoothCollar_tailIndex_lt N⟩)) at hh
      rw [hTLlit, ← hOeq] at hh
      exact eq_of_heq ((congr_arg_heq
        (fun x => ordinary x (z, hi jf)) hjLast.symm).trans hh)

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open _root_.Bundle Set Filter _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.RicciFlow.Perelman
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators Interval

universe u

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_physical_cost_upper_support_of_attained_action
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T B v : ℝ} (hv : 0 < v)
    (hupper : T ∈ Ioc (H.time last) (H.stageEndTime last))
    (hpast : T - v ^ (2 : ℕ) ∈ Ioo (H.time first) (H.stageEndTime first))
    (hscalar : ∀ j (t : ℝ), t ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j t) x)
    (gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hgammaAC : ∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val))
    (hgammaInt : ∀ j,
      IntervalIntegrable (H.stageRegularizedLagrangian j.val T (gamma j)) volume
        (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val))
    (hgammaNodes : ∀ (i : Fin H.eventCount)
      (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (hmin : H.regularizedExtendedAction first last T B 0 v gamma =
      H.regularizedCost first last hle T B 0 v
        (gamma ⟨last, hle, le_rfl⟩ 0) (gamma ⟨first, le_rfl, hle⟩ v))
    (hC1Atv : ContMDiffAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1
      (gamma ⟨first, le_rfl, hle⟩) v)
    (hcross : ∀ (i : Fin H.eventCount)
      (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      (H.event i).RegularCrossing
        (gamma ⟨i.castSucc, hf, i.castSucc_le_succ.trans hl⟩
          (Real.sqrt (T - H.time i.succ)))
        (gamma ⟨i.succ, hf.trans i.castSucc_le_succ, hl⟩
          (Real.sqrt (T - H.time i.succ))))
    {etaError : ℝ} (hetaError : 0 < etaError) :
    let jf : H.StageInterval first last := ⟨first, le_rfl, hle⟩;
    let jl : H.StageInterval first last := ⟨last, hle, le_rfl⟩;
    let q := gamma jf v;
    let Loriginal := ∑ x : H.StageInterval first last,
      H.stageRegularizedAction x.val T (gamma x)
        (H.regularizedStageStart T 0 x.val) (H.regularizedStageEnd T v x.val);
    let gOriginal := H.stageMetric first (T - v ^ (2 : ℕ));
    let Vorig : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (gamma jf) v;
    let Roriginal := metricScalarAt gOriginal q;
    ∃ (U : Set ((H.stage first).Carrier × ℝ)) (F : (H.stage first).Carrier × ℝ → ℝ),
      IsOpen U ∧ (q, v) ∈ U ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U ∧
      F (q, v) = Loriginal ∧
      H.regularizedCost first last hle T B 0 v (gamma jl 0) q = (F (q, v) : WithTop ℝ) ∧
      (∀ z ∈ U, H.regularizedCost first last hle T B 0 z.2 (gamma jl 0) z.1 ≤
        (F z : WithTop ℝ)) ∧
      gradientFun gOriginal (fun y => F (y, v)) q = Vorig ∧
      HasDerivAt (fun w => F (q, w))
        (2 * v ^ (2 : ℕ) * Roriginal - (1 / 2 : ℝ) * gOriginal.inner q Vorig Vorig) v ∧
      laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => F (y, v)) q <
        3 / v - v * Roriginal - Loriginal / (2 * v ^ (2 : ℕ)) +
          gOriginal.inner q Vorig Vorig / (4 * v) + etaError / (2 * v) ∧
    let Omega : Set ((H.stage first).Carrier × ℝ) :=
      {z | z.2 < T ∧ z.2 ∈ Ioo (H.time first) (H.stageEndTime first) ∧
        (z.1, Real.sqrt (T - z.2)) ∈ U};
    let Aphys : (H.stage first).Carrier × ℝ → ℝ :=
      fun z => 2 * Real.sqrt (T - z.2) * F (z.1, Real.sqrt (T - z.2));
    IsOpen Omega ∧ (q, T - v ^ (2 : ℕ)) ∈ Omega ∧
      ContMDiffOn (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 Aphys Omega ∧
      Aphys (q, T - v ^ (2 : ℕ)) = 2 * v * Loriginal ∧
      (∀ z ∈ Omega, ∃ cost : ℝ,
        H.regularizedCost first last hle T B 0 (Real.sqrt (T - z.2))
          (gamma jl 0) z.1 = (cost : WithTop ℝ) ∧
        2 * Real.sqrt (T - z.2) * cost ≤ Aphys z) ∧
      H.regularizedCost first last hle T B 0
        (Real.sqrt (T - (T - v ^ (2 : ℕ)))) (gamma jl 0) q = (Loriginal : WithTop ℝ) ∧
      gradientFun gOriginal (fun y => Aphys (y, T - v ^ (2 : ℕ))) q = (2 * v) • Vorig ∧
      HasDerivAt (fun t => Aphys (q, t))
        (-Loriginal / v - 2 * v ^ (2 : ℕ) * Roriginal + gOriginal.inner q Vorig Vorig / 2)
        (T - v ^ (2 : ℕ)) ∧
      laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => Aphys (y, T - v ^ (2 : ℕ))) q =
        2 * v * laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => F (y, v)) q ∧
      -6 - etaError < deriv (fun t => Aphys (q, t)) (T - v ^ (2 : ℕ)) -
        laplacian (leviCivitaConnection gOriginal) gOriginal (fun y => Aphys (y, T - v ^ (2 : ℕ))) q := by
  classical
  intro jf jl q Loriginal gOriginal Vorig Roriginal
  let J := H.StageInterval first last
  let E := {i : Fin H.eventCount // first ≤ i.castSucc ∧ i.succ ≤ last}
  let jo (i : E) : J := ⟨i.val.castSucc, i.property.1,
    i.val.castSucc_le_succ.trans i.property.2⟩
  let jn (i : E) : J := ⟨i.val.succ,
    i.property.1.trans i.val.castSucc_le_succ, i.property.2⟩
  let N := last.val - first.val
  let P := Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) → ℝ
  let basis : Module.Basis (Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) ℝ P :=
    Pi.basisFun ℝ (Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace))
  let _ : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]⟩
  have hGeometryPacket :=
    H.exists_smooth_physical_collar_geometry_of_attained_action first last hle hv hupper hpast
      hscalar gamma hgammaAC hgammaInt hgammaNodes hmin hC1Atv hcross
  obtain ⟨DT, ST, b, lowT, highT, alphaT, hTailFacts⟩ := hGeometryPacket
  have hST := hTailFacts.1
  have hmetricT := hTailFacts.2.1
  have hbv := hTailFacts.2.2.2.1
  have hlowT := hTailFacts.2.2.2.2.2.1
  have hhighT := hTailFacts.2.2.2.2.2.2.1
  have hregT := hTailFacts.2.2.2.2.2.2.2.1
  have hgeoT := hTailFacts.2.2.2.2.2.2.2.2.2.1
  have hcenterT := hTailFacts.2.2.2.2.2.2.2.2.2.2.1
  have hvalueT := hTailFacts.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvelocityT := hTailFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCollarPacket := hTailFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear hTailFacts
  obtain ⟨C, D, hCs, hsD, W, FC, SS, hold, hnew, _c0, _d0, _lift,
      hraw, hReservePacket⟩ := hCollarPacket
  obtain ⟨j, e, c, d, a0, hReserveFacts⟩ := hReservePacket
  have hj0 := hReserveFacts.1
  have ha0 := hReserveFacts.2.2.2.1
  have hcollar := hReserveFacts.2.2.2.2.2.1
  have hSurvivorPacket := hReserveFacts.2.2.2.2.2.2.2.2.2
  obtain ⟨lowS, highS, alphaS, hsurvivorData, hpieces⟩ := hSurvivorPacket
  clear hReserveFacts
  have hSS := fun i : E => (hraw i).2.2.2.2.2.1
  have hCross := fun i : E => (hraw i).2.2.2.2.2.2.1
  have hmetricOld := fun i : E => (hraw i).2.2.2.2.2.2.2.1
  have hmetricNew := fun i : E => (hraw i).2.2.2.2.2.2.2.2.1
  have hrawPhysical := fun i : E => (hraw i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hraw
  have hmarginS := hsurvivorData.1
  have hregS := hsurvivorData.2.1
  have hgeoS := hsurvivorData.2.2.2.2.1
  have hcenterNew := hsurvivorData.2.2.2.2.2.1
  have hcenterOld := hsurvivorData.2.2.2.2.2.2.1
  clear hsurvivorData
  have hCostPacket :=
    H.exists_smooth_physical_collar_cost_support (P := P) first last hle hv hupper hpast
      B hscalar gamma hgammaInt hmin (rho := a0) (eta := etaError) ha0 hetaError
  obtain ⟨aCut, hCostFacts⟩ := hCostPacket
  have haCut := hCostFacts.1
  have haReserve := hCostFacts.2.1
  have hReceive := hCostFacts.2.2.2.2
  clear hCostFacts
  have hPiecePacket := hpieces aCut ⟨haCut, haReserve⟩
  obtain ⟨lo, hi, s, hPartitionFacts⟩ := hPiecePacket
  have hs := hPartitionFacts.1
  have hs0 := hPartitionFacts.2.1
  have hsv := hPartitionFacts.2.2.1
  have hsb := hPartitionFacts.2.2.2.1
  have hsO := hPartitionFacts.2.2.2.2.1
  have hsS := hPartitionFacts.2.2.2.2.2.1
  have hlo := hPartitionFacts.2.2.2.2.2.2.1
  have hhi := hPartitionFacts.2.2.2.2.2.2.2.1
  have hjoin := hPartitionFacts.2.2.2.2.2.2.2.2.1
  have hgap := hPartitionFacts.2.2.2.2.2.2.2.2.2.1
  have hboundsCut := hPartitionFacts.2.2.2.2.2.2.2.2.2.2.2.1
  have hprefixAC := hPartitionFacts.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOrdinaryPacket := hPartitionFacts.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear hPartitionFacts
  obtain ⟨DO, SO, alphaO, lowO, highO, hordinaryData, hgeometry⟩ := hOrdinaryPacket
  have hSO := hordinaryData.1
  have hmetricO := hordinaryData.2.1
  have hcenterO := hordinaryData.2.2.2.2.1
  have hgeoO := hordinaryData.2.2.2.2.2.1
  have hmarginO := hordinaryData.2.2.2.2.2.2.1
  have hregO := hordinaryData.2.2.2.2.2.2.2.1
  clear hordinaryData
  let DS : E → Analysis.TimeInterval.RealTimeInterval := fun i =>
    Analysis.TimeInterval.RealTimeInterval.closed (C i) (D i) ((hCs i).trans (hsD i)).le
  let Tag := Fin (N + 1) ⊕ (Fin N ⊕ Fin 1)
  let M0 : Tag → Type u := PieceCarrier H first last j e (fun k => W (e k))
  let D0 : Tag → Analysis.TimeInterval.RealTimeInterval := Sum.elim (fun k => DO (j k))
    (Sum.elim (fun k => DS (e k)) (fun _ => DT))
  let S0 : (k : Tag) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M0 k) :=
    Sum.rec (fun k => SO (j k)) (Sum.rec (fun k => SS (e k)) (fun _ => ST))
  let alpha0 : (k : Tag) → ℝ → M0 k :=
    Sum.rec (fun k => alphaO (j k)) (Sum.rec (fun k => alphaS (e k)) (fun _ => alphaT))
  let Q := interleavedPieceEquiv N
  let M : Fin (2 * N + 2) → Type u := fun i => M0 (Q.symm i)
  let Dpiece : Fin (2 * N + 2) → Analysis.TimeInterval.RealTimeInterval := fun i => D0 (Q.symm i)
  let S : (i : Fin (2 * N + 2)) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M i) :=
    fun i => S0 (Q.symm i)
  let alpha : (i : Fin (2 * N + 2)) → ℝ → M i := fun i => alpha0 (Q.symm i)
  let lowFlat : Fin (2 * N + 2) → ℝ := fun i =>
    Sum.elim (fun k => lowO (j k))
      (Sum.elim (fun k => lowS (e k)) (fun _ => lowT)) (Q.symm i)
  let highFlat : Fin (2 * N + 2) → ℝ := fun i =>
    Sum.elim (fun k => highO (j k))
      (Sum.elim (fun k => highS (e k)) (fun _ => highT)) (Q.symm i)
  obtain ⟨hS, hsmFlat, hmarginFlat, hregFlat, hgeoFlat, Phi, hPhi, hcompat⟩ := hgeometry
  have hsPos : 0 < s 0 := by simpa only [hs0] using haCut
  have hVariationPacket :=
    exists_compatible_joint_variation_of_smooth_geodesic_pieces
      (n := 2 * N + 1) S hS T alpha hsmFlat s hs hsPos lowFlat highFlat
      (fun i => (hmarginFlat i).1) (fun i => (hmarginFlat i).2) hregFlat hgeoFlat Phi
      (fun i => (hPhi i).1) (fun i => (hPhi i).2.1)
      (fun i => (hPhi i).2.2.2.1) (fun i => (hPhi i).2.2.2.2.1)
  obtain ⟨_terminalBasis, Pframe, OmegaFrame, Bframe, f, hFramePacket⟩ := hVariationPacket
  have hOmegaFrame := hFramePacket.2.2.1
  have hAdapted := hFramePacket.2.2.2.2.1
  have hONframe := hFramePacket.2.2.2.2.2.2.2.1
  have hLag := hFramePacket.2.2.2.2.2.2.2.2.1
  have hHam := hFramePacket.2.2.2.2.2.2.2.2.2.1
  have hregFrame := hFramePacket.2.2.2.2.2.2.2.2.2.2.1
  have hP := hFramePacket.2.2.2.2.2.2.2.2.2.2.2.1
  have hindexInt := hFramePacket.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hscalarJoin := hFramePacket.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlagJoin := hFramePacket.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hJointPacket := hFramePacket.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear hFramePacket
  have hf := hJointPacket.1
  have hcenter := hJointPacket.2.1
  have hfield := hJointPacket.2.2.1
  have hfirst := hJointPacket.2.2.2.1
  have hjoins := hJointPacket.2.2.2.2.1
  have hexp := hJointPacket.2.2.2.2.2.1
  have hON := hJointPacket.2.2.2.2.2.2
  clear hJointPacket
  let g := (Equiv.piCongrLeft' (fun k => P × ℝ → M0 k) Q).symm f
  let ordinary : (x : J) → P × ℝ → (H.stage x.val).Carrier :=
    (Equiv.piCongrLeft' (fun x : J => P × ℝ → (H.stage x.val).Carrier) j.symm).symm
      (fun k => g (.inl k))
  let survivor : (i : E) → P × ℝ → W i :=
    (Equiv.piCongrLeft' (fun i : E => P × ℝ → W i) e.symm).symm
      (fun k => g (.inr (.inl k)))
  let tail : P × ℝ → (H.stage first).Carrier := g (.inr (.inr 0))
  have hOeq (k) : ordinary (j k) = g (.inl k) :=
    Equiv.piCongrLeft'_symm_apply_apply _ _ _ _
  have hSeq (k) : survivor (e k) = g (.inr (.inl k)) :=
    Equiv.piCongrLeft'_symm_apply_apply _ _ _ _
  have hgeq (i : Fin (2 * N + 2)) : g (Q.symm i) = f i :=
    Equiv.piCongrLeft'_symm_apply_apply _ _ _ _
  have hOL (k : Fin (N + 1)) : s (Q (.inl k)).castSucc = lo (j k) := (hsO k).1
  have hOR (k : Fin (N + 1)) : s (Q (.inl k)).succ = hi (j k) := (hsO k).2
  have hSL (k : Fin N) : s (Q (.inr (.inl k))).castSucc = hi (jn (e k)) :=
    (hsS k).1.trans (hjoin (e k)).1.symm
  have hSR (k : Fin N) : s (Q (.inr (.inl k))).succ = lo (jo (e k)) :=
    (hsS k).2.trans (hjoin (e k)).2.symm
  have hTL : s (Fin.last (2 * N + 1)).castSucc = hi jf := hsb.trans hhi.symm
  have hTLlit : s ⟨2 * N + 1, by omega⟩ = hi jf := hTL
  have hqTail : Q (.inr (.inr 0)) = Fin.last (2 * N + 1) :=
    (interleavedPieceEquiv_values N).2.2
  have hqZero : Q (.inl 0) = 0 := rfl
  have htailIndex : Q.symm (Fin.last (2 * N + 1)) = .inr (.inr 0) := by
    rw [← hqTail, Q.symm_apply_apply]
  have hbounds (x : J) : H.regularizedStageStart T 0 x.val ≤ lo x ∧ lo x ≤ hi x ∧
      hi x ≤ H.regularizedStageEnd T v x.val :=
    ⟨(hgap x).1.le, (hgap x).2.1.le, (hgap x).2.2.le⟩
  have hgeoS' (i : E) : IsLRegularizedGeodesicOn (SS i) (Analysis.TimeInterval.RealTimeInterval.closed (C i) (D i) ((hCs i).trans (hsD i)).le) T (alphaS i)
      (Icc (hi (jn i)) (lo (jo i))) := by
    have e1 : hi (jn i) = c i := (hjoin i).1
    have e2 : lo (jo i) = d i := (hjoin i).2
    rw [e1, e2]
    exact hgeoS i
  have hgeoT' : IsLRegularizedGeodesicOn ST DT T alphaT (Icc (hi jf) v) := by
    have e : hi jf = b := hhi
    rw [e]
    exact hgeoT
  have hstrict (i : E) : hi (jn i) < Real.sqrt (T - H.time i.val.succ) ∧
      Real.sqrt (T - H.time i.val.succ) < lo (jo i) := by
    rw [(hjoin i).1, (hjoin i).2]
    exact ⟨(hcollar i).2.1, (hcollar i).2.2.1⟩
  have hphysical (i : E) (r : ℝ) (hr : r ∈ Icc (hi (jn i)) (lo (jo i))) :
      T - r ^ 2 ∈ Ioo (C i) (D i) := by
    rw [(hjoin i).1, (hjoin i).2] at hr
    exact hrawPhysical i r (Ioo_subset_Icc_self ((hcollar i).2.2.2.2 hr))
  have hc (i : E) : 0 ≤ hi (jn i) :=
    (Real.sqrt_nonneg _).trans ((hbounds (jn i)).1.trans (hbounds (jn i)).2.1)
  have hwclock (i : E) : T - (Real.sqrt (T - H.time i.val.succ)) ^ 2 = H.time i.val.succ := by
    rw [Real.sq_sqrt (sub_nonneg.mpr ((H.time_strictMono.monotone i.property.2).trans hupper.1.le))]
    ring
  have hOldHalf (i : E) (r : ℝ)
      (hr : r ∈ Ioo (Real.sqrt (T - H.time i.val.succ)) (lo (jo i))) :
      (SS i).metric (T - r ^ 2) =
        localPullMetric (H.stageMetric i.val.castSucc (T - r ^ 2))
          (fun z : W i => z.val.val) (hold i) := by
    have hpr := hphysical i r ⟨((hstrict i).1.trans hr.1).le, hr.2.le⟩
    have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hr.1.le)).mpr hr.1
    have ht : T - r ^ 2 < H.time i.val.succ := by linarith only [hsq, hwclock i]
    exact hmetricOld i _ ⟨hpr.1.le, ht⟩
  have hNewHalf (i : E) (r : ℝ)
      (hr : r ∈ Ioo (hi (jn i)) (Real.sqrt (T - H.time i.val.succ))) :
      (SS i).metric (T - r ^ 2) =
        localPullMetric (H.stageMetric i.val.succ (T - r ^ 2))
          (fun z : W i => FC i z.val) (hnew i) := by
    have hpr := hphysical i r ⟨hr.1.le, (hr.2.trans (hstrict i).2).le⟩
    have hsq := (sq_lt_sq₀ ((hc i).trans hr.1.le) (Real.sqrt_nonneg _)).mpr hr.2
    have ht : H.time i.val.succ < T - r ^ 2 := by linarith only [hsq, hwclock i]
    exact hmetricNew i _ ⟨ht.le, hpr.2.le⟩
  obtain ⟨_, _, _, _, hmap⟩ :=
    H.interleaved_flow_joint_families (P := P) first last j e (fun k => W (e k))
      (fun k => DO (j k)) (fun k => DS (e k)) DT (fun k => SO (j k))
      (fun k => SS (e k)) ST (fun k => hSO (j k)) (fun k => hSS (e k)) hST
      (fun k => alphaO (j k)) (fun k => alphaS (e k)) alphaT T s
  obtain ⟨_, _, hCenters, _⟩ := hmap f
  have hgc := hCenters hcenter
  have hOCenter (x : J) (r : ℝ) (hr : r ∈ Icc (lo x) (hi x)) :
      ordinary x (0, r) = gamma x r := by
    obtain ⟨k, rfl⟩ := j.surjective x
    rw [hOeq]
    exact ((hgc.1 k r (by
      change r ∈ Icc (s (Q (.inl k)).castSucc) (s (Q (.inl k)).succ)
      simpa only [hOL, hOR] using hr)).self_of_nhds).trans (hcenterO _ hr)
  have hSCenter (i : E) (r : ℝ) (hr : r ∈ Icc (hi (jn i)) (lo (jo i))) :
      survivor i (0, r) = alphaS i r := by
    obtain ⟨k, rfl⟩ := e.surjective i
    rw [hSeq]
    exact (hgc.2.1 k r (by
      change r ∈ Icc (s (Q (.inr (.inl k))).castSucc) (s (Q (.inr (.inl k))).succ)
      simpa only [hSL, hSR] using hr)).self_of_nhds
  have hTCenter (r : ℝ) (hr : r ∈ Icc (hi jf) v) : tail (0, r) = gamma jf r :=
    (hgc.2.2 r ⟨(le_of_eq hTLlit).trans hr.1, hr.2.trans (le_of_eq hsv.symm)⟩).self_of_nhds.trans
      (hcenterT ⟨(le_of_eq hhi.symm).trans hr.1, hr.2⟩)
  have hFirstClock : lo jl = s 0 := hlo.trans hs0.symm
  have hFirstValue (z : P) : HEq (ordinary jl (z, lo jl)) (f 0 (z, s 0)) := by
    have hidx : Q.symm 0 = .inl 0 := by rw [← hqZero, Q.symm_apply_apply]
    have heq : g (Q.symm 0) (z, s 0) = f 0 (z, s 0) := congrFun (hgeq 0) (z, s 0)
    have hpoint := (congr_arg_heq (fun k => g k (z, s 0)) hidx.symm).trans (heq_of_eq heq)
    have hOzero : HEq (ordinary jl (z, lo jl)) (ordinary (j 0) (z, lo jl)) :=
      congr_arg_heq (fun x => ordinary x (z, lo jl)) hj0.symm
    rw [hOeq, hFirstClock] at hOzero
    simpa only [hFirstClock] using hOzero.trans hpoint
  have hFirstCenter : HEq (gamma jl (lo jl)) (alpha 0 (s 0)) := by
    have hidx : Q.symm 0 = .inl 0 := by rw [← hqZero, Q.symm_apply_apply]
    have hleft : HEq (alpha 0 (s 0)) (alphaO (j 0) (s 0)) := by
      change HEq (alpha0 (Q.symm 0) (s 0)) _
      exact congr_arg_heq (fun k => alpha0 k (s 0)) hidx
    have hv := hcenterO jl (left_mem_Icc.mpr (hgap jl).2.1.le)
    have hEq : HEq (gamma jl (lo jl)) (alphaO (j 0) (s 0)) := by
      have hpoint := congr_arg_heq (fun x => alphaO x (lo jl)) hj0.symm
      rw [hFirstClock] at hpoint
      exact (heq_of_eq hv.symm).trans (by simpa only [hFirstClock] using hpoint)
    exact hEq.trans hleft.symm
  have hfix (z : P) : ordinary jl (z, lo jl) = gamma jl (lo jl) :=
    eq_of_heq ((hFirstValue z).trans ((heq_of_eq (hfirst z)).trans hFirstCenter.symm))
  have hmatches (z : P) :
      (∀ i, ordinary (jn i) (z, hi (jn i)) = FC i (survivor i (z, hi (jn i))).val) ∧
      (∀ i, ordinary (jo i) (z, lo (jo i)) = (survivor i (z, lo (jo i))).val.val) ∧
      ordinary jf (z, hi jf) = tail (z, hi jf) :=
    hcompat P f z (hjoins z)
  have hexp' := hexp
  have hON' := hON
  have hsv' : s (Fin.last (2 * N + 1 + 1)) = v := hsv
  rw [hsv'] at hexp'
  rw [hsv'] at hON'
  rw [← hgeq (Fin.last (2 * N + 1))] at hexp'
  have htailPacket (k : Tag) (hk : k = .inr (.inr 0))
      (hexpK : (fun z => g k (z, v)) =ᶠ[𝓝 (0 : P)]
        (fun z => expMap ((S0 k).metric (T - v ^ 2)) (alpha0 k v)
          (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (alpha0 k v) from Bframe z)))
      (hONK : ∀ k1 k2,
        ((S0 k).metric (T - v ^ 2)).inner (alpha0 k v)
          (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (alpha0 k v) from Bframe (Pi.single k1 1))
          (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (alpha0 k v) from Bframe (Pi.single k2 1)) =
            if k1 = k2 then 1 else 0) :
      ((fun z => tail (z, v)) =ᶠ[𝓝 (0 : P)]
        (fun z => expMap (ST.metric (T - v ^ 2)) (gamma jf v)
          (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jf v) from Bframe z))) ∧
      (∀ k1 k2, (ST.metric (T - v ^ 2)).inner (gamma jf v)
        (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jf v) from Bframe (Pi.single k1 1))
        (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jf v) from Bframe (Pi.single k2 1)) =
          if k1 = k2 then 1 else 0) := by
    subst k
    have hvalueT' : alphaT v = gamma jf v := hvalueT
    constructor
    · have h : (fun z => tail (z, v)) =ᶠ[𝓝 (0 : P)]
          (fun z => expMap (ST.metric (T - v ^ 2)) (alphaT v)
            (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (alphaT v) from Bframe z)) := hexpK
      rw [hvalueT'] at h
      exact h
    · have h : ∀ k1 k2, (ST.metric (T - v ^ 2)).inner (alphaT v)
          (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (alphaT v) from Bframe (Pi.single k1 1))
          (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (alphaT v) from Bframe (Pi.single k2 1)) =
            if k1 = k2 then 1 else 0 := hONK
      rw [hvalueT'] at h
      exact h
  obtain ⟨hexpPhysical, hONPhysical⟩ := htailPacket _ htailIndex hexp' hON'
  have hbasisON : ∀ k1 k2, (ST.metric (T - v ^ 2)).inner (gamma jf v)
      (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jf v) from Bframe (basis k1))
      (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma jf v) from Bframe (basis k2)) =
        if k1 = k2 then 1 else 0 := by
    intro k1 k2
    rw [show basis k1 = Pi.single k1 1 from Pi.basisFun_apply ℝ _ k1,
      show basis k2 = Pi.single k2 1 from Pi.basisFun_apply ℝ _ k2]
    exact hONPhysical k1 k2
  have hfield' : ∀ i k r, r ∈ Icc (s i.castSucc) (s i.succ) →
      Filter.EventuallyEq (β := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (𝓝 r)
        (fun t => (mfderiv 𝓘(ℝ, P) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun z => f i (z, t)) 0
          (basis k) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace))
        (fun t =>
          (SMul.smul ((t - s 0) / (v - s 0)) (Pframe i k t : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) := by
    intro i k r hr
    have h := hfield i k r hr
    rw [hsv'] at h
    rw [show basis k = Pi.single k 1 from Pi.basisFun_apply ℝ _ k]
    exact h
  have hindexInt' : ∀ i k, IntervalIntegrable
      (lRegularizedIndexIntegrand (S i) T (alpha i)
        (fun r => (SMul.smul ((r - s 0) / (v - s 0)) (Pframe i k r : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace))
        (fun r => (SMul.smul ((r - s 0) / (v - s 0)) (Pframe i k r : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)))
      volume
      (s i.castSucc) (s i.succ) := by
    intro i k
    have h := hindexInt i k
    rw [hsv'] at h
    exact h
  let KO : J → Set ℝ := fun x => Ioo (lowO x) (highO x)
  let KS : E → Set ℝ := fun i => Ioo (lowS i) (highS i)
  let KT : Set ℝ := Ioo lowT highT
  have hKO (x : J) : IsOpen (KO x) ∧ IsPreconnected (KO x) ∧ lo x ∈ KO x ∧ hi x ∈ KO x :=
    ⟨isOpen_Ioo, isPreconnected_Ioo,
      ⟨(hmarginO x).1, (hgap x).2.1.trans (hmarginO x).2⟩,
      ⟨(hmarginO x).1.trans (hgap x).2.1, (hmarginO x).2⟩⟩
  have hKS (i : E) : IsOpen (KS i) ∧ IsPreconnected (KS i) ∧
      hi (jn i) ∈ KS i ∧ lo (jo i) ∈ KS i := by
    rw [(hjoin i).1, (hjoin i).2]
    have hcd := (hcollar i).2.1.trans (hcollar i).2.2.1
    exact ⟨isOpen_Ioo, isPreconnected_Ioo,
      ⟨(hmarginS i).1, hcd.trans (hmarginS i).2⟩,
      ⟨(hmarginS i).1.trans hcd, (hmarginS i).2⟩⟩
  have hKT : IsOpen KT ∧ IsPreconnected KT ∧ hi jf ∈ KT ∧ v ∈ KT := by
    rw [hhi]
    exact ⟨isOpen_Ioo, isPreconnected_Ioo, ⟨hlowT, hbv.trans hhighT⟩,
      ⟨hlowT.trans hbv, hhighT⟩⟩
  have hReceivedPacket :=
    hReceive lo hi hbounds (by simpa only [hhi] using hbv)
      (by simpa only [hlo] using hprefixAC)
      W FC DO DS DT SO SS ST hold hnew j e s hs hs0 hOL hOR hSL hSR hTL hsv
      alphaO alphaS alphaT f hf hgeoO hgeoS' hgeoT' hcenter Phi
      (fun i => (hPhi i).2.2.2.1) hjoins (fun i => (hPhi i).2.2.2.2.1) hfirst
      hSO hSS hST hmetricO hmetricT hCross hOldHalf hNewHalf
      univ isOpen_univ (mem_univ _) KO KS KT hKO hKS hKT hregO hregS hregT
      (fun z _ => hfix z) (fun z _ => (hmatches z).2.1)
      (fun z _ => (hmatches z).1) (fun z _ => (hmatches z).2.2)
      hOCenter
      (fun i r hr => by
        change (survivor i (0, r)).val.val = gamma (jo i) r
        rw [hSCenter i r ⟨(hstrict i).1.le.trans hr.1, hr.2⟩]
        exact hcenterOld i (by simpa only [(hjoin i).2] using hr))
      (fun i r hr => by
        change FC i (survivor i (0, r)).val = gamma (jn i) r
        rw [hSCenter i r ⟨hr.1, hr.2.trans (hstrict i).2.le⟩]
        exact hcenterNew i (by simpa only [(hjoin i).1] using hr))
      hTCenter Bframe hexpPhysical basis hbasisON hFirstClock
      (by simpa only [hs0] using hboundsCut) Pframe hLag hHam hregFrame
      (fun i _ _ => (hsmFlat i).mdifferentiableAt (by simp)) hP
      (fun i k r hr => hAdapted i k r ((hOmegaFrame i).2.1 hr))
      (fun i k l => hONframe i (s i.succ) (right_mem_Icc.mpr
        (hs.monotone i.castSucc_le_succ)) k l)
      hindexInt' hscalarJoin hlagJoin hfield' hvelocityT
  obtain ⟨Jclock, U, psi, F, hReceivedFacts⟩ := hReceivedPacket
  have hsupport := hReceivedFacts.1
  have hjets := hReceivedFacts.2.2
  clear hReceivedFacts
  have hU := hsupport.2.2.2.2.2.1
  have hqU := hsupport.2.2.2.2.2.2.1
  have hFSmooth := hsupport.2.2.2.2.2.2.2.2.1
  have hFvalue := hsupport.2.2.2.2.2.2.2.2.2.2.1
  have hcostF := hsupport.2.2.2.2.2.2.2.2.2.2.2.1
  have hsupportNear := hsupport.2.2.2.2.2.2.2.2.2.2.2.2
  clear hsupport
  have hgradient := hjets.1
  have hclock := hjets.2.1
  have htraceApprox := hjets.2.2.2.1
  have hphysicalSupport := hjets.2.2.2.2
  clear hjets
  exact ⟨U, F, hU, hqU, hFSmooth, hFvalue, hcostF,
    (fun z hz => (hsupportNear z hz).2.2.2.2), hgradient, hclock, htraceApprox,
    hphysicalSupport⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
