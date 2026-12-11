module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.AbsoluteContinuity
public import Mathlib.Topology.Order.LeftRight
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Joining
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
public import DifferentialGeometry.Topology.Semicontinuity.Semicontinuity
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

noncomputable section

open Set Filter Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff Topology Interval

namespace DifferentialGeometry.RicciFlow.Surgery.LGeometry.Action
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem exists_contMDiff_action_lt_on_carrier
    {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    [T2Space M] [TopologicalSpace.PseudoMetrizableSpace M] {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M)) (hS : IsSolutionOn S D)
    {T u v : ℝ} (huv : u ≤ v) (α : ℝ → M)
    (hα : Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel α u v)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T α) volume u v)
    (hclock : ∀ r ∈ Icc u v, T - r ^ 2 ∈ D.carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 β ∧ β u = α u ∧ β v = α v ∧
      IntervalIntegrable (lRegularizedLagrangian S T β) volume u v ∧
      lRegularizedAction S T β u v < lRegularizedAction S T α u v + ε := by
  obtain ⟨β, hβ, hβu, hβv, hact⟩ :=
    exists_lRegularizedAction_c1_lt_of_absolutelyContinuousOnInterval
      S hS.smoothMetric ⟨hS.scalarCont⟩ T u v huv α hα hint hclock hε
  refine ⟨β, hβ, hβu, hβv, ?_, hact⟩
  have hc := lRegularizedLagrangian_continuousOn_carrier S hS β hβ
  exact (hc.comp (f := fun r : ℝ => (T, r))
    (continuous_const.prodMk continuous_id).continuousOn hclock).intervalIntegrable_of_Icc huv

namespace OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

private theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.exists_contMDiff_action_lt
    (L : G.TerminalLimitMetric) {T u v : ℝ} {α : ℝ → P.Carrier}
    (hu : 0 ≤ u) (huv : u ≤ v) (hupper : T - u ^ 2 ≤ s) (hlower : a ≤ T - v ^ 2)
    (hα : Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel α u v)
    (hterminal : T - u ^ 2 = s → α u ∈ G.terminalRegularOpen)
    (hint : IntervalIntegrable (lRegularizedLagrangian G.flow T α) volume u v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ → P.Carrier, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 β ∧ β u = α u ∧ β v = α v ∧
      IntervalIntegrable (lRegularizedLagrangian G.flow T β) volume u v ∧
      lRegularizedAction G.flow T β u v < lRegularizedAction G.flow T α u v + ε := by
  rcases huv.eq_or_lt with rfl | huv
  · exact ⟨fun _ => α u, contMDiff_const, rfl, rfl, by simp,
      by simpa only [lRegularizedAction, intervalIntegral.integral_same, zero_add] using hε⟩
  rcases hupper.lt_or_eq with hupper | hupper
  · let : TopologicalSpace.MetrizableSpace P.Carrier := Manifold.metrizableSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier
    apply exists_contMDiff_action_lt_on_carrier G.flow G.equation huv.le α hα hint ?_ hε
    intro r hr
    change a ≤ T - r ^ 2 ∧ T - r ^ 2 < s
    constructor
    · nlinarith [sq_le_sq₀ (hu.trans hr.1) (hu.trans huv.le) |>.2 hr.2]
    · nlinarith [sq_le_sq₀ hu (hu.trans hr.1) |>.2 hr.1]
  · exact L.exists_contMDiff_action_lt_of_terminal_curve hu huv hupper hlower hα
      (hterminal hupper) hint hε

end OrientedThreeStage.IncomingSlab

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : EventData.ObservedHistory.{u})

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_contMDiff_stage_action_lt_of_absolutelyContinuousOnInterval
    {first last : Fin (H.eventCount + 1)} {T u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v)
    (hupper : T - u ^ 2 ∈ H.stageDomain last) (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier)
    (hα : ∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (α j)
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))
    (hint : ∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (α j)) volume
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))
    (hnodes : ∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∃ z : (H.event i).old,
        z.val.val = α ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩
          (Real.sqrt (T - H.time i.succ)) ∧
        (H.event i).oldOutput z = α ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩
          (Real.sqrt (T - H.time i.succ)))
    (j : H.StageInterval first last) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ → (H.stage j.val).Carrier, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 β ∧
      β (H.regularizedStageStart T u j.val) = α j (H.regularizedStageStart T u j.val) ∧
      β (H.regularizedStageEnd T v j.val) = α j (H.regularizedStageEnd T v j.val) ∧
      IntervalIntegrable (H.stageRegularizedLagrangian j.val T β) volume
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) ∧
      H.stageRegularizedAction j.val T β (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) <
        H.stageRegularizedAction j.val T (α j) (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) + ε := by
  have hupper' : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) :=
    ⟨H.time_le_of_mem_stageDomain hupper, H.le_stageEndTime_of_mem_stageDomain hupper⟩
  have hb := H.regularizedStage_bounds hu huv hupper' hlower j
  have hc := H.regularizedStage_endpoint_clocks hupper' huv hu j
  rcases hb.2.1.eq_or_lt with heq | hlt
  · refine ⟨fun _ => α j (H.regularizedStageStart T u j.val), contMDiff_const, rfl, ?_, ?_, ?_⟩
    · rw [heq]
    · rw [heq]
    · simp only [EventData.ObservedHistory.stageRegularizedAction, heq, intervalIntegral.integral_same, zero_add]
      exact hε
  rcases j with ⟨j, hj⟩
  cases j using Fin.lastCases with
  | last =>
    have hlast : H.time (Fin.last H.eventCount) < H.horizon := by
      by_contra hn
      have hcollapsed : H.stageEndTime (Fin.last H.eventCount) ≤ H.time (Fin.last H.eventCount) := by
        simpa only [H.stageEndTime_last] using le_of_not_gt hn
      have horder : H.regularizedStageEnd T v (Fin.last H.eventCount) ≤
          H.regularizedStageStart T u (Fin.last H.eventCount) := by
        apply Real.sqrt_le_sqrt
        apply sub_le_sub_left
        exact (min_le_right _ _).trans (hcollapsed.trans (le_max_right _ _))
      exact (not_lt_of_ge horder) hlt
    let : TopologicalSpace.MetrizableSpace (H.stage (Fin.last H.eventCount)).Carrier :=
      Manifold.metrizableSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage (Fin.last H.eventCount)).Carrier
    have hclock (r : ℝ) (hr : r ∈ Icc (H.regularizedStageStart T u (Fin.last H.eventCount))
        (H.regularizedStageEnd T v (Fin.last H.eventCount))) :
        T - r ^ 2 ∈ (Analysis.TimeInterval.RealTimeInterval.closed (H.time (Fin.last H.eventCount)) H.horizon hlast.le).carrier := by
      have hs0 : 0 ≤ H.regularizedStageStart T u (Fin.last H.eventCount) := hu.trans hb.1
      have hr0 := hs0.trans hr.1
      have he0 := hs0.trans hb.2.1
      have hlo := le_max_right (T - v ^ 2) (H.time (Fin.last H.eventCount))
      have hhi := min_le_right (T - u ^ 2) (H.stageEndTime (Fin.last H.eventCount))
      have hcstart : T - H.regularizedStageStart T u (Fin.last H.eventCount) ^ 2 =
          min (T - u ^ 2) H.horizon := by
        simpa only [H.stageEndTime_last] using hc.1
      rw [H.stageEndTime_last] at hhi
      change H.time (Fin.last H.eventCount) ≤ T - r ^ 2 ∧ T - r ^ 2 ≤ H.horizon
      constructor
      · nlinarith [sq_le_sq₀ hr0 he0 |>.2 hr.2, hc.2]
      · nlinarith [sq_le_sq₀ hs0 hr0 |>.2 hr.1, hcstart]
    have hLagEq (γ : ℝ → (H.stage (Fin.last H.eventCount)).Carrier) :
        H.stageRegularizedLagrangian (Fin.last H.eventCount) T γ =
          lRegularizedLagrangian (H.finalSlab hlast).flow T γ :=
      funext (H.stageRegularizedLagrangian_last hlast T γ)
    obtain ⟨β, hβ, hβu, hβv, hβint, hβact⟩ :=
      exists_contMDiff_action_lt_on_carrier (H.finalSlab hlast).flow (H.finalSlab hlast).equation
        hlt.le (α ⟨Fin.last H.eventCount, hj⟩) (hα _) (by simpa only [hLagEq] using hint ⟨_, hj⟩)
        hclock hε
    refine ⟨β, hβ, hβu, hβv, ?_, ?_⟩
    · simpa only [hLagEq] using hβint
    · simpa only [H.stageRegularizedAction_last hlast] using hβact
  | cast i =>
    have hs0 : 0 ≤ H.regularizedStageStart T u i.castSucc := hu.trans hb.1
    have hStageUpper : T - (H.regularizedStageStart T u i.castSucc) ^ 2 ≤ H.time i.succ := by
      rw [hc.1, H.stageEndTime_castSucc]
      exact min_le_right _ _
    have hStageLower : H.time i.castSucc ≤ T - (H.regularizedStageEnd T v i.castSucc) ^ 2 := by
      rw [hc.2]
      exact le_max_right _ _
    have hterminal : T - (H.regularizedStageStart T u i.castSucc) ^ 2 = H.time i.succ →
        α ⟨i.castSucc, hj⟩ (H.regularizedStageStart T u i.castSucc) ∈
          (H.event i).incoming.terminalRegularOpen := by
      intro heq
      have hil : i.succ ≤ last := by
        by_contra hn
        have hlast : last = i.castSucc := by
          apply Fin.ext
          change last.val = i.val
          have hjle : i.val ≤ last.val := hj.2
          have hnot : ¬ i.val + 1 ≤ last.val := hn
          omega
        have huclock : H.regularizedStageStart T u i.castSucc = u :=
          H.regularizedStageStart_eq_of_mem_Icc hu (by simpa only [← hlast] using hupper')
        rw [huclock] at heq
        have huStrict : T - u ^ 2 < H.time i.succ := by
          exact (show T - u ^ 2 ∈ Ico (H.time i.castSucc) (H.time i.succ) from
            by simpa only [hlast, EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] using hupper).2
        exact (ne_of_lt huStrict) heq
      obtain ⟨z, hz, _⟩ := hnodes i hj.1 hil
      have hzmem := ((H.event i).oldTerminal z).property
      rw [(H.event i).oldTerminal_eq z, hz] at hzmem
      simpa only [H.regularizedStageStart_castSucc_eq_event_clock hupper' i hil] using hzmem
    have hLagEq (γ : ℝ → (H.stage i.castSucc).Carrier) :
        H.stageRegularizedLagrangian i.castSucc T γ = lRegularizedLagrangian (H.event i).incoming.flow T γ :=
      funext (H.stageRegularizedLagrangian_castSucc i T γ)
    obtain ⟨β, hβ, hβu, hβv, hβint, hβact⟩ :=
      DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.exists_contMDiff_action_lt (H.event i).terminal hs0 hlt.le
        hStageUpper hStageLower (hα ⟨_, hj⟩) hterminal (by simpa only [hLagEq] using hint ⟨_, hj⟩) hε
    refine ⟨β, hβ, hβu, hβv, ?_, ?_⟩
    · simpa only [hLagEq] using hβint
    · simpa only [H.stageRegularizedAction_castSucc] using hβact

end ObservedHistory
end DifferentialGeometry.RicciFlow.Surgery.LGeometry.Action

end

noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u})

theorem exists_mem_regularizedC1ActionValues_lt_of_mem_regularizedActionValues
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) {T B u v A : ℝ}
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier)
    (hA : (A : WithTop ℝ) ∈ H.regularizedActionValues first last hle T B u v p q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C ∈ H.regularizedC1ActionValues first last hle T u v p q, C < A + ε := by
  classical
  obtain ⟨hu, huv, htop, hlower, α, hα, hstart, hend, hnode, hsum⟩ := hA
  have hscalarα (j : H.StageInterval first last) :
      ∀ᵐ t ∂volume.restrict (Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)),
      -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) (α j t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hscalar j t ht (α j t)
  have hint : ∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (α j)) volume
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) := by
    by_contra hnot
    have htop' : H.regularizedExtendedAction first last T B u v α = ⊤ :=
      (H.regularizedExtendedAction_eq_top_iff first last hu huv htop hlower α hα hscalarα).mpr (by simpa only [not_forall] using hnot)
    rw [hsum] at htop'
    exact WithTop.coe_ne_top htop'
  have hsumReal : (∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (α j)
      (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) = A := by
    apply WithTop.coe_injective
    exact (H.regularizedExtendedAction_eq_sum_action first last hu huv htop hlower α hint hscalarα).symm.trans hsum
  have hne : Nonempty (H.StageInterval first last) := ⟨⟨first, le_rfl, hle⟩⟩
  let N := Fintype.card (H.StageInterval first last)
  have hN : 0 < (N : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr hne
  have hεN : 0 < ε / N := div_pos hε hN
  have hex (j : H.StageInterval first last) :=
    H.exists_contMDiff_stage_action_lt_of_absolutelyContinuousOnInterval hu huv hupper hlower
      α hα hint hnode j hεN
  choose β hβ hβstart hβend hβint hβact using hex
  let C := ∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (β j)
    (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)
  refine ⟨C, ⟨hu, huv, htop, hlower, β, hβ, hβint, ?_, ?_, ?_, rfl⟩, ?_⟩
  · have hs := hβstart ⟨last, hle, le_rfl⟩
    rw [H.regularizedStageStart_eq_of_mem_Icc hu htop] at hs
    exact hs.trans hstart
  · have hs := hβend ⟨first, le_rfl, hle⟩
    rw [H.regularizedStageEnd_eq_of_mem_stageDomain (hu.trans huv) hlower] at hs
    exact hs.trans hend
  · intro i hi hl
    obtain ⟨z, hzold, hznew⟩ := hnode i hi hl
    have ho := hβstart ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
    have hn := hβend ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
    rw [H.regularizedStageStart_castSucc_eq_event_clock htop i hl] at ho
    rw [H.regularizedStageEnd_succ_eq_event_clock hlower i hi] at hn
    exact ⟨z, hzold.trans ho.symm, hznew.trans hn.symm⟩
  · have hs := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr hne)
      (fun j (_ : j ∈ Finset.univ) => hβact j)
    rw [Finset.sum_add_distrib, hsumReal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    have hnε : (Fintype.card (H.StageInterval first last) : ℝ) * (ε / N) = ε := by
      dsimp only [N]
      field_simp
    simpa only [C, hnε] using hs

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section
open Set
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u})

theorem regularizedCost_eq_regularizedC1Cost
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) (T B u v : ℝ)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier) :
    H.regularizedCost first last hle T B u v p q = H.regularizedC1Cost first last hle T u v p q := by
  apply le_antisymm (H.regularizedCost_le_regularizedC1Cost first last hle T B u v hscalar p q)
  by_cases hne : (H.regularizedActionValues first last hle T B u v p q).Nonempty
  · apply le_csInf hne
    intro A hA
    cases A using WithTop.recTopCoe with
    | top => exact le_top
    | coe A =>
      obtain ⟨C, hC, _⟩ := H.exists_mem_regularizedC1ActionValues_lt_of_mem_regularizedActionValues
        first last hle hupper hscalar p q hA (ε := 1) zero_lt_one
      have hfinite : H.regularizedC1Cost first last hle T u v p q ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top
          (H.regularizedC1Cost_le_of_competitor first last hle T u v B hscalar p q hC)
      obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hfinite
      rw [← hc]
      apply WithTop.coe_le_coe.mpr
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨r, hr, hrA⟩ := H.exists_mem_regularizedC1ActionValues_lt_of_mem_regularizedActionValues
        first last hle hupper hscalar p q hA hε
      have hh := H.regularizedC1Cost_le_of_competitor first last hle T u v B hscalar p q hr
      rw [← hc] at hh
      exact (WithTop.coe_le_coe.mp hh).trans hrA.le
  · rw [H.regularizedCost_eq_top_of_no_competitor first last hle T B u v p q
      (Set.not_nonempty_iff_eq_empty.mp hne)]
    exact le_top

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section

open Set Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u}) {X : Type u}
  [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]

theorem regularizedCost_eq_of_minimal_of_compact_barrier
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing
        (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ z))
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (hS : IsSolutionOn S D)
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X) {T u v μ B r : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hμ : 0 ≤ μ) (hr : 0 < r)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (htime : ∀ t ∈ Icc u v, T - t ^ 2 ∈ D.carrier)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      S.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (hcompare : ∀ t ∈ Ioo u v, ∀ z ∈ K, ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      μ * g.inner z w w ≤ (S.metric (T - t ^ 2)).inner z w w)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (η : ℝ → X) (hη : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η)
    (hmin : ∀ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ → γ u = η u → γ v = η v →
      lRegularizedAction S T η u v ≤ lRegularizedAction S T γ u v)
    (hpole : η u ∈ interior K)
    (hfront : ∀ z ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf g (η u) z)
    (haction : lRegularizedAction S T η u v ≤
      μ * r ^ 2 / (2 * (v - u)) - (2 * B / 3) * (v ^ 3 - u ^ 3)) :
    H.regularizedCost first last hle T B u v (f ⟨last, hle, le_rfl⟩ (η u))
        (f ⟨first, le_rfl, hle⟩ (η v)) = (lRegularizedAction S T η u v : WithTop ℝ) := by
  have hupper' : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) :=
    ⟨H.time_le_of_mem_stageDomain hupper, H.le_stageEndTime_of_mem_stageDomain hupper⟩
  rw [H.regularizedCost_eq_regularizedC1Cost first last hle T B u v hupper hscalar]
  apply H.regularizedC1Cost_eq_of_minimal_of_lower_action_confined first last hle f hf hinj hcross
    S hS T hu huv hupper' hlower htime hmetric η hη hmin
  intro α hα hint hstart _ hnode hlow
  have hstay : ∀ j, MapsTo (α j)
      (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K) :=
    H.mapsTo_common_compact_set_of_sum_stageRegularizedAction_lt first last hle
      f hf hinj K hK hcross hu huv hupper' hlower S g hμ hr hmetric hcompare α hα hint
      (fun j t ht => hscalar j t ht (α j t)) (η u) hpole hfront hstart hnode (hlow.trans_le haction)
  intro j t ht
  obtain ⟨z, _, hz⟩ := hstay j ht
  exact ⟨z, hz⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section
open Set Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u}) {X : Type u} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]

theorem exists_regularizedCost_minimum_of_action_lt_compact_barrier
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (hS : IsSolutionOn S D)
    (hreg : ∀ t ∈ Icc u v, T - t ^ 2 ∈ D.regular)
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X) {μ B r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      S.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (hcompare : ∀ t ∈ Ioo u v, ∀ z ∈ K, ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      μ * g.inner z w w ≤ (S.metric (T - t ^ 2)).inner z w w)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) z)
    (x : X) (hx : x ∈ interior K)
    (hfront : ∀ z ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf g x z)
    (y : X) (γ : ℝ → X) (hγ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ)
    (hstart : γ u = x) (hend : γ v = y)
    (hact : lRegularizedAction S T γ u v <
      μ * r ^ 2 / (2 * (v - u)) - (2 * B / 3) * (v ^ 3 - u ^ 3)) :
    ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧ η u = x ∧ η v = y ∧
      MapsTo η (Icc u v) K ∧ lRegularizedAction S T η u v ≤ lRegularizedAction S T γ u v ∧
      (lRegularizedAction S T η u v : WithTop ℝ) ∈ H.regularizedActionValues first last hle T B u v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ y) ∧
      H.regularizedCost first last hle T B u v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ y) = (lRegularizedAction S T η u v : WithTop ℝ) := by
  have hupper' : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) :=
    ⟨H.time_le_of_mem_stageDomain hupper, H.le_stageEndTime_of_mem_stageDomain hupper⟩
  have htime : ∀ t ∈ Icc u v, T - t ^ 2 ∈ D.carrier :=
    fun t ht => D.regular_subset (hreg t ht)
  obtain ⟨η, hη, hηu, hηv, hηK, hηact, hmin⟩ :=
    H.exists_lRegularizedMinC1_of_action_lt_history_escape_barrier first last hle f hf hinj K hK hcross
      hu huv hupper' hlower S hS hreg g hμ hr hmetric hcompare
      (fun j t ht z => hscalar j t ht (f j z)) x hx hfront y γ hγ hstart hend hact
  refine ⟨η, hη, hηu, hηv, hηK, hηact, ?_, ?_⟩
  · have hmem := H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues first last hle hscalar
      (f ⟨last, hle, le_rfl⟩ (η u)) (f ⟨first, le_rfl, hle⟩ (η v))
      (H.action_mem_regularizedC1ActionValues_of_common_curve first last hle f hf hcross S hS T
        hu huv.le hupper' hlower htime hmetric η hη)
    simpa only [hηu, hηv] using hmem
  · have heq := H.regularizedCost_eq_of_minimal_of_compact_barrier first last hle f hf hinj K hK hcross
      S hS g hu huv.le hμ hr hupper hlower htime hmetric hcompare hscalar η hη
      (fun δ hδ hδu hδv => hmin δ hδ (hδu.trans hηu) (hδv.trans hηv))
      (hηu.symm ▸ hx) (by simpa only [hηu] using hfront) (hηact.trans hact.le)
    simpa only [hηu, hηv] using heq

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section
open Set Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u}) {X : Type u} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]

theorem exists_regularizedCost_minimum_of_joint_metric_of_action_lt_compact_barrier
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (hS : IsSolutionOn S D)
    (J : Set ℝ) (hJ : J ⊆ D.carrier)
    (hclock : ∀ t ∈ Icc u v, T - t ^ 2 ∈ J)
    (hreg : ∀ t ∈ Ioo u v, T - t ^ 2 ∈ D.regular)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
      (fun z : ℝ × X => (⟨z.2, (S.metric z.1).inner z.2⟩ :
        Bundle.TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set X)))
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X) {μ B r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      S.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (hcompare : ∀ t ∈ Ioo u v, ∀ z ∈ K, ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      μ * g.inner z w w ≤ (S.metric (T - t ^ 2)).inner z w w)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) z)
    (x : X) (hx : x ∈ interior K)
    (hfront : ∀ z ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf g x z)
    (y : X) (γ : ℝ → X) (hγ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ)
    (hstart : γ u = x) (hend : γ v = y)
    (hact : lRegularizedAction S T γ u v <
      μ * r ^ 2 / (2 * (v - u)) - (2 * B / 3) * (v ^ 3 - u ^ 3)) :
    ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧ η u = x ∧ η v = y ∧
      MapsTo η (Icc u v) K ∧ lRegularizedAction S T η u v ≤ lRegularizedAction S T γ u v ∧
      (lRegularizedAction S T η u v : WithTop ℝ) ∈ H.regularizedActionValues first last hle T B u v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ y) ∧
      H.regularizedCost first last hle T B u v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ y) = (lRegularizedAction S T η u v : WithTop ℝ) := by
  have htime : ∀ t ∈ Icc u v, T - t ^ 2 ∈ D.carrier := fun t ht => hJ (hclock t ht)
  have hupper' : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) :=
    ⟨H.time_le_of_mem_stageDomain hupper, H.le_stageEndTime_of_mem_stageDomain hupper⟩
  let jlast : H.StageInterval first last := ⟨last, hle, le_rfl⟩
  have hemb : _root_.Topology.IsOpenEmbedding (f jlast) :=
    .of_continuous_injective_isOpenMap (hf jlast).contMDiff.continuous (hinj jlast) (hf jlast).isOpenMap
  let : SecondCountableTopology (H.stage last).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (H.stage last).Carrier
  let : SecondCountableTopology X := hemb.toIsEmbedding.secondCountableTopology
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X
  let : SigmaCompactSpace X := inferInstance
  let : _root_.TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel X
  have hconf : ∀ α : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α → α u = x → α v = y →
      lRegularizedAction S T α u v ≤ lRegularizedAction S T γ u v → MapsTo α (Icc u v) K := by
    intro α hα hαu _ hαact
    exact H.mapsTo_of_lRegularizedAction_lt_history_escape_barrier first last hle f hf hinj K hK hcross
      hu huv.le hupper' hlower S hS htime g hμ hr hmetric hcompare
      (fun j t ht z => hscalar j t ht (f j z)) x hx hfront α hα hαu (hαact.trans_lt hact)
  obtain ⟨η, hη, hηu, hηv, hηK, hmin⟩ :=
    exists_lRegularizedMinC1_of_compact_action_sublevel_of_spatial_derivatives S hS T huv
      J hJ hclock hreg (S.chartGram_spatial_fderiv_continuousOn_of_joint_metric J hsmooth)
      (S.scalarOnE_spatial_fderiv_continuousOn_of_joint_metric J hsmooth) x y γ hγ hstart hend K hK hconf
  have hηact := hmin γ hγ hstart hend
  refine ⟨η, hη, hηu, hηv, hηK, hηact, ?_, ?_⟩
  · have hmem := H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues first last hle hscalar
      (f ⟨last, hle, le_rfl⟩ (η u)) (f ⟨first, le_rfl, hle⟩ (η v))
      (H.action_mem_regularizedC1ActionValues_of_common_curve first last hle f hf hcross S hS T
        hu huv.le hupper' hlower htime hmetric η hη)
    simpa only [hηu, hηv] using hmem
  · have heq := H.regularizedCost_eq_of_minimal_of_compact_barrier first last hle f hf hinj K hK hcross
      S hS g hu huv.le hμ hr hupper hlower htime hmetric hcompare hscalar η hη
      (fun δ hδ hδu hδv => hmin δ hδ (hδu.trans hηu) (hδv.trans hηv))
      (hηu.symm ▸ hx) (by simpa only [hηu] using hfront) (hηact.trans hact.le)
    simpa only [hηu, hηv] using heq

theorem exists_regularizedCost_spatial_minimum_of_compact_action_sublevel
    {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (hS : IsSolutionOn S D)
    (J : Set ℝ) (hJ : J ⊆ D.carrier)
    (hclock : ∀ t ∈ Icc u v, T - t ^ 2 ∈ J)
    (hreg : ∀ t ∈ Ioo u v, T - t ^ 2 ∈ D.regular)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
      (fun z : ℝ × X => (⟨z.2, (S.metric z.1).inner z.2⟩ :
        Bundle.TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set X)))
    {B A : ℝ}
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      S.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) z)
    (x : X)
    (γ : ℝ → X) (hγ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ)
    (hstart : γ u = x)
    (hact : lRegularizedAction S T γ u v < A)
    (hcoercive : ∀ α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (α j)) →
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (α j)) volume
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) →
      α ⟨last, hle, le_rfl⟩ u = f ⟨last, hle, le_rfl⟩ x →
      (∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = α ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩
            (Real.sqrt (T - H.time i.succ)) ∧
          (H.event i).oldOutput z = α ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩
            (Real.sqrt (T - H.time i.succ))) →
      (∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (α j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) < A →
      ∀ j, MapsTo (α j)
        (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (f j '' K)) :
    ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧ η u = x ∧
      MapsTo η (Icc u v) K ∧ lRegularizedAction S T η u v ≤ lRegularizedAction S T γ u v ∧
      (lRegularizedAction S T η u v : WithTop ℝ) ∈ H.regularizedActionValues first last hle T B u v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) ∧
      H.regularizedCost first last hle T B u v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) = (lRegularizedAction S T η u v : WithTop ℝ) ∧
      ∀ q : (H.stage first).Carrier, H.regularizedCost first last hle T B u v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) ≤
          H.regularizedCost first last hle T B u v (f ⟨last, hle, le_rfl⟩ x) q := by
  have htime : ∀ t ∈ Icc u v, T - t ^ 2 ∈ D.carrier := fun t ht => hJ (hclock t ht)
  have hupper' : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) :=
    ⟨H.time_le_of_mem_stageDomain hupper, H.le_stageEndTime_of_mem_stageDomain hupper⟩
  let jlast : H.StageInterval first last := ⟨last, hle, le_rfl⟩
  have hemb : _root_.Topology.IsOpenEmbedding (f jlast) :=
    .of_continuous_injective_isOpenMap (hf jlast).contMDiff.continuous (hinj jlast) (hf jlast).isOpenMap
  let : SecondCountableTopology (H.stage last).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (H.stage last).Carrier
  let : SecondCountableTopology X := hemb.toIsEmbedding.secondCountableTopology
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X
  let : SigmaCompactSpace X := inferInstance
  let : _root_.TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel X
  have hconf : ∀ α : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α → α u = x →
      lRegularizedAction S T α u v ≤ lRegularizedAction S T γ u v → MapsTo α (Icc u v) K := by
    intro α hα hαu hαact
    obtain ⟨hint, hsum⟩ := H.intervalIntegrable_and_sum_stageRegularizedAction_of_common_curve
      first last hle f hf S hS T hu huv.le hupper' hlower htime hmetric α hα
    have hproject := hcoercive (fun j => f j ∘ α)
      (fun j => ((hf j).contMDiff.of_le (by decide)).comp hα) hint
      (by change f ⟨last, hle, le_rfl⟩ (α u) = _; rw [hαu])
      (fun i hi hl => by
        obtain ⟨z, _, hz, hzg⟩ := hcross i hi hl (α (Real.sqrt (T - H.time i.succ)))
        exact ⟨z, hz, hzg⟩)
      (hsum.trans_lt (hαact.trans_lt hact))
    exact H.mapsTo_of_stage_projections_mem first last hle f hinj K hu
      (H.time_le_of_mem_stageDomain hlower) hupper'.2 α hproject
  obtain ⟨η, hη, hηu, hηK, hmin⟩ :=
    exists_lRegularizedMinC1_free_endpoint_of_compact_action_sublevel_of_spatial_derivatives S hS T huv
      J hJ hclock hreg (S.chartGram_spatial_fderiv_continuousOn_of_joint_metric J hsmooth)
      (S.scalarOnE_spatial_fderiv_continuousOn_of_joint_metric J hsmooth) x γ hγ hstart K hK hconf
  have hηact := hmin γ hγ hstart
  have hglobal : ∀ q : (H.stage first).Carrier,
      ∀ A ∈ H.regularizedC1ActionValues first last hle T u v (f ⟨last, hle, le_rfl⟩ x) q,
        lRegularizedAction S T η u v ≤ A := by
    intro q A hA
    rcases hA with ⟨_, _, _, _, α, hα, hint, hstartα, _, hnode, rfl⟩
    apply le_of_not_gt
    intro hlow
    have hstayK := hcoercive α hα hint hstartα hnode
      (hlow.trans (hηact.trans_lt hact))
    have hstay : ∀ j, MapsTo (α j)
        (Icc (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) (range (f j)) := by
      intro j t ht
      obtain ⟨z, _, hz⟩ := hstayK j ht
      exact ⟨z, hz⟩
    have hbound : lRegularizedAction S T η u v ≤
        ∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (α j)
          (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val) := by
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨δ, hδ, hδstart, _, hδact⟩ :=
        H.exists_lRegularizedAction_lt_of_confined_history_curves first last hle f hf hinj hcross
          S hS T hu huv.le hupper' hlower htime hmetric α hα hstay hnode hε
      have hδu : δ u = x := hinj ⟨last, hle, le_rfl⟩ (hδstart.trans hstartα)
      exact (hmin δ hδ hδu).trans hδact.le
    exact hlow.not_ge hbound
  have hmemC1 : lRegularizedAction S T η u v ∈ H.regularizedC1ActionValues first last hle T u v
      (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) := by
    have hmem := H.action_mem_regularizedC1ActionValues_of_common_curve first last hle f hf hcross
      S hS T hu huv.le hupper' hlower htime hmetric η hη
    exact hηu ▸ hmem
  have hcost : H.regularizedCost first last hle T B u v
      (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) =
        (lRegularizedAction S T η u v : WithTop ℝ) := by
    exact (H.regularizedCost_eq_regularizedC1Cost first last hle T B u v hupper hscalar _ _).trans
      (H.regularizedC1Cost_eq_of_minimum first last hle T u v _ _ _ hmemC1
        (hglobal (f ⟨first, le_rfl, hle⟩ (η v))))
  refine ⟨η, hη, hηu, hηK, hηact,
    H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues first last hle hscalar _ _ hmemC1,
    hcost, ?_⟩
  intro q
  have hcostC1 : (lRegularizedAction S T η u v : WithTop ℝ) ≤
      H.regularizedC1Cost first last hle T u v (f ⟨last, hle, le_rfl⟩ x) q := by
    by_cases hne : (H.regularizedC1ActionValues first last hle T u v (f ⟨last, hle, le_rfl⟩ x) q).Nonempty
    · apply le_csInf (hne.image (fun A : ℝ => (A : WithTop ℝ)))
      rintro A ⟨r, hr, rfl⟩
      exact WithTop.coe_le_coe.mpr (hglobal q r hr)
    · exact (H.regularizedC1Cost_eq_top_of_no_competitor first last hle T u v _ q
        (Set.not_nonempty_iff_eq_empty.mp hne)).symm ▸ le_top
  exact hcost.le.trans (hcostC1.trans_eq
    (H.regularizedCost_eq_regularizedC1Cost first last hle T B u v hupper hscalar _ q).symm)

theorem exists_regularizedCost_spatial_minimum_of_joint_metric_of_action_lt_compact_barrier
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → X → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set X) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : X,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (hS : IsSolutionOn S D)
    (J : Set ℝ) (hJ : J ⊆ D.carrier)
    (hclock : ∀ t ∈ Icc u v, T - t ^ 2 ∈ J)
    (hreg : ∀ t ∈ Ioo u v, T - t ^ 2 ∈ D.regular)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
      (fun z : ℝ × X => (⟨z.2, (S.metric z.1).inner z.2⟩ :
        Bundle.TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set X)))
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X) {μ B r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      S.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (hcompare : ∀ t ∈ Ioo u v, ∀ z ∈ K, ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      μ * g.inner z w w ≤ (S.metric (T - t ^ 2)).inner z w w)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) z)
    (x : X) (hx : x ∈ interior K)
    (hfront : ∀ z ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf g x z)
    (γ : ℝ → X) (hγ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ)
    (hstart : γ u = x)
    (hact : lRegularizedAction S T γ u v <
      μ * r ^ 2 / (2 * (v - u)) - (2 * B / 3) * (v ^ 3 - u ^ 3)) :
    ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧ η u = x ∧
      MapsTo η (Icc u v) K ∧ lRegularizedAction S T η u v ≤ lRegularizedAction S T γ u v ∧
      (lRegularizedAction S T η u v : WithTop ℝ) ∈ H.regularizedActionValues first last hle T B u v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) ∧
      H.regularizedCost first last hle T B u v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) = (lRegularizedAction S T η u v : WithTop ℝ) ∧
      ∀ q : (H.stage first).Carrier, H.regularizedCost first last hle T B u v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ (η v)) ≤
          H.regularizedCost first last hle T B u v (f ⟨last, hle, le_rfl⟩ x) q := by
  apply H.exists_regularizedCost_spatial_minimum_of_compact_action_sublevel first last hle
    f hf hinj K hK hcross hu huv hupper hlower S hS J hJ hclock hreg hsmooth hmetric hscalar
    x γ hγ hstart hact
  intro α hα hint hstartα hnode hαact
  exact H.mapsTo_common_compact_set_of_sum_stageRegularizedAction_lt first last hle
    f hf hinj K hK hcross hu huv.le
    ⟨H.time_le_of_mem_stageDomain hupper, H.le_stageEndTime_of_mem_stageDomain hupper⟩
    hlower S g hμ hr hmetric hcompare α hα hint
    (fun j t ht => hscalar j t ht (α j t)) x hx hfront hstartα hnode hαact

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section
open Set Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.exists_history_regularizedCost_minimum_of_action_lt_compact_barrier
    (L : G.TerminalLimitMetric) (W : TopologicalSpace.Opens G.terminalRegularOpen)
    {c : ℝ} (hac : a ≤ c) (hcs : c < s) (H : RicciFlow.EventData.ObservedHistory.{u})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (f : (j : H.StageInterval first last) → W → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j)) (K : Set W) (hK : IsCompact K)
    (hcross : ∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last), ∀ z : W,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_le_succ.trans hl⟩ z)
        (f ⟨i.succ, hi.trans i.castSucc_le_succ, hl⟩ z))
    {T u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hlower : T - v ^ 2 ∈ H.stageDomain first)
    (hclock : ∀ t ∈ Icc u v, T - t ^ 2 ∈ Icc c s)
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel W) {μ B r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r)
    (hmetric : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      (L.closedSolution W).metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j))
    (hcompare : ∀ t ∈ Ioo u v, ∀ z ∈ K, ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      μ * g.inner z w w ≤ ((L.closedSolution W).metric (T - t ^ 2)).inner z w w)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ z : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) z)
    (x : W) (hx : x ∈ interior K)
    (hfront : ∀ z ∈ frontier K, ENNReal.ofReal r ≤ riemannianEDistOf g x z)
    (y : W) (γ : ℝ → W) (hγ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ)
    (hstart : γ u = x) (hend : γ v = y)
    (hact : lRegularizedAction (L.closedSolution W) T γ u v <
      μ * r ^ 2 / (2 * (v - u)) - (2 * B / 3) * (v ^ 3 - u ^ 3)) :
    ∃ η : ℝ → W, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧ η u = x ∧ η v = y ∧
      MapsTo η (Icc u v) K ∧ lRegularizedAction (L.closedSolution W) T η u v ≤ lRegularizedAction (L.closedSolution W) T γ u v ∧
      (lRegularizedAction (L.closedSolution W) T η u v : WithTop ℝ) ∈ H.regularizedActionValues first last hle T B u v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ y) ∧
      H.regularizedCost first last hle T B u v
        (f ⟨last, hle, le_rfl⟩ x) (f ⟨first, le_rfl, hle⟩ y) = (lRegularizedAction (L.closedSolution W) T η u v : WithTop ℝ) := by
  have hregular : ∀ t ∈ Ioo u v, T - t ^ 2 ∈ Ioo c s := by
    intro t ht
    have ht0 : 0 ≤ t := hu.trans ht.1.le
    have hsqu := (sq_lt_sq₀ hu ht0).mpr ht.1
    have hsqv := (sq_lt_sq₀ ht0 (hu.trans huv.le)).mpr ht.2
    have hcu := hclock u ⟨le_rfl, huv.le⟩
    have hcv := hclock v ⟨huv.le, le_rfl⟩
    exact ⟨hcv.1.trans_lt (sub_lt_sub_left hsqv T), (sub_lt_sub_left hsqu T).trans_le hcu.2⟩
  exact H.exists_regularizedCost_minimum_of_joint_metric_of_action_lt_compact_barrier first last hle
    f hf hinj K hK hcross hu huv hupper hlower
    (L.closedSolution W) (L.closedSolution_isSolutionOn W hac hcs)
    (Icc c s) Subset.rfl hclock hregular (L.extendedMetric_restrictOpen_jointContMDiffOn W hac hcs)
    g hμ hr hmetric hcompare hscalar x hx hfront y γ hγ hstart hend hact

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

end

noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology Interval

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe uHistoryAttainment

theorem exists_regularizedCost_minimizer_of_ne_top
    (H : ObservedHistory.{uHistoryAttainment})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T B u v : ℝ) (hB : 0 ≤ B)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier)
    (hfinite : H.regularizedCost first last hle T B u v p q ≠ ⊤) :
    ∃ gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier,
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (gamma j)) volume
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) ∧
      gamma ⟨last, hle, le_rfl⟩ u = p ∧ gamma ⟨first, le_rfl, hle⟩ v = q ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩
            (Real.sqrt (T - H.time i.succ)) ∧
          (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩
            (Real.sqrt (T - H.time i.succ))) ∧
      H.regularizedExtendedAction first last T B u v gamma =
        H.regularizedCost first last hle T B u v p q := by
  classical
  have hsome : ¬ ∀ A ∈ H.regularizedActionValues first last hle T B u v p q, A = ⊤ :=
    fun h => hfinite ((H.regularizedCost_eq_top_iff first last hle T B u v p q).mpr h)
  push Not at hsome
  obtain ⟨A, hA, hAtop⟩ := hsome
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hAtop
  rw [← ha] at hA
  have hu : 0 ≤ u := hA.1
  have huv : u ≤ v := hA.2.1
  have hupperIcc : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := hA.2.2.1
  have hpast : T - v ^ 2 ∈ H.stageDomain first := hA.2.2.2.1
  obtain ⟨c, hc, _⟩ := H.exists_mem_regularizedC1ActionValues_lt_of_mem_regularizedActionValues
    first last hle hupper hscalar p q hA (ε := 1) zero_lt_one
  let V := H.regularizedC1ActionValues first last hle T u v p q
  have hV : V.Nonempty := ⟨c, hc⟩
  have hbdd : BddBelow V :=
    H.regularizedC1ActionValues_bddBelow_of_scalar_lower first last hle T u v B hscalar p q
  obtain ⟨values, hanti, hlim, hvalues⟩ := exists_seq_tendsto_sInf hV hbdd
  choose alpha halpha hint hstart hend hnodes hsum using fun n => (hvalues n).2.2.2.2
  have haction : Tendsto (fun n => ∑ j : H.StageInterval first last,
      H.stageRegularizedAction j.val T (alpha n j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))
      atTop (𝓝 (sInf V)) := by
    simpa only [hsum] using hlim
  obtain ⟨_, gamma, _, _, _, hgammaAC, hgammaInt, hgammaU, hgammaV, hgammaNodes, hgammaAction⟩ :=
    H.exists_subsequence_sum_stageRegularizedAction_le_of_tendsto_action first last hle
      hu huv hupper hpast p q (values 0) B (sInf V) hB alpha
      (fun n j => (halpha n j).contMDiffOn) hint hstart hend hnodes
      (fun n j t ht => hscalar j t ht (alpha n j t))
      (fun n => by rw [hsum n]; exact hanti (Nat.zero_le n)) haction
  have hext := H.regularizedExtendedAction_eq_sum_action first last hu huv hupperIcc hpast
    gamma hgammaInt (fun j => by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hscalar j t ht (gamma j t))
  have hmember : H.regularizedExtendedAction first last T B u v gamma ∈
      H.regularizedActionValues first last hle T B u v p q :=
    ⟨hu, huv, hupperIcc, hpast, gamma, hgammaAC, hgammaU, hgammaV, hgammaNodes, rfl⟩
  refine ⟨gamma, hgammaAC, hgammaInt, hgammaU, hgammaV, hgammaNodes, ?_⟩
  apply le_antisymm ?_ (H.regularizedCost_le_of_competitor first last hle T B u v p q hmember)
  rw [H.regularizedCost_eq_regularizedC1Cost first last hle T B u v hupper hscalar p q, hext]
  apply le_csInf (hV.image (fun r : ℝ => (r : WithTop ℝ)))
  rintro _ ⟨r, hr, rfl⟩
  exact WithTop.coe_le_coe.mpr (hgammaAction.trans (csInf_le hbdd hr))

theorem exists_regularizedCost_spatial_minimizer
    (H : ObservedHistory.{uHistoryAttainment})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T B u v : ℝ)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier)
    (hfinite : ∃ q : (H.stage first).Carrier, H.regularizedCost first last hle T B u v p q ≠ ⊤) :
    ∃ (q : (H.stage first).Carrier) (m : ℝ)
      (gamma : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier),
      (∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (gamma j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) ∧
      (∀ j, IntervalIntegrable (H.stageRegularizedLagrangian j.val T (gamma j)) volume
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)) ∧
      gamma ⟨last, hle, le_rfl⟩ u = p ∧ gamma ⟨first, le_rfl, hle⟩ v = q ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = gamma ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩
            (Real.sqrt (T - H.time i.succ)) ∧
          (H.event i).oldOutput z = gamma ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩
            (Real.sqrt (T - H.time i.succ))) ∧
      H.regularizedExtendedAction first last T B u v gamma = (m : WithTop ℝ) ∧
      (m : WithTop ℝ) ∈ H.regularizedActionValues first last hle T B u v p q ∧
      H.regularizedCost first last hle T B u v p q = (m : WithTop ℝ) ∧
      ∀ z : (H.stage first).Carrier, (m : WithTop ℝ) ≤ H.regularizedCost first last hle T B u v p z := by
  classical
  obtain ⟨q₀, hq₀⟩ := hfinite
  have hsome : ¬ ∀ A ∈ H.regularizedActionValues first last hle T B u v p q₀, A = ⊤ :=
    fun h => hq₀ ((H.regularizedCost_eq_top_iff first last hle T B u v p q₀).mpr h)
  push Not at hsome
  obtain ⟨A, hA, hAtop⟩ := hsome
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hAtop
  rw [← ha] at hA
  have hu : 0 ≤ u := hA.1
  have huv : u ≤ v := hA.2.1
  have hupperIcc : T - u ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := hA.2.2.1
  have hpast : T - v ^ 2 ∈ H.stageDomain first := hA.2.2.2.1
  obtain ⟨c, hc, _⟩ := H.exists_mem_regularizedC1ActionValues_lt_of_mem_regularizedActionValues
    first last hle hupper hscalar p q₀ hA (ε := 1) zero_lt_one
  let V : Set ℝ := {r | ∃ q : (H.stage first).Carrier,
    r ∈ H.regularizedC1ActionValues first last hle T u v p q}
  have hV : V.Nonempty := ⟨c, q₀, hc⟩
  have hbdd : BddBelow V := by
    refine ⟨-(2 * B / 3) * (v ^ 3 - u ^ 3), ?_⟩
    rintro r ⟨q, hr⟩
    exact H.regularizedC1ActionValues_ge_of_scalar_lower first last hle T u v B hscalar p q hr
  obtain ⟨values, hanti, hlim, hvalues⟩ := exists_seq_tendsto_sInf hV hbdd
  choose endpoints hvaluesEnd using hvalues
  choose alpha halpha hint hstart hend hnodes hsum using fun n => (hvaluesEnd n).2.2.2.2
  have haction : Tendsto (fun n => ∑ j : H.StageInterval first last,
      H.stageRegularizedAction j.val T (alpha n j)
        (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val))
      atTop (𝓝 (sInf V)) := by
    simpa only [hsum] using hlim
  obtain ⟨_, gamma, _, _, _, hgammaAC, hgammaInt, hgammaU, hgammaNodes, hgammaAction⟩ :=
    H.exists_subsequence_sum_stageRegularizedAction_le_of_tendsto_action_free_endpoint first last hle
      hu huv hupper hpast p (values 0) (max B 0) (sInf V) (le_max_right _ _) alpha
      (fun n j => (halpha n j).contMDiffOn) hint hstart hnodes
      (fun n j t ht => (neg_le_neg (le_max_left B 0)).trans (hscalar j t ht (alpha n j t)))
      (fun n => by rw [hsum n]; exact hanti (Nat.zero_le n)) haction
  let q := gamma ⟨first, le_rfl, hle⟩ v
  let m := ∑ j : H.StageInterval first last, H.stageRegularizedAction j.val T (gamma j)
    (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val)
  have hext : H.regularizedExtendedAction first last T B u v gamma = (m : WithTop ℝ) :=
    H.regularizedExtendedAction_eq_sum_action first last hu huv hupperIcc hpast
      gamma hgammaInt (fun j => by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hscalar j t ht (gamma j t))
  have hmember : (m : WithTop ℝ) ∈ H.regularizedActionValues first last hle T B u v p q :=
    ⟨hu, huv, hupperIcc, hpast, gamma, hgammaAC, hgammaU, rfl, hgammaNodes, hext⟩
  have hmin (z : (H.stage first).Carrier) :
      (m : WithTop ℝ) ≤ H.regularizedCost first last hle T B u v p z := by
    rw [H.regularizedCost_eq_regularizedC1Cost first last hle T B u v hupper hscalar]
    by_cases hne : (H.regularizedC1ActionValues first last hle T u v p z).Nonempty
    · apply le_csInf (hne.image (fun r : ℝ => (r : WithTop ℝ)))
      rintro _ ⟨r, hr, rfl⟩
      exact WithTop.coe_le_coe.mpr (hgammaAction.trans (csInf_le hbdd ⟨z, hr⟩))
    · rw [H.regularizedC1Cost_eq_top_of_no_competitor first last hle T u v p z
        (Set.not_nonempty_iff_eq_empty.mp hne)]
      exact le_top
  exact ⟨q, m, gamma, hgammaAC, hgammaInt, hgammaU, rfl, hgammaNodes, hext, hmember,
    le_antisymm (H.regularizedCost_le_of_competitor first last hle T B u v p q hmember) (hmin q), hmin⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff Topology Interval BigOperators NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u})

private theorem continuousOn_stage_scalar_prod (j : Fin (H.eventCount + 1)) :
    ContinuousOn (fun z : ℝ × (H.stage j).Carrier => metricScalarAt (H.stageMetric j z.1) z.2)
      (H.stageDomain j ×ˢ univ) := by
  cases j using Fin.lastCases with
  | cast i =>
    have hh := (H.event i).incoming.equation.scalarCont
    simpa only [ObservedHistory.stageMetric_castSucc_apply, ObservedHistory.stageDomain,
      Fin.lastCases_castSucc, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar,
      Analysis.TimeInterval.RealTimeInterval.closedOpen] using hh
  | last =>
    by_cases h : H.time (Fin.last H.eventCount) < H.horizon
    · have hh := (H.finalSlab h).equation.scalarCont
      simpa only [ObservedHistory.stageMetric_last_of_lt (h := h), ObservedHistory.stageDomain,
        Fin.lastCases_last, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, Analysis.TimeInterval.RealTimeInterval.closed] using hh
    · simp only [ObservedHistory.stageMetric, Fin.lastCases_last, dite_eq_right h]
      exact ((metricScalar_smooth (H.initialMetric (Fin.last H.eventCount))).continuous.comp
        continuous_snd).continuousOn

private theorem stage_const_lagrangian_eq
    (j : Fin (H.eventCount + 1)) (T : ℝ) (y : (H.stage j).Carrier) (s : ℝ) :
    H.stageRegularizedLagrangian j T (fun _ => y) s =
      2 * s ^ 2 * metricScalarAt (H.stageMetric j (T - s ^ 2)) y := by
  have hv : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun _ : ℝ => y) s = 0 := by
    simp only [DifferentialGeometry.Geometry.Metric.Defs.lVelocity, mfderiv_const]
    rfl
  simp only [stageRegularizedLagrangian, hv, map_zero, mul_zero, zero_add]

theorem exists_uniform_regularizedC1ActionValues_const_extension_le
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T u a b : ℝ)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hclock : ∀ s ∈ Icc a b, T - s ^ 2 ∈ H.stageDomain first) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ w ∈ Icc a b, ∀ v ∈ Icc a b, w ≤ v →
      ∀ (p : (H.stage last).Carrier) (q : (H.stage first).Carrier) (A : ℝ),
      A ∈ H.regularizedC1ActionValues first last hle T u w p q →
      ∀ ε : ℝ, 0 < ε →
      ∃ A' ∈ H.regularizedC1ActionValues first last hle T u v p q,
        A' ≤ A + C * (v - w) + ε := by
  have hcont : ContinuousOn
      (fun z : ℝ × (H.stage first).Carrier =>
        2 * z.1 ^ 2 * metricScalarAt (H.stageMetric first (T - z.1 ^ 2)) z.2)
      (Icc a b ×ˢ univ) := by
    apply ContinuousOn.mul
    · fun_prop
    · apply (H.continuousOn_stage_scalar_prod first).comp
        (f := fun z : ℝ × (H.stage first).Carrier => (T - z.1 ^ 2, z.2)) (by fun_prop)
      intro z hz
      exact ⟨hclock z.1 hz.1, mem_univ _⟩
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image hcont
  let C := max 0 K
  refine ⟨C, le_max_left _ _, ?_⟩
  intro w hw v hv hwv p q A hA ε hε
  rcases hwv.eq_or_lt with rfl | hwv
  · exact ⟨A, hA, by simp only [sub_self, mul_zero, add_zero]; exact le_add_of_nonneg_right hε.le⟩
  have htail : ContinuousOn (H.stageRegularizedLagrangian first T (fun _ => q)) (Icc w v) := by
    have hh : ContinuousOn
        (fun s => 2 * s ^ 2 * metricScalarAt (H.stageMetric first (T - s ^ 2)) q) (Icc w v) :=
      hcont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun s hs => ⟨⟨hw.1.trans hs.1, hs.2.trans hv.2⟩, mem_univ q⟩)
    rw [show H.stageRegularizedLagrangian first T (fun _ => q) =
      (fun s => 2 * s ^ 2 * metricScalarAt (H.stageMetric first (T - s ^ 2)) q) from
        funext (H.stage_const_lagrangian_eq first T q)]
    exact hh
  have hint : IntervalIntegrable (H.stageRegularizedLagrangian first T (fun _ => q)) volume w v :=
    htail.intervalIntegrable_of_Icc hwv.le
  have htailBound : H.stageRegularizedAction first T (fun _ => q) w v ≤ C * (v - w) := by
    have hh := intervalIntegral.integral_mono_on hwv.le hint (intervalIntegrable_const (c := C))
      (fun s hs => by
        rw [H.stage_const_lagrangian_eq]
        exact (hK ⟨(s, q), ⟨⟨hw.1.trans hs.1, hs.2.trans hv.2⟩, mem_univ q⟩, rfl⟩).trans
          (le_max_right _ _))
    simpa only [stageRegularizedAction, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hh
  obtain ⟨A', hA', hbound⟩ := H.exists_regularizedC1ActionValues_join_same_stage first last hle
    hwv hε hupper (hclock v hv) p q q hA (fun _ => q) contMDiff_const rfl rfl hint
  exact ⟨A', hA', hbound.trans (by linarith)⟩

theorem exists_regularizedC1ActionValues_prefix_le
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T B u v A : ℝ}
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier)
    (hA : A ∈ H.regularizedC1ActionValues first last hle T u v p q)
    (k : H.StageInterval first last) {w : ℝ} (hw : w ∈ Icc u v)
    (hkw : T - w ^ 2 ∈ H.stageDomain k.val) :
    ∃ (y : (H.stage k.val).Carrier) (C : ℝ),
      C ∈ H.regularizedC1ActionValues k.val last k.property.2 T u w p y ∧
        C ≤ A + (2 * B / 3) * (v ^ 3 - w ^ 3) := by
  obtain ⟨hu, huv, hupper, hlower, α, hα, hint, hstart, _, hnodes, hsum⟩ := hA
  let embed : H.StageInterval k.val last → H.StageInterval first last :=
    fun j => ⟨j.val, k.property.1.trans j.property.1, j.property.2⟩
  let β := fun j : H.StageInterval k.val last => α (embed j)
  let C := ∑ j : H.StageInterval k.val last, H.stageRegularizedAction j.val T (β j)
    (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val)
  refine ⟨β ⟨k.val, le_rfl, k.property.2⟩ w, C,
    ⟨hu, hw.1, hupper, hkw, β, (fun j => hα (embed j)), ?_, hstart, rfl, ?_, rfl⟩, ?_⟩
  · intro j
    apply (hint (embed j)).mono_set
    rw [uIcc_of_le (H.regularizedStage_bounds hu hw.1 hupper hkw j).2.1,
      uIcc_of_le (H.regularizedStage_bounds hu huv hupper hlower (embed j)).2.1]
    exact Icc_subset_Icc le_rfl
      (H.regularizedStageEnd_monotoneOn T j.val (hu.trans hw.1) (hu.trans huv) hw.2)
  · intro i hki hil
    exact hnodes i (k.property.1.trans hki) hil
  · exact H.sum_stageRegularizedAction_prefix_le_of_sum_le hu huv hupper hlower α hint
      (fun j t ht => hscalar j t ht (α j t)) hsum.le k hw hkw

theorem regularizedCost_ge_of_prefix_lower_bound
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {T B u v : ℝ} (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier) (q : (H.stage first).Carrier)
    (k : H.StageInterval first last) {w m : ℝ} (hw : w ∈ Icc u v)
    (hkw : T - w ^ 2 ∈ H.stageDomain k.val)
    (hlower : ∀ y : (H.stage k.val).Carrier,
      (m : WithTop ℝ) ≤ H.regularizedCost k.val last k.property.2 T B u w p y) :
    ((m - (2 * B / 3) * (v ^ 3 - w ^ 3) : ℝ) : WithTop ℝ) ≤
      H.regularizedCost first last hle T B u v p q := by
  rw [H.regularizedCost_eq_regularizedC1Cost first last hle T B u v hupper hscalar]
  by_cases hne : (H.regularizedC1ActionValues first last hle T u v p q).Nonempty
  · apply le_csInf (hne.image (fun A : ℝ => (A : WithTop ℝ)))
    rintro _ ⟨A, hA, rfl⟩
    have hu : 0 ≤ u := hA.1
    obtain ⟨y, C, hC, hCA⟩ :=
      H.exists_regularizedC1ActionValues_prefix_le first last hle hscalar p q hA k hw hkw
    have hscalar' : ∀ j : H.StageInterval k.val last,
        ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val),
        ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x := by
      intro j t ht x
      exact hscalar ⟨j.val, k.property.1.trans j.property.1, j.property.2⟩ t
        ⟨ht.1, ht.2.trans_le (H.regularizedStageEnd_monotoneOn T j.val
          (hu.trans hw.1) (hu.trans hA.2.1) hw.2)⟩ x
    have hmin := (hlower y).trans (H.regularizedCost_le_of_competitor
      k.val last k.property.2 T B u w p y
        (H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues
          k.val last k.property.2 hscalar' p y hC))
    apply WithTop.coe_le_coe.mpr
    have hmC : m ≤ C := WithTop.coe_le_coe.mp hmin
    linarith only [hmC, hCA]
  · rw [H.regularizedC1Cost_eq_top_of_no_competitor first last hle T u v p q
      (Set.not_nonempty_iff_eq_empty.mp hne)]
    exact le_top

theorem exists_lipschitz_spatial_cost_minimum_on_stage
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T B u a b : ℝ) (hab : a ≤ b)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hclock : ∀ s ∈ Icc a b, T - s ^ 2 ∈ H.stageDomain first)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T b j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier)
    (hfinite : ∃ q : (H.stage first).Carrier, H.regularizedCost first last hle T B u a p q ≠ ⊤) :
    ∃ (m : ℝ → ℝ) (C : ℝ≥0), LipschitzOnWith C m (Icc a b) ∧
      ∀ v ∈ Icc a b,
        sInf (range (H.regularizedCost first last hle T B u v p)) = (m v : WithTop ℝ) ∧
        ∃ q : (H.stage first).Carrier,
          H.regularizedCost first last hle T B u v p q = (m v : WithTop ℝ) := by
  classical
  obtain ⟨q₀, hq₀⟩ := hfinite
  have hsome : ¬ ∀ A ∈ H.regularizedActionValues first last hle T B u a p q₀, A = ⊤ :=
    fun h => hq₀ ((H.regularizedCost_eq_top_iff first last hle T B u a p q₀).mpr h)
  push Not at hsome
  obtain ⟨A₀, hA₀, hA₀top⟩ := hsome
  obtain ⟨A, hA⟩ := WithTop.ne_top_iff_exists.mp hA₀top
  rw [← hA] at hA₀
  have hu : 0 ≤ u := hA₀.1
  have hua : u ≤ a := hA₀.2.1
  have ha : 0 ≤ a := hu.trans hua
  have hb : 0 ≤ b := ha.trans hab
  have hfloor (v : ℝ) (hv : v ∈ Icc a b) : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x := by
    intro j t ht x
    exact hscalar j t ⟨ht.1, ht.2.trans_le
      (H.regularizedStageEnd_monotoneOn T j.val (ha.trans hv.1) hb hv.2)⟩ x
  obtain ⟨c₀, hc₀, _⟩ := H.exists_mem_regularizedC1ActionValues_lt_of_mem_regularizedActionValues
    first last hle hupper (hfloor a ⟨le_rfl, hab⟩) p q₀ hA₀ (ε := 1) zero_lt_one
  obtain ⟨K, hK, happend⟩ := H.exists_uniform_regularizedC1ActionValues_const_extension_le
    first last hle T u a b hupper hclock
  have hfiniteV (v : ℝ) (hv : v ∈ Icc a b) :
      ∃ q : (H.stage first).Carrier, H.regularizedCost first last hle T B u v p q ≠ ⊤ := by
    obtain ⟨c, hc, _⟩ := happend a ⟨le_rfl, hab⟩ v hv hv.1 p q₀ c₀ hc₀ 1 zero_lt_one
    refine ⟨q₀, ne_top_of_le_ne_top (b := (c : WithTop ℝ)) WithTop.coe_ne_top ?_⟩
    exact H.regularizedCost_le_of_competitor first last hle T B u v p q₀
      (H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues
        first last hle (hfloor v hv) p q₀ hc)
  have hminV (v : ℝ) (hv : v ∈ Icc a b) :
      ∃ (q : (H.stage first).Carrier) (m : ℝ),
        (m : WithTop ℝ) ∈ H.regularizedActionValues first last hle T B u v p q ∧
        H.regularizedCost first last hle T B u v p q = (m : WithTop ℝ) ∧
        ∀ y : (H.stage first).Carrier,
          (m : WithTop ℝ) ≤ H.regularizedCost first last hle T B u v p y := by
    obtain ⟨q, m, γ, hAC, hInt, hstart, hend, hnodes, haction, hmember, hcost, hmin⟩ :=
      H.exists_regularizedCost_spatial_minimizer first last hle T B u v hupper
        (hfloor v hv) p (hfiniteV v hv)
    exact ⟨q, m, hmember, hcost, hmin⟩
  choose q m hmember hcost hmin using hminV
  let value : ℝ → ℝ := fun v => if hv : v ∈ Icc a b then m v hv else 0
  have hvalue (v : ℝ) (hv : v ∈ Icc a b) : value v = m v hv := dite_eq_left hv
  have hforward {w v : ℝ} (hw : w ∈ Icc a b) (hv : v ∈ Icc a b) (hwv : w ≤ v) :
      m v hv ≤ m w hw + K * (v - w) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨c, hc, hcm⟩ := H.exists_mem_regularizedC1ActionValues_lt_of_mem_regularizedActionValues
      first last hle hupper (hfloor w hw) p (q w hw) (hmember w hw) (half_pos hε)
    obtain ⟨d, hd, hdc⟩ := happend w hw v hv hwv p (q w hw) c hc (ε / 2) (half_pos hε)
    have hm := (hmin v hv (q w hw)).trans (H.regularizedCost_le_of_competitor
      first last hle T B u v p (q w hw)
        (H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues
          first last hle (hfloor v hv) p (q w hw) hd))
    have hmd : m v hv ≤ d := WithTop.coe_le_coe.mp hm
    linarith only [hmd, hdc, hcm]
  have hreverse {w v : ℝ} (hw : w ∈ Icc a b) (hv : v ∈ Icc a b) (hwv : w ≤ v) :
      m w hw ≤ m v hv + (2 * B / 3) * (v ^ 3 - w ^ 3) := by
    have hh := H.regularizedCost_ge_of_prefix_lower_bound first last hle hupper (hfloor v hv)
      p (q v hv) ⟨first, le_rfl, hle⟩ (w := w) (m := m w hw)
      ⟨hua.trans hw.1, hwv⟩ (hclock w hw) (hmin w hw)
    rw [hcost v hv] at hh
    have hh' := WithTop.coe_le_coe.mp hh
    exact sub_le_iff_le_add.mp hh'
  let L : ℝ := max K (2 * |B| * b ^ 2)
  have hL : 0 ≤ L := hK.trans (le_max_left _ _)
  have hcubic {w v : ℝ} (hw : w ∈ Icc a b) (hv : v ∈ Icc a b) (hwv : w ≤ v) :
      (2 * B / 3) * (v ^ 3 - w ^ 3) ≤ L * (v - w) := by
    have hw0 := ha.trans hw.1
    have hv0 := ha.trans hv.1
    have hww := (sq_le_sq₀ hw0 hb).mpr hw.2
    have hvv := (sq_le_sq₀ hv0 hb).mpr hv.2
    have hwv' : v * w ≤ b ^ 2 := by
      simpa only [pow_two] using mul_le_mul hv.2 hw.2 hw0 hb
    have hquad : v ^ 2 + v * w + w ^ 2 ≤ 3 * b ^ 2 := by
      calc
        _ ≤ b ^ 2 + b ^ 2 + b ^ 2 := add_le_add (add_le_add hvv hwv') hww
        _ = 3 * b ^ 2 := by ring
    have hdiff : v ^ 3 - w ^ 3 = (v - w) * (v ^ 2 + v * w + w ^ 2) := by ring
    have hdiff0 : 0 ≤ v ^ 3 - w ^ 3 := sub_nonneg.mpr (pow_le_pow_left₀ hw0 hwv 3)
    calc
      _ ≤ (2 * |B| / 3) * (v ^ 3 - w ^ 3) := by gcongr; exact le_abs_self B
      _ ≤ (2 * |B| * b ^ 2) * (v - w) := by
        rw [hdiff]
        have hh := mul_le_mul_of_nonneg_left hquad
          (mul_nonneg (by positivity : 0 ≤ 2 * |B| / 3) (sub_nonneg.mpr hwv))
        convert hh using 1 <;> ring
      _ ≤ L * (v - w) := mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hwv)
  have hdist {w v : ℝ} (hw : w ∈ Icc a b) (hv : v ∈ Icc a b) (hwv : w ≤ v) :
      dist (value w) (value v) ≤ L * dist w v := by
    rw [hvalue w hw, hvalue v hv, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hwv)]
    apply abs_le.mpr
    constructor
    · have hh := hforward hw hv hwv
      have hKL := mul_le_mul_of_nonneg_right (le_max_left K (2 * |B| * b ^ 2)) (sub_nonneg.mpr hwv)
      linarith only [hh, hKL]
    · have hh := hreverse hw hv hwv
      have hbound := hcubic hw hv hwv
      linarith only [hh, hbound]
  refine ⟨value, ⟨L, hL⟩, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro w hw v hv
    rcases le_total w v with hwv | hvw
    · exact hdist hw hv hwv
    · change dist (value w) (value v) ≤ L * dist w v
      simpa only [dist_comm] using hdist hv hw hvw
  · intro v hv
    rw [hvalue v hv]
    refine ⟨?_, q v hv, hcost v hv⟩
    apply IsLeast.csInf_eq
    exact ⟨⟨q v hv, hcost v hv⟩, by rintro z ⟨y, rfl⟩; exact hmin v hv y⟩

theorem continuousOn_sInf_regularizedCost_on_stage
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T B u a b : ℝ) (hab : a ≤ b)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hclock : ∀ s ∈ Icc a b, T - s ^ 2 ∈ H.stageDomain first)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T b j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier)
    (hfinite : ∃ q : (H.stage first).Carrier, H.regularizedCost first last hle T B u a p q ≠ ⊤) :
    ContinuousOn (fun v : ℝ => sInf (range (H.regularizedCost first last hle T B u v p))) (Icc a b) := by
  obtain ⟨m, C, hLip, hm⟩ := H.exists_lipschitz_spatial_cost_minimum_on_stage first last hle
    T B u a b hab hupper hclock hscalar p hfinite
  exact (WithTop.continuous_coe.comp_continuousOn hLip.continuousOn).congr (fun v hv => (hm v hv).1)

theorem continuousOn_sInf_regularizedCost_on_stage_of_terminal_ne_top
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T B u a b : ℝ) (hua : u ≤ a) (hab : a ≤ b)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hclock : ∀ s ∈ Icc a b, T - s ^ 2 ∈ H.stageDomain first)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T b j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier)
    (hfinite : ∃ q : (H.stage first).Carrier, H.regularizedCost first last hle T B u b p q ≠ ⊤) :
    ContinuousOn (fun v : ℝ => sInf (range (H.regularizedCost first last hle T B u v p))) (Icc a b) := by
  obtain ⟨q, hq⟩ := hfinite
  have hsome : ¬ ∀ A ∈ H.regularizedActionValues first last hle T B u b p q, A = ⊤ :=
    fun h => hq ((H.regularizedCost_eq_top_iff first last hle T B u b p q).mpr h)
  push Not at hsome
  obtain ⟨A, hA, hAtop⟩ := hsome
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hAtop
  rw [← hr] at hA
  have hu : 0 ≤ u := hA.1
  obtain ⟨c, hc, _⟩ := H.exists_mem_regularizedC1ActionValues_lt_of_mem_regularizedActionValues
    first last hle hupper hscalar p q hA (ε := 1) zero_lt_one
  obtain ⟨y, C, hC, _⟩ := H.exists_regularizedC1ActionValues_prefix_le first last hle
    hscalar p q hc ⟨first, le_rfl, hle⟩ ⟨hua, hab⟩ (hclock a ⟨le_rfl, hab⟩)
  have hfloor : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T a j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x := by
    intro j t ht x
    exact hscalar j t ⟨ht.1, ht.2.trans_le
      (H.regularizedStageEnd_monotoneOn T j.val (hu.trans hua) (hu.trans hA.2.1) hab)⟩ x
  apply H.continuousOn_sInf_regularizedCost_on_stage first last hle T B u a b hab hupper hclock hscalar p
  refine ⟨y, ne_top_of_le_ne_top (b := (C : WithTop ℝ)) WithTop.coe_ne_top ?_⟩
  exact H.regularizedCost_le_of_competitor first last hle T B u a p y
    (H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues first last hle hfloor p y hC)

theorem tendsto_sInf_regularizedCost_left
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T B u v : ℝ) (huv : u < v)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ t ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T v j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - t ^ 2)) x)
    (p : (H.stage last).Carrier)
    (hfinite : ∃ q : (H.stage first).Carrier, H.regularizedCost first last hle T B u v p q ≠ ⊤) :
    Tendsto (fun w : ℝ => sInf (range (H.regularizedCost first last hle T B u w p)))
      (𝓝[<] v) (𝓝 (sInf (range (H.regularizedCost first last hle T B u v p)))) := by
  obtain ⟨q, hq⟩ := hfinite
  have hne : (H.regularizedActionValues first last hle T B u v p q).Nonempty := by
    by_contra h
    exact hq (H.regularizedCost_eq_top_of_no_competitor first last hle T B u v p q
      (Set.not_nonempty_iff_eq_empty.mp h))
  obtain ⟨_, hvalue⟩ := hne
  have hu : 0 ≤ u := hvalue.1
  have hv : 0 ≤ v := hu.trans huv.le
  have hpast : T - v ^ 2 ∈ H.stageDomain first := hvalue.2.2.2.1
  have hstrict : T - v ^ 2 < H.stageEndTime first := by
    cases first using Fin.lastCases with
    | cast i =>
      have hpast' : T - v ^ 2 ∈ Ico (H.time i.castSucc) (H.time i.succ) := by
        simpa only [stageDomain, Fin.lastCases_castSucc] using hpast
      simpa only [stageEndTime_castSucc] using hpast'.2
    | last =>
      have hlast : last = Fin.last H.eventCount := le_antisymm (Fin.le_last _) hle
      subst last
      have hbound := H.le_stageEndTime_of_mem_stageDomain hupper
      have hsq := (sq_lt_sq₀ hu hv).mpr huv
      linarith
  have hnear : ∀ᶠ w in 𝓝 v, T - w ^ 2 < H.stageEndTime first :=
    ((continuous_const.sub (continuous_id.pow 2)).continuousAt).eventually (Iio_mem_nhds hstrict)
  have hnearLT : ∀ᶠ w in 𝓝[<] v, u < w ∧ T - w ^ 2 < H.stageEndTime first :=
    (Filter.Eventually.and (Ioi_mem_nhds huv) hnear).filter_mono nhdsWithin_le_nhds
  obtain ⟨a, hav, ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hnearLT
  change a < v at hav
  obtain ⟨a', haa', ha'v⟩ := exists_between hav
  have hua' : u < a' := (ha ⟨haa', ha'v⟩).1
  have hclock : ∀ r ∈ Icc a' v, T - r ^ 2 ∈ H.stageDomain first := by
    intro r hr
    rcases hr.2.eq_or_lt with rfl | hrv
    · exact hpast
    · apply H.mem_stageDomain_of_mem_Ioo
      have hsq := (sq_lt_sq₀ ((hu.trans hua'.le).trans hr.1) hv).mpr hrv
      exact ⟨by linarith [H.time_le_of_mem_stageDomain hpast],
        (ha ⟨haa'.trans_le hr.1, hrv⟩).2⟩
  have hc := H.continuousOn_sInf_regularizedCost_on_stage_of_terminal_ne_top first last hle
    T B u a' v hua'.le ha'v.le hupper hclock hscalar p ⟨q, hq⟩
  exact (hc v ⟨ha'v.le, le_rfl⟩).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsLT ha'v)))

theorem continuousAt_sInf_regularizedCost_of_mem_stage_interior
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T B u v : ℝ) (huv : u < v)
    (hupper : T - u ^ 2 ∈ H.stageDomain last)
    (hclock : T - v ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first))
    (hfloor : ∀ j : Fin (H.eventCount + 1), ∀ s ∈ H.stageDomain j,
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x)
    (p : (H.stage last).Carrier)
    (hfinite : ∃ q : (H.stage first).Carrier, H.regularizedCost first last hle T B u v p q ≠ ⊤) :
    ContinuousAt (fun w : ℝ => sInf (range (H.regularizedCost first last hle T B u w p))) v := by
  have hnear : ∀ᶠ r in 𝓝 v, u < r ∧ T - r ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first) := by
    have hc : ContinuousAt (fun r : ℝ => T - r ^ 2) v := by fun_prop
    exact Filter.Eventually.and (Ioi_mem_nhds huv) (hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds hclock))
  obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff.mp hnear
  let a := v - δ / 2
  let b := v + δ / 2
  have hav : a < v := by dsimp only [a]; linarith
  have hvb : v < b := by dsimp only [b]; linarith
  have hband (r : ℝ) (hr : r ∈ Icc a b) :
      u < r ∧ T - r ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first) := by
    apply hδbound
    rw [Real.dist_eq, abs_lt]
    dsimp only [a, b] at hr
    constructor <;> linarith [hr.1, hr.2]
  have hbandClock : ∀ r ∈ Icc a b, T - r ^ 2 ∈ H.stageDomain first :=
    fun r hr => H.mem_stageDomain_of_mem_Ioo (hband r hr).2
  have hscalar (w : ℝ) : ∀ j : H.StageInterval first last,
      ∀ r ∈ Ioo (H.regularizedStageStart T u j.val) (H.regularizedStageEnd T w j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (T - r ^ 2)) x :=
    fun j r hr x => hfloor j.val (T - r ^ 2) (H.mapsTo_regularizedStage_Ioo T u w j.val hr) x
  obtain ⟨q, hq⟩ := hfinite
  have hsome : ¬ ∀ A ∈ H.regularizedActionValues first last hle T B u v p q, A = ⊤ :=
    fun h => hq ((H.regularizedCost_eq_top_iff first last hle T B u v p q).mpr h)
  push Not at hsome
  obtain ⟨A, hA, hAtop⟩ := hsome
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hAtop
  rw [← hr] at hA
  obtain ⟨C, hC, _⟩ := H.exists_mem_regularizedC1ActionValues_lt_of_mem_regularizedActionValues
    first last hle hupper (hscalar v) p q hA (ε := 1) zero_lt_one
  obtain ⟨K, _, happend⟩ := H.exists_uniform_regularizedC1ActionValues_const_extension_le
    first last hle T u a b hupper hbandClock
  obtain ⟨C', hC', _⟩ := happend v ⟨hav.le, hvb.le⟩ b ⟨(hav.trans hvb).le, le_rfl⟩
    hvb.le p q C hC 1 zero_lt_one
  have hfiniteB : H.regularizedCost first last hle T B u b p q ≠ ⊤ :=
    ne_top_of_le_ne_top (b := (C' : WithTop ℝ)) WithTop.coe_ne_top
      (H.regularizedCost_le_of_competitor first last hle T B u b p q
        (H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues
          first last hle (hscalar b) p q hC'))
  have hcont := H.continuousOn_sInf_regularizedCost_on_stage_of_terminal_ne_top first last hle
    T B u a b (hband a ⟨le_rfl, (hav.trans hvb).le⟩).1.le (hav.trans hvb).le
    hupper hbandClock (hscalar b) p ⟨q, hfiniteB⟩
  exact (hcont v ⟨hav.le, hvb.le⟩).continuousAt (Icc_mem_nhds hav hvb)

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u})

theorem continuousAt_regularizedSpatialCost_of_eq_sqrt
    (t : Icc (0 : ℝ) H.horizon) (B : ℝ) (p : (H.stageAt t).Carrier)
    (v : Icc (0 : ℝ) (Real.sqrt t.val))
    (hvmax : v.val = Real.sqrt t.val)
    (hfloor : ∀ (j : Fin (H.eventCount + 1)) (s : ℝ), s ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x)
    (hfinite : ∃ q : (H.stage 0).Carrier,
      H.regularizedCost 0 (H.activeStage t) (Fin.zero_le _) t B 0 v.val p q ≠ ⊤) :
    ContinuousAt (H.regularizedSpatialCost t B p) v := by
  by_cases hvzero : v.val = 0
  · have heq : H.regularizedSpatialCost t B p =
        fun _ => H.regularizedSpatialCost t B p v := by
      funext w
      have hw : w = v := by
        apply Subtype.ext
        calc
          w.val = 0 := le_antisymm (w.property.2.trans_eq (hvmax.symm.trans hvzero))
            w.property.1
          _ = v.val := hvzero.symm
      rw [hw]
    rw [heq]
    exact continuousAt_const
  have hv : 0 < v.val := lt_of_le_of_ne v.property.1 (Ne.symm hvzero)
  have hclock : t.val - v.val ^ 2 = 0 := by
    rw [hvmax, Real.sq_sqrt t.property.1, sub_self]
  have hupper : t.val - (0 : ℝ) ^ 2 ∈ H.stageDomain (H.activeStage t) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using H.activeStage_mem t
  have hscalar (j : H.StageInterval 0 (H.activeStage t))
      (r : ℝ) (hr : r ∈ Ioo (H.regularizedStageStart t 0 j.val)
        (H.regularizedStageEnd t v.val j.val)) (x : (H.stage j.val).Carrier) :
      -B ≤ metricScalarAt (H.stageMetric j.val (t.val - r ^ 2)) x :=
    hfloor j.val _ (H.mapsTo_regularizedStage_Ioo t 0 v.val j.val hr) x
  let f : ℝ → WithTop ℝ := fun w =>
    sInf (range (H.regularizedCost 0 (H.activeStage t) (Fin.zero_le _) t B 0 w p))
  have hleft : ContinuousWithinAt f (Iio v.val) v.val :=
    H.tendsto_sInf_regularizedCost_left 0 (H.activeStage t) (Fin.zero_le _) t B 0 v.val
      hv hupper hscalar p hfinite
  have hclosed : ContinuousWithinAt f (Iic v.val) v.val :=
    continuousWithinAt_Iio_iff_Iic.mp hleft
  have hcont : ContinuousAt (fun w : Icc (0 : ℝ) (Real.sqrt t.val) => f w.val) v :=
    (continuousWithinAt_iff_continuousAt_domRestrict f v.property).mp
      (hclosed.mono (by intro w hw; exact hw.2.trans_eq hvmax.symm))
  have hswitch := H.eventually_activeStage_eq_zero_of_backward_clock_eq_zero hclock
  have heq : H.regularizedSpatialCost t B p =ᶠ[𝓝 v]
      (fun w : Icc (0 : ℝ) (Real.sqrt t.val) => f w.val) := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually hswitch] with w hw
    have hsq : w.val ^ 2 ≤ t.val := (Real.le_sqrt w.property.1 t.property.1).mp w.property.2
    have hrange : t.val - w.val ^ 2 ∈ Icc 0 H.horizon :=
      ⟨sub_nonneg.mpr hsq, (sub_le_self _ (sq_nonneg _)).trans t.property.2⟩
    apply H.regularizedSpatialCost_eq_of_mem_stageDomain t B p w 0 (Fin.zero_le _)
    exact (H.mem_stageDomain_iff ⟨t.val - w.val ^ 2, hrange⟩ 0).mpr (hw hrange)
  exact (continuousAt_congr heq).mpr hcont

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u})

theorem regularizedSpatialCost_le_add_cubic_of_le
    (t : Icc (0 : ℝ) H.horizon) (B : ℝ) (p : (H.stageAt t).Carrier)
    (hfloor : ∀ (j : Fin (H.eventCount + 1)) (s : ℝ), s ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x)
    (w v : Icc (0 : ℝ) (Real.sqrt t.val)) (hwv : w ≤ v) :
    H.regularizedSpatialCost t B p w ≤ H.regularizedSpatialCost t B p v +
      (((2 * B / 3) * (v.val ^ 3 - w.val ^ 3) : ℝ) : WithTop ℝ) := by
  by_cases hvtop : H.regularizedSpatialCost t B p v = ⊤
  · simp only [hvtop, WithTop.top_add, le_top]
  let clock (x : Icc (0 : ℝ) (Real.sqrt t.val)) : Icc (0 : ℝ) H.horizon :=
    ⟨t.val - x.val ^ 2, by
      have hsquare := (Real.le_sqrt x.property.1 t.property.1).mp x.property.2
      exact ⟨sub_nonneg.mpr hsquare, (sub_le_self _ (sq_nonneg _)).trans t.property.2⟩⟩
  have hclock (x : Icc (0 : ℝ) (Real.sqrt t.val)) : clock x ≤ t := by
    change t.val - x.val ^ 2 ≤ t.val
    exact sub_le_self _ (sq_nonneg _)
  have hclockvw : clock v ≤ clock w := by
    change t.val - v.val ^ 2 ≤ t.val - w.val ^ 2
    exact sub_le_sub_left (pow_le_pow_left₀ w.property.1 hwv 2) _
  let first := H.activeStage (clock v)
  let last := H.activeStage t
  let k : H.StageInterval first last :=
    ⟨H.activeStage (clock w), H.activeStage_mono hclockvw, H.activeStage_mono (hclock w)⟩
  have hle : first ≤ last := H.activeStage_mono (hclock v)
  have hupper : t.val - (0 : ℝ) ^ 2 ∈ H.stageDomain last := by
    simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using H.activeStage_mem t
  have hkw : t.val - w.val ^ 2 ∈ H.stageDomain k.val := H.activeStage_mem (clock w)
  have hvclock : t.val - v.val ^ 2 ∈ H.stageDomain first := H.activeStage_mem (clock v)
  have hscalar : ∀ j : H.StageInterval first last,
      ∀ s ∈ Ioo (H.regularizedStageStart t 0 j.val) (H.regularizedStageEnd t v.val j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (t.val - s ^ 2)) x :=
    fun j s hs x => hfloor j.val _ (H.mapsTo_regularizedStage_Ioo t 0 v.val j.val hs) x
  have hscalarw : ∀ j : H.StageInterval k.val last,
      ∀ s ∈ Ioo (H.regularizedStageStart t 0 j.val) (H.regularizedStageEnd t w.val j.val),
      ∀ x : (H.stage j.val).Carrier, -B ≤ metricScalarAt (H.stageMetric j.val (t.val - s ^ 2)) x :=
    fun j s hs x => hfloor j.val _ (H.mapsTo_regularizedStage_Ioo t 0 w.val j.val hs) x
  have hvEq := H.regularizedSpatialCost_eq_of_mem_stageDomain t B p v first hle hvclock
  have hwEq := H.regularizedSpatialCost_eq_of_mem_stageDomain t B p w k.val k.property.2 hkw
  rw [hvEq] at hvtop
  rw [hvEq, hwEq]
  have hnonempty : (range (H.regularizedCost first last hle t B 0 v.val p)).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, WithTop.sInf_empty] at hvtop
    exact hvtop rfl
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := exists_lt_of_csInf_lt hnonempty (lt_top_iff_ne_top.mpr hvtop)
  have hsome : ¬ ∀ A ∈ H.regularizedActionValues first last hle t B 0 v.val p q, A = ⊤ :=
    fun h => (ne_top_of_lt hq) ((H.regularizedCost_eq_top_iff first last hle t B 0 v.val p q).mpr h)
  push Not at hsome
  obtain ⟨A, hA, hAtop⟩ := hsome
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hAtop
  rw [← ha] at hA
  obtain ⟨c, hc, _⟩ := H.exists_mem_regularizedC1ActionValues_lt_of_mem_regularizedActionValues
    first last hle hupper hscalar p q hA (ε := 1) zero_lt_one
  obtain ⟨y, d, hd, _⟩ := H.exists_regularizedC1ActionValues_prefix_le first last hle hscalar
    p q hc k ⟨w.property.1, hwv⟩ hkw
  have hdAC := H.coe_mem_regularizedActionValues_of_mem_regularizedC1ActionValues
    k.val last k.property.2 hscalarw p y hd
  have hbddw : BddBelow (range (H.regularizedCost k.val last k.property.2 t B 0 w.val p)) := by
    refine ⟨(-(2 * B / 3) * (w.val ^ 3 - 0 ^ 3) : ℝ), ?_⟩
    rintro _ ⟨z, rfl⟩
    exact H.regularizedCost_ge k.val last k.property.2 t B 0 w.val p z
  have hwfinite : sInf (range (H.regularizedCost k.val last k.property.2 t B 0 w.val p)) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top ((csInf_le hbddw (mem_range_self y)).trans
      (H.regularizedCost_le_of_competitor k.val last k.property.2 t B 0 w.val p y hdAC))
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hwfinite
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hvtop
  have hbound : (((m - (2 * B / 3) * (v.val ^ 3 - w.val ^ 3) : ℝ)) : WithTop ℝ) ≤
      sInf (range (H.regularizedCost first last hle t B 0 v.val p)) := by
    apply le_csInf hnonempty
    rintro _ ⟨z, rfl⟩
    apply H.regularizedCost_ge_of_prefix_lower_bound first last hle hupper hscalar p z k
      ⟨w.property.1, hwv⟩ hkw
    intro x
    rw [hm]
    exact csInf_le hbddw (mem_range_self x)
  rw [← hn, WithTop.coe_le_coe] at hbound
  rw [← hm, ← hn, ← WithTop.coe_add, WithTop.coe_le_coe]
  linarith only [hbound]

theorem monotone_regularizedSpatialCost_add_cubic
    (t : Icc (0 : ℝ) H.horizon) (B : ℝ) (p : (H.stageAt t).Carrier)
    (hfloor : ∀ (j : Fin (H.eventCount + 1)) (s : ℝ), s ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x) :
    Monotone (fun v : Icc (0 : ℝ) (Real.sqrt t.val) =>
      H.regularizedSpatialCost t B p v + (((2 * B / 3) * v.val ^ 3 : ℝ) : WithTop ℝ)) := by
  intro w v hwv
  have h := add_le_add (H.regularizedSpatialCost_le_add_cubic_of_le
    t B p hfloor w v hwv) (le_refl (((2 * B / 3) * w.val ^ 3 : ℝ) : WithTop ℝ))
  simpa only [add_assoc, ← WithTop.coe_add,
    show (2 * B / 3) * (v.val ^ 3 - w.val ^ 3) + (2 * B / 3) * w.val ^ 3 =
      (2 * B / 3) * v.val ^ 3 by ring] using h

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem regularizedSpatialCost_ne_top_of_frequently_ne_top_left
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (B : ℝ)
    (p : (H.stageAt t).Carrier) (v : Icc (0 : ℝ) (Real.sqrt t.val))
    (hfloor : ∀ (j : Fin (H.eventCount + 1)) (s : ℝ), s ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x)
    (hfinite : ∃ᶠ w in 𝓝[<] v, H.regularizedSpatialCost t B p w ≠ ⊤) :
    H.regularizedSpatialCost t B p v ≠ ⊤ := by
  classical
  obtain ⟨w₀, _, hw₀⟩ := (hfinite.and_eventually self_mem_nhdsWithin).exists
  have hv : 0 < v.val := w₀.property.1.trans_lt hw₀
  have hphysical : t.val - v.val ^ 2 ∈ Icc 0 H.horizon := by
    have hsq : v.val ^ 2 ≤ t.val := (Real.le_sqrt v.property.1 t.property.1).mp v.property.2
    exact ⟨sub_nonneg.mpr hsq, (sub_le_self _ (sq_nonneg _)).trans t.property.2⟩
  let s : Icc (0 : ℝ) H.horizon := ⟨t.val - v.val ^ 2, hphysical⟩
  let first := H.activeStage s
  let last := H.activeStage t
  have hle : first ≤ last := H.activeStage_mono (by
    change t.val - v.val ^ 2 ≤ t.val
    exact sub_le_self _ (sq_nonneg _))
  have hpast : t.val - v.val ^ 2 ∈ H.stageDomain first := H.activeStage_mem s
  have hupper : t.val - (0 : ℝ) ^ 2 ∈ H.stageDomain last := by
    simpa only [zero_pow two_ne_zero, sub_zero] using H.activeStage_mem t
  have hstrict : t.val - v.val ^ 2 < H.stageEndTime first := by
    cases hfirst : first using Fin.lastCases with
    | cast i =>
      have hpast' : t.val - v.val ^ 2 ∈ Ico (H.time i.castSucc) (H.time i.succ) := by
        simpa only [hfirst, stageDomain, Fin.lastCases_castSucc] using hpast
      simpa only [stageEndTime_castSucc] using hpast'.2
    | last =>
      have hlast : last = Fin.last H.eventCount := le_antisymm (Fin.le_last _) (by simpa only [hfirst] using hle)
      have hbound := H.le_stageEndTime_of_mem_stageDomain hupper
      rw [hlast] at hbound
      have hsquare := sq_pos_of_pos hv
      linarith
  have hnear : ∀ᶠ w : Icc (0 : ℝ) (Real.sqrt t.val) in 𝓝 v,
      t.val - w.val ^ 2 < H.stageEndTime first := by
    exact ((continuous_const.sub (continuous_subtype_val.pow 2)).continuousAt).eventually
      (Iio_mem_nhds hstrict)
  obtain ⟨w, hwfinite, hwstrict, hwv⟩ := (hfinite.and_eventually
    ((hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have hwv' : w.val < v.val := hwv
  have hclock : ∀ r ∈ Icc w.val v.val, t.val - r ^ 2 ∈ H.stageDomain first := by
    intro r hr
    rcases hr.2.eq_or_lt with rfl | hrv
    · exact hpast
    · apply H.mem_stageDomain_of_mem_Ioo
      have hsq := (sq_lt_sq₀ (w.property.1.trans hr.1) hv.le).mpr hrv
      have hsqw := pow_le_pow_left₀ w.property.1 hr.1 2
      exact ⟨by linarith [H.time_le_of_mem_stageDomain hpast], by linarith⟩
  have hscalar (j : H.StageInterval first last) (r : ℝ)
      (hr : r ∈ Ioo (H.regularizedStageStart t 0 j.val)
        (H.regularizedStageEnd t v.val j.val)) (x : (H.stage j.val).Carrier) :
      -B ≤ metricScalarAt (H.stageMetric j.val (t.val - r ^ 2)) x :=
    hfloor j.val _ (H.mapsTo_regularizedStage_Ioo t 0 v.val j.val hr) x
  have hwclock := hclock w.val ⟨le_rfl, hwv'.le⟩
  rw [H.regularizedSpatialCost_eq_of_mem_stageDomain t B p w first hle hwclock] at hwfinite
  have hne : (range (H.regularizedCost first last hle t B 0 w.val p)).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, WithTop.sInf_empty] at hwfinite
    exact hwfinite rfl
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := exists_lt_of_csInf_lt hne (lt_top_iff_ne_top.mpr hwfinite)
  obtain ⟨m, C, hLip, hm⟩ := H.exists_lipschitz_spatial_cost_minimum_on_stage
    first last hle t B 0 w.val v.val hwv'.le hupper hclock hscalar p ⟨q, ne_top_of_lt hq⟩
  rw [H.regularizedSpatialCost_eq_of_mem_stageDomain t B p v first hle hpast,
    (hm v.val ⟨hwv'.le, le_rfl⟩).1]
  exact WithTop.coe_ne_top

theorem continuousWithinAt_regularizedSpatialCost_left
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (B : ℝ)
    (p : (H.stageAt t).Carrier) (v : Icc (0 : ℝ) (Real.sqrt t.val))
    (hfloor : ∀ (j : Fin (H.eventCount + 1)) (s : ℝ), s ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x) :
    ContinuousWithinAt (H.regularizedSpatialCost t B p) (Iio v) v := by
  classical
  by_cases htop : H.regularizedSpatialCost t B p v = ⊤
  · have hnot : ¬ ∃ᶠ w in 𝓝[<] v, H.regularizedSpatialCost t B p w ≠ ⊤ := by
      intro hfinite
      exact H.regularizedSpatialCost_ne_top_of_frequently_ne_top_left t B p v hfloor hfinite htop
    have hevent : ∀ᶠ w in 𝓝[<] v, H.regularizedSpatialCost t B p w = ⊤ := by
      simpa only [Filter.Frequently, not_not] using hnot
    have heq : H.regularizedSpatialCost t B p =ᶠ[𝓝[<] v] fun _ => ⊤ := by
      filter_upwards [hevent] with x hx
      exact hx
    change Tendsto (H.regularizedSpatialCost t B p) (𝓝[<] v)
      (𝓝 (H.regularizedSpatialCost t B p v))
    rw [htop]
    exact tendsto_const_nhds.congr' heq.symm
  by_cases hv : 0 < v.val
  swap
  · have hempty : Iio v = (∅ : Set (Icc (0 : ℝ) (Real.sqrt t.val))) := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hv (w.property.1.trans_lt hw)
    rw [hempty]
    simp only [ContinuousWithinAt, nhdsWithin_empty, tendsto_bot]
  have hphysical : t.val - v.val ^ 2 ∈ Icc 0 H.horizon := by
    have hsq : v.val ^ 2 ≤ t.val := (Real.le_sqrt v.property.1 t.property.1).mp v.property.2
    exact ⟨sub_nonneg.mpr hsq, (sub_le_self _ (sq_nonneg _)).trans t.property.2⟩
  let s : Icc (0 : ℝ) H.horizon := ⟨t.val - v.val ^ 2, hphysical⟩
  let first := H.activeStage s
  let last := H.activeStage t
  have hle : first ≤ last := H.activeStage_mono (by
    change t.val - v.val ^ 2 ≤ t.val
    exact sub_le_self _ (sq_nonneg _))
  have hpast : t.val - v.val ^ 2 ∈ H.stageDomain first := H.activeStage_mem s
  have hupper : t.val - (0 : ℝ) ^ 2 ∈ H.stageDomain last := by
    simpa only [zero_pow two_ne_zero, sub_zero] using H.activeStage_mem t
  have hstrict : t.val - v.val ^ 2 < H.stageEndTime first := by
    cases hfirst : first using Fin.lastCases with
    | cast i =>
      have hpast' : t.val - v.val ^ 2 ∈ Ico (H.time i.castSucc) (H.time i.succ) := by
        simpa only [hfirst, stageDomain, Fin.lastCases_castSucc] using hpast
      simpa only [stageEndTime_castSucc] using hpast'.2
    | last =>
      have hlast : last = Fin.last H.eventCount :=
        le_antisymm (Fin.le_last _) (by simpa only [hfirst] using hle)
      have hbound := H.le_stageEndTime_of_mem_stageDomain hupper
      rw [hlast] at hbound
      have hsquare := sq_pos_of_pos hv
      linarith
  have hnear : ∀ᶠ w : Icc (0 : ℝ) (Real.sqrt t.val) in 𝓝 v,
      t.val - w.val ^ 2 < H.stageEndTime first := by
    exact ((continuous_const.sub (continuous_subtype_val.pow 2)).continuousAt).eventually
      (Iio_mem_nhds hstrict)
  have hscalar (j : H.StageInterval first last) (r : ℝ)
      (hr : r ∈ Ioo (H.regularizedStageStart t 0 j.val)
        (H.regularizedStageEnd t v.val j.val)) (x : (H.stage j.val).Carrier) :
      -B ≤ metricScalarAt (H.stageMetric j.val (t.val - r ^ 2)) x :=
    hfloor j.val _ (H.mapsTo_regularizedStage_Ioo t 0 v.val j.val hr) x
  have hvalue := H.regularizedSpatialCost_eq_of_mem_stageDomain t B p v first hle hpast
  have hfinite := htop
  rw [hvalue] at hfinite
  have hne : (range (H.regularizedCost first last hle t B 0 v.val p)).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, WithTop.sInf_empty] at hfinite
    exact hfinite rfl
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := exists_lt_of_csInf_lt hne (lt_top_iff_ne_top.mpr hfinite)
  have hleft := H.tendsto_sInf_regularizedCost_left first last hle t B 0 v.val
    hv hupper hscalar p ⟨q, ne_top_of_lt hq⟩
  have hmap : Tendsto (fun w : Icc (0 : ℝ) (Real.sqrt t.val) => w.val)
      (𝓝[<] v) (𝓝[<] v.val) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hw
  have heq : H.regularizedSpatialCost t B p =ᶠ[𝓝[<] v]
      (fun w => sInf (range (H.regularizedCost first last hle t B 0 w.val p))) := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hwv
    apply H.regularizedSpatialCost_eq_of_mem_stageDomain t B p w first hle
    apply H.mem_stageDomain_of_mem_Ioo
    have hsq := (sq_lt_sq₀ w.property.1 hv.le).mpr (show w.val < v.val from hwv)
    exact ⟨by linarith [H.time_le_of_mem_stageDomain hpast], hw⟩
  change Tendsto (H.regularizedSpatialCost t B p) (𝓝[<] v)
    (𝓝 (H.regularizedSpatialCost t B p v))
  rw [hvalue]
  exact (hleft.comp hmap).congr' heq.symm

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem lowerSemicontinuous_regularizedSpatialCost
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (B : ℝ)
    (p : (H.stageAt t).Carrier)
    (hfloor : ∀ (j : Fin (H.eventCount + 1)) (s : ℝ), s ∈ H.stageDomain j →
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x) :
    LowerSemicontinuous (H.regularizedSpatialCost t B p) := by
  intro v
  apply WithTop.lowerSemicontinuousAt_of_continuousWithinAt_Iic_of_monotone_add
    (H.monotone_regularizedSpatialCost_add_cubic t B p hfloor)
  · exact continuousWithinAt_Iio_iff_Iic.mp
      (H.continuousWithinAt_regularizedSpatialCost_left t B p v hfloor)
  · exact continuousAt_const.mul (continuous_subtype_val.continuousAt.pow 3)

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
