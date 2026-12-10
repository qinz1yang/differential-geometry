module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.ObservedWidthDini
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.ObservedComparisonRecord
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.Width

public section

noncomputable section

open DifferentialGeometry.Analysis.Calculus

open Set Filter
open Bundle Manifold
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Topology ENNReal Manifold ContDiff

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Surgery.Extinction.Families
open Surgery.Topology
section CanonicalSlab

universe v
variable {M : Type v} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [SimplyConnectedSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

end CanonicalSlab

universe u

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b : ℝ}

theorem history_component_initial_width (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount)
    (c : ConnectedComponents (H.stage i.castSucc).Carrier)
    (hSC : SimplyConnectedSpace ((H.stage i.castSucc).component c).Carrier) :
    DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc)
        ((H.event i).incoming.flow.metric (H.time i.castSucc)) c hSC =
      DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc) (H.initialMetric i.castSucc) c hSC := by
  rw [H.event_initial]

theorem history_incoming_component_dini (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount)
    (c : ConnectedComponents (H.stage i.castSucc).Carrier)
    (hSC : SimplyConnectedSpace ((H.stage i.castSucc).component c).Carrier) :
    ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ), ∀ epsilon > 0,
      ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t + h < H.time i.succ →
        (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc)
            ((H.event i).incoming.flow.metric (t + h)) c hSC -
          DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc)
            ((H.event i).incoming.flow.metric t) c hSC) / h ≤
          -2 * Real.pi - Extinction.Families.componentHalfScalar (H.stage i.castSucc)
            (H.event i).incoming.flow c t *
            DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc)
              ((H.event i).incoming.flow.metric t) c hSC + epsilon :=
  (Extinction.Families.incoming_component_smooth_width (H.event i).incoming c hSC).2.1

theorem rfs_smooth_width (H : EventData.ObservedHistory.{u}) :
    (∀ (i : Fin H.eventCount) (c : ConnectedComponents (H.stage i.castSucc).Carrier)
      (hSC : SimplyConnectedSpace ((H.stage i.castSucc).component c).Carrier),
      let P := H.stage i.castSucc
      let G := (H.event i).incoming
      ContinuousOn (fun t => DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC)
          (Ico (H.time i.castSucc) (H.time i.succ)) ∧
        (∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ), ∀ epsilon > 0,
          ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t + h < H.time i.succ →
            (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric (t + h)) c hSC -
              DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC) / h ≤
              -2 * Real.pi - Extinction.Families.componentHalfScalar P G.flow c t *
                DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC + epsilon) ∧
        ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ), ∀ v ∈ Ioo t (H.time i.succ),
          0 < 2 * Real.pi * (∫ r in t..v, Extinction.Families.componentFactor P G.flow c t r) ∧
            2 * Real.pi * (∫ r in t..v, Extinction.Families.componentFactor P G.flow c t r) ≤
              DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC) ∧
    (∀ (hfinal : H.time (Fin.last H.eventCount) < H.horizon)
      (c : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
      (hSC : SimplyConnectedSpace ((H.stage (Fin.last H.eventCount)).component c).Carrier),
      let P := H.stage (Fin.last H.eventCount)
      let G := H.finalSlab hfinal
      ContinuousOn (fun t => DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC)
          (Icc (H.time (Fin.last H.eventCount)) H.horizon) ∧
        (∀ t ∈ Ico (H.time (Fin.last H.eventCount)) H.horizon, ∀ epsilon > 0,
          ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t + h ≤ H.horizon →
            (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric (t + h)) c hSC -
              DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC) / h ≤
              -2 * Real.pi - Extinction.Families.componentHalfScalar P G.flow c t *
                DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC + epsilon) ∧
        ∀ t ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon, ∀ v ∈ Ioc t H.horizon,
          0 < 2 * Real.pi * (∫ r in t..v, Extinction.Families.componentFactor P G.flow c t r) ∧
            2 * Real.pi * (∫ r in t..v, Extinction.Families.componentFactor P G.flow c t r) ≤
              DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth P (G.flow.metric t) c hSC) ∧
    (∀ (i : Fin H.eventCount) (c : ConnectedComponents (H.stage i.castSucc).Carrier)
      (hSC : SimplyConnectedSpace ((H.stage i.castSucc).component c).Carrier),
      DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc)
          ((H.event i).incoming.flow.metric (H.time i.castSucc)) c hSC =
        DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc) (H.initialMetric i.castSucc) c hSC) ∧
    ∀ (hfinal : H.time (Fin.last H.eventCount) < H.horizon)
      (c : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
      (hSC : SimplyConnectedSpace ((H.stage (Fin.last H.eventCount)).component c).Carrier),
      DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage (Fin.last H.eventCount))
          ((H.finalSlab hfinal).flow.metric (H.time (Fin.last H.eventCount))) c hSC =
        DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage (Fin.last H.eventCount))
          (H.initialMetric (Fin.last H.eventCount)) c hSC := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i c hSC
    exact Extinction.Families.incoming_component_smooth_width (H.event i).incoming c hSC
  · intro hfinal c hSC
    exact Extinction.Families.closed_component_smooth_width (H.finalSlab hfinal) c hSC
  · exact history_component_initial_width H
  · intro hfinal c hSC
    rw [H.final_initial]

end DifferentialGeometry.RicciFlow.Surgery.Extinction.Families
end

namespace DifferentialGeometry.RicciFlow.Surgery.Extinction.Families

universe u

theorem historyWidth_eq_componentWidth_of_last_event (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (hfin : H.time (Fin.last H.eventCount) < H.horizon)
    (t : Icc (0 : ℝ) H.horizon) (ht : H.time (Fin.last H.eventCount) ≤ t.1) :
    Width.historyWidth H h0 terminal t =
      DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage (Fin.last H.eventCount))
        ((H.finalSlab hfin).flow.metric t.1)
        ((finiteAncestorChain H terminal).component (Fin.last H.eventCount))
        (rfs_simply_connected_history H h0 (Fin.last H.eventCount) _) := by
  change DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage (Width.historyStageAt H t))
      (Width.historyStageMetric H (Width.historyStageAt H t) t.1)
      ((finiteAncestorChain H terminal).component (Width.historyStageAt H t))
      (rfs_simply_connected_history H h0 (Width.historyStageAt H t) _) = _
  rw [DifferentialGeometry.RicciFlow.Surgery.Extinction.Width.historyStageAt_of_mem H t ht]
  simp only [Width.historyStageMetric, Fin.lastCases_last, dite_eq_left hfin]

end DifferentialGeometry.RicciFlow.Surgery.Extinction.Families

namespace DifferentialGeometry.RicciFlow.Surgery.Extinction.Families

open DifferentialGeometry.RicciFlow.Surgery.Extinction.Width

universe u

theorem componentHalfScalar_le_of_scalarLowerBound {H : EventData.ObservedHistory.{u}}
    {terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier} {c : ℝ}
    (hc : 0 < c) (hscalar : HistoryScalarLowerBound H c)
    (t : Icc (0 : ℝ) H.horizon) (htE : t.1 ∉ H.eventTimes) :
    -3 / (4 * (t.1 + c)) ≤
      Extinction.Families.componentHalfScalar (H.stage (historyStageAt H t))
        ⟨historyStageMetric H (historyStageAt H t)⟩
        ((finiteAncestorChain H terminal).component (historyStageAt H t)) t.1 := by
  refine Extinction.Families.two_mul_le_componentHalfScalar (H.stage (historyStageAt H t))
    ⟨historyStageMetric H (historyStageAt H t)⟩
    ((finiteAncestorChain H terminal).component (historyStageAt H t)) t.1
    (-3 / (4 * (t.1 + c))) ?_
  intro x
  have hx := hscalar t htE x.1
  have harith : (2 : ℝ) * (-3 / (4 * (t.1 + c))) = -3 / (2 * (t.1 + c)) := by
    have hx0 : t.1 + c ≠ 0 := ne_of_gt (by linarith [t.2.1, hc])
    field_simp
    ring
  rw [harith]
  exact hx

theorem componentHalfScalar_le_of_scalarLowerBound_incoming {H : EventData.ObservedHistory.{u}}
    {terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier} {c : ℝ}
    (hc : 0 < c) (hscalar : HistoryScalarLowerBound H c) (i : Fin H.eventCount)
    {t : ℝ} (ht : t ∈ Ico (H.time i.castSucc) (H.time i.succ)) (htE : t ∉ H.eventTimes) :
    -3 / (4 * (t + c)) ≤
      Extinction.Families.componentHalfScalar (H.stage i.castSucc) (H.event i).incoming.flow
        ((finiteAncestorChain H terminal).component i.castSucc) t := by
  have htIcc : t ∈ Icc (0 : ℝ) H.horizon :=
    ⟨le_trans (le_of_eq H.time_zero.symm)
        (le_trans (H.time_strictMono.monotone (Fin.zero_le _)) ht.1),
      le_trans ht.2.le (le_trans (H.time_strictMono.monotone (Fin.le_last _)) H.time_le_horizon)⟩
  have hstage : historyStageAt H (⟨t, htIcc⟩ : Icc (0 : ℝ) H.horizon) = i.castSucc :=
    historyStageAt_of_mem_incoming H i ⟨t, htIcc⟩ ht
  have h0 := componentHalfScalar_le_of_scalarLowerBound (H := H) (terminal := terminal) (c := c)
    hc hscalar (⟨t, htIcc⟩ : Icc (0 : ℝ) H.horizon) htE
  rw [hstage] at h0
  refine h0.trans (le_of_eq ?_)
  refine (Extinction.Families.componentHalfScalar_congr (H.stage i.castSucc)
    ((finiteAncestorChain H terminal).component i.castSucc)
    (↑(⟨t, htIcc⟩ : Icc (0 : ℝ) H.horizon)) ?_).symm
  intro s
  simp only [historyStageMetric, Fin.lastCases_castSucc]

theorem componentHalfScalar_le_of_scalarLowerBound_after_last_event {H : EventData.ObservedHistory.{u}}
    {terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier} {c : ℝ}
    (hc : 0 < c) (hscalar : HistoryScalarLowerBound H c)
    (hfin : H.time (Fin.last H.eventCount) < H.horizon)
    {t : ℝ} (ht : t ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon)
    (htE : t ∉ H.eventTimes) :
    -3 / (4 * (t + c)) ≤
      Extinction.Families.componentHalfScalar (H.stage (Fin.last H.eventCount)) (H.finalSlab hfin).flow
        ((finiteAncestorChain H terminal).component (Fin.last H.eventCount)) t := by
  have htIcc : t ∈ Icc (0 : ℝ) H.horizon :=
    ⟨le_trans (le_of_eq H.time_zero.symm)
        (le_trans (H.time_strictMono.monotone (Fin.zero_le _)) ht.1),
      ht.2⟩
  have hstage : historyStageAt H (⟨t, htIcc⟩ : Icc (0 : ℝ) H.horizon) =
      Fin.last H.eventCount := DifferentialGeometry.RicciFlow.Surgery.Extinction.Width.historyStageAt_of_mem H ⟨t, htIcc⟩ ht.1
  have h0 := componentHalfScalar_le_of_scalarLowerBound (H := H) (terminal := terminal) (c := c)
    hc hscalar (⟨t, htIcc⟩ : Icc (0 : ℝ) H.horizon) htE
  rw [hstage] at h0
  refine h0.trans (le_of_eq ?_)
  refine (Extinction.Families.componentHalfScalar_congr (H.stage (Fin.last H.eventCount))
    ((finiteAncestorChain H terminal).component (Fin.last H.eventCount))
    (↑(⟨t, htIcc⟩ : Icc (0 : ℝ) H.horizon)) ?_).symm
  intro s
  simp only [historyStageMetric, Fin.lastCases_last, dite_eq_left hfin]

end DifferentialGeometry.RicciFlow.Surgery.Extinction.Families

namespace DifferentialGeometry.RicciFlow.Surgery.Extinction.Families
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Extinction.Families
open DifferentialGeometry.RicciFlow.Surgery.Extinction.Width

universe u

theorem observedHistoryWidthValue_upperRightDiniLE_of_slabIncrementBounds
    (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    {c : ℝ} (hc : 0 < c)
    (hscalar : HistoryScalarLowerBound H c)
    (hinc : ∀ (i : Fin H.eventCount)
        (p : ConnectedComponents (H.stage i.castSucc).Carrier)
        (hSC : SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier),
        ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ), ∀ ε > 0, ∃ δ > 0,
          ∀ h ∈ Ioo (0 : ℝ) δ, t + h < H.time i.succ →
            (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc)
                ((H.event i).incoming.flow.metric (t + h)) p hSC -
              DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc)
                ((H.event i).incoming.flow.metric t) p hSC) / h ≤
              -2 * Real.pi - componentHalfScalar (H.stage i.castSucc)
                (H.event i).incoming.flow p t *
                DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc)
                  ((H.event i).incoming.flow.metric t) p hSC + ε)
    (hclosed : ∀ (hfin : H.time (Fin.last H.eventCount) < H.horizon)
        (p : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
        (hSC : SimplyConnectedSpace
          ((H.stage (Fin.last H.eventCount)).component p).Carrier),
        ∀ t ∈ Ico (H.time (Fin.last H.eventCount)) H.horizon, ∀ ε > 0, ∃ δ > 0,
          ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ H.horizon →
            (DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage (Fin.last H.eventCount))
                ((H.finalSlab hfin).flow.metric (t + h)) p hSC -
              DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage (Fin.last H.eventCount))
                ((H.finalSlab hfin).flow.metric t) p hSC) / h ≤
              -2 * Real.pi - componentHalfScalar (H.stage (Fin.last H.eventCount))
                (H.finalSlab hfin).flow p t *
                DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage (Fin.last H.eventCount))
                  ((H.finalSlab hfin).flow.metric t) p hSC + ε) :
    ∀ t ∈ Ico (0 : ℝ) H.horizon, t ∉ H.eventTimes →
      UpperRightDiniLE (observedHistoryWidthValue H h0 terminal) t
        (-2 * Real.pi + 3 * observedHistoryWidthValue H h0 terminal t / (4 * (t + c))) := by
  intro t htm htE
  have htIcc : t ∈ Icc (0 : ℝ) H.horizon := ⟨htm.1, htm.2.le⟩
  let T : Icc (0 : ℝ) H.horizon := ⟨t, htIcc⟩
  have hclamp_t : horizonClamp H.horizon t = t := horizonClamp_eq_self htIcc
  have hmem_ev : ∀ᶠ s in 𝓝[>] t, s ∈ Icc (0 : ℝ) H.horizon := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_lt_nhds htm.2] with s hs
    exact fun hs' => ⟨htm.1.trans hs'.le, hs.le⟩
  have htend : Tendsto (fun s : ℝ => (⟨horizonClamp H.horizon s,
      horizonClamp_mem H.horizon_nonneg s⟩ : Icc (0 : ℝ) H.horizon)) (𝓝[>] t) (𝓝 T) := by
    have h := (continuousAt_horizonClamp_subtype H.horizon_nonneg t).mono_left
      (show 𝓝[>] t ≤ 𝓝 t from nhdsWithin_le_nhds)
    rw [show (fun s : ℝ => (⟨horizonClamp H.horizon s,
        horizonClamp_mem H.horizon_nonneg s⟩ : Icc (0 : ℝ) H.horizon)) t = T from
      Subtype.ext hclamp_t] at h
    exact h
  have hmem_Ici : ∀ᶠ s in 𝓝[>] t, (⟨horizonClamp H.horizon s,
      horizonClamp_mem H.horizon_nonneg s⟩ : Icc (0 : ℝ) H.horizon) ∈ Ici T := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    change t ≤ horizonClamp H.horizon s
    calc t = horizonClamp H.horizon t := hclamp_t.symm
      _ ≤ horizonClamp H.horizon s := max_le_max le_rfl (min_le_min hs.le le_rfl)
  have htend' : Tendsto (fun s : ℝ => (⟨horizonClamp H.horizon s,
      horizonClamp_mem H.horizon_nonneg s⟩ : Icc (0 : ℝ) H.horizon)) (𝓝[>] t)
      (𝓝[Ici T] T) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend, hmem_Ici⟩
  have hstage_ev : ∀ᶠ s in 𝓝[>] t, historyStageAt H (⟨horizonClamp H.horizon s,
      horizonClamp_mem H.horizon_nonneg s⟩ : Icc (0 : ℝ) H.horizon) =
      historyStageAt H T :=
    htend'.eventually (historyStageAt_eventually_eq_right H T)
  rcases Fin.eq_castSucc_or_eq_last (historyStageAt H T) with ⟨i, hi⟩ | hi
  · have hdomain : t ∈ Ico (H.time i.castSucc) (H.time i.succ) := by
      have hm := historyStageAt_mem H T
      rw [hi] at hm
      simpa only [historyStageDomain, Fin.lastCases_castSucc] using hm
    let W : ℝ → ℝ := fun s => DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage i.castSucc)
      ((H.event i).incoming.flow.metric (horizonClamp H.horizon s))
      ((finiteAncestorChain H terminal).component i.castSucc)
      (rfs_simply_connected_history H h0 i.castSucc
        ((finiteAncestorChain H terminal).component i.castSucc))
    have hWt : 0 ≤ W t := by
      simp only [W]
      exact DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth_nonneg _ _ _ _
    have hVW : observedHistoryWidthValue H h0 terminal =ᶠ[𝓝[>] t] W := by
      filter_upwards [hmem_ev, hstage_ev] with s hmem hs
      have hΦ : (⟨horizonClamp H.horizon s, horizonClamp_mem H.horizon_nonneg s⟩ :
          Icc (0 : ℝ) H.horizon) = ⟨s, hmem⟩ := Subtype.ext (horizonClamp_eq_self hmem)
      have hs' : historyStageAt H (⟨s, hmem⟩ : Icc (0 : ℝ) H.horizon) = i.castSucc := by
        rw [← hΦ, hs, hi]
      have hIco : s ∈ Ico (H.time i.castSucc) (H.time i.succ) := by
        have hmem' := historyStageAt_mem H (⟨s, hmem⟩ : Icc (0 : ℝ) H.horizon)
        rw [hs'] at hmem'
        simpa only [historyStageDomain, Fin.lastCases_castSucc] using hmem'
      change historyWidth H h0 terminal (⟨horizonClamp H.horizon s,
        horizonClamp_mem H.horizon_nonneg s⟩ : Icc (0 : ℝ) H.horizon) = W s
      simp only [W]
      rw [hΦ, historyWidth_incoming H h0 terminal i ⟨s, hmem⟩ hIco, horizonClamp_eq_self hmem]
    have hVt : observedHistoryWidthValue H h0 terminal t = W t := by
      have hT : (⟨horizonClamp H.horizon t, horizonClamp_mem H.horizon_nonneg t⟩ :
          Icc (0 : ℝ) H.horizon) = T := Subtype.ext hclamp_t
      change historyWidth H h0 terminal (⟨horizonClamp H.horizon t,
        horizonClamp_mem H.horizon_nonneg t⟩ : Icc (0 : ℝ) H.horizon) = W t
      simp only [W]
      rw [hT, historyWidth_incoming H h0 terminal i T hdomain, hclamp_t]
    have hbound : ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ,
        (W (t + h) - W t) / h ≤ -2 * Real.pi - (-3 / (4 * (t + c))) * W t + ε := by
      intro ε hε
      obtain ⟨δ, hδ, hb⟩ := hinc i
        ((finiteAncestorChain H terminal).component i.castSucc)
        (rfs_simply_connected_history H h0 i.castSucc
          ((finiteAncestorChain H terminal).component i.castSucc)) t hdomain ε hε
      refine ⟨min δ (H.time i.succ - t), lt_min hδ (by linarith [hdomain.2]), ?_⟩
      intro h hh
      have hh1 : h < δ := hh.2.trans_le (min_le_left _ _)
      have hh2 : t + h < H.time i.succ := by
        have := hh.2.trans_le (min_le_right _ _)
        linarith
      have hstep := hb h ⟨hh.1, hh1⟩ hh2
      have hhmem : t + h ∈ Icc (0 : ℝ) H.horizon :=
        ⟨by linarith [htm.1, hh.1],
          hh2.le.trans (le_trans (H.time_strictMono.monotone (Fin.le_last _)) H.time_le_horizon)⟩
      have hstep' : (W (t + h) - W t) / h ≤
          -2 * Real.pi - componentHalfScalar (H.stage i.castSucc)
            (H.event i).incoming.flow
            ((finiteAncestorChain H terminal).component i.castSucc) t * W t + ε := by
        simp only [W, horizonClamp_eq_self hhmem, hclamp_t]
        exact hstep
      refine hstep'.trans ?_
      have hhalf : -3 / (4 * (t + c)) ≤ componentHalfScalar (H.stage i.castSucc)
          (H.event i).incoming.flow
          ((finiteAncestorChain H terminal).component i.castSucc) t :=
        componentHalfScalar_le_of_scalarLowerBound_incoming (terminal := terminal)
          hc hscalar i hdomain htE
      have hmul := mul_le_mul_of_nonneg_right hhalf hWt
      linarith
    exact DifferentialGeometry.Analysis.upperRightDiniLE_of_incrementBound hc htm.1 hVW hVt hWt le_rfl hbound
  · have hdomain : t ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon := by
      have hm := historyStageAt_mem H T
      rw [hi] at hm
      simpa only [historyStageDomain, Fin.lastCases_last] using hm
    have hfin : H.time (Fin.last H.eventCount) < H.horizon := lt_of_le_of_lt hdomain.1 htm.2
    let W : ℝ → ℝ := fun s => DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth (H.stage (Fin.last H.eventCount))
      ((H.finalSlab hfin).flow.metric (horizonClamp H.horizon s))
      ((finiteAncestorChain H terminal).component (Fin.last H.eventCount))
      (rfs_simply_connected_history H h0 (Fin.last H.eventCount)
        ((finiteAncestorChain H terminal).component (Fin.last H.eventCount)))
    have hWt : 0 ≤ W t := by
      simp only [W]
      exact DifferentialGeometry.Geometry.MinimalSurface.Width.componentWidth_nonneg _ _ _ _
    have hVW : observedHistoryWidthValue H h0 terminal =ᶠ[𝓝[>] t] W := by
      filter_upwards [hmem_ev, hstage_ev] with s hmem hs
      have hΦ : (⟨horizonClamp H.horizon s, horizonClamp_mem H.horizon_nonneg s⟩ :
          Icc (0 : ℝ) H.horizon) = ⟨s, hmem⟩ := Subtype.ext (horizonClamp_eq_self hmem)
      have hs' : historyStageAt H (⟨s, hmem⟩ : Icc (0 : ℝ) H.horizon) =
          Fin.last H.eventCount := by
        rw [← hΦ, hs, hi]
      have hle : H.time (Fin.last H.eventCount) ≤ s := by
        have hmem' := historyStageAt_mem H (⟨s, hmem⟩ : Icc (0 : ℝ) H.horizon)
        rw [hs'] at hmem'
        have hmem'' := hmem'
        simp only [historyStageDomain, Fin.lastCases_last, Set.mem_Icc] at hmem''
        exact hmem''.1
      change historyWidth H h0 terminal (⟨horizonClamp H.horizon s,
        horizonClamp_mem H.horizon_nonneg s⟩ : Icc (0 : ℝ) H.horizon) = W s
      simp only [W]
      rw [hΦ, historyWidth_eq_componentWidth_of_last_event H h0 terminal hfin ⟨s, hmem⟩ hle, horizonClamp_eq_self hmem]
    have hVt : observedHistoryWidthValue H h0 terminal t = W t := by
      have hT : (⟨horizonClamp H.horizon t, horizonClamp_mem H.horizon_nonneg t⟩ :
          Icc (0 : ℝ) H.horizon) = T := Subtype.ext hclamp_t
      change historyWidth H h0 terminal (⟨horizonClamp H.horizon t,
        horizonClamp_mem H.horizon_nonneg t⟩ : Icc (0 : ℝ) H.horizon) = W t
      simp only [W]
      rw [hT, historyWidth_eq_componentWidth_of_last_event H h0 terminal hfin T hdomain.1, hclamp_t]
    have hbound : ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ,
        (W (t + h) - W t) / h ≤ -2 * Real.pi - (-3 / (4 * (t + c))) * W t + ε := by
      intro ε hε
      obtain ⟨δ, hδ, hb⟩ := hclosed hfin
        ((finiteAncestorChain H terminal).component (Fin.last H.eventCount))
        (rfs_simply_connected_history H h0 (Fin.last H.eventCount)
          ((finiteAncestorChain H terminal).component (Fin.last H.eventCount)))
        t ⟨hdomain.1, htm.2⟩ ε hε
      refine ⟨min δ (H.horizon - t), lt_min hδ (by linarith [htm.2]), ?_⟩
      intro h hh
      have hh1 : h < δ := hh.2.trans_le (min_le_left _ _)
      have hh2 : t + h ≤ H.horizon := by
        have := hh.2.trans_le (min_le_right _ _)
        linarith
      have hstep := hb h ⟨hh.1, hh1⟩ hh2
      have hhmem : t + h ∈ Icc (0 : ℝ) H.horizon := ⟨by linarith [htm.1, hh.1], hh2⟩
      have hstep' : (W (t + h) - W t) / h ≤
          -2 * Real.pi - componentHalfScalar (H.stage (Fin.last H.eventCount))
            (H.finalSlab hfin).flow
            ((finiteAncestorChain H terminal).component (Fin.last H.eventCount)) t * W t +
            ε := by
        simp only [W, horizonClamp_eq_self hhmem, hclamp_t]
        exact hstep
      refine hstep'.trans ?_
      have hhalf : -3 / (4 * (t + c)) ≤ componentHalfScalar (H.stage (Fin.last H.eventCount))
          (H.finalSlab hfin).flow
          ((finiteAncestorChain H terminal).component (Fin.last H.eventCount)) t :=
        componentHalfScalar_le_of_scalarLowerBound_after_last_event (terminal := terminal)
          hc hscalar hfin hdomain htE
      have hmul := mul_le_mul_of_nonneg_right hhalf hWt
      linarith
    exact DifferentialGeometry.Analysis.upperRightDiniLE_of_incrementBound hc htm.1 hVW hVt hWt le_rfl hbound

theorem observedHistoryWidthValue_upperRightDiniLE_of_historyIncoming
    (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    {c : ℝ} (hc : 0 < c)
    (hscalar : HistoryScalarLowerBound H c) :
    ∀ t ∈ Ico (0 : ℝ) H.horizon, t ∉ H.eventTimes →
      UpperRightDiniLE (observedHistoryWidthValue H h0 terminal) t
        (-2 * Real.pi + 3 * observedHistoryWidthValue H h0 terminal t / (4 * (t + c))) :=
  observedHistoryWidthValue_upperRightDiniLE_of_slabIncrementBounds H h0 terminal hc hscalar
    (fun i p hSC => history_incoming_component_dini H i p hSC)
    (fun hfin p hSC => (closed_component_smooth_width (H.finalSlab hfin) p hSC).2.1)

theorem observedComparisonRecord_of_historyWidth_of_scalarLowerBound
    (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    {c A : ℝ} (hc : 0 < c) (hHpos : 0 < H.horizon)
    (hscalar : HistoryScalarLowerBound H c)
    (hinitial : Extinction.Width.historyWidth H h0 terminal
      (Extinction.Width.historyStageTime H 0) ≤ A)
    (hcont : ∀ t : Icc (0 : ℝ) H.horizon, t.1 ∉ H.eventTimes →
      ContinuousAt (Extinction.Width.historyWidth H h0 terminal) t)
    (hrcont : ∀ i : Fin H.eventCount, H.time i.succ < H.horizon →
      ContinuousWithinAt (Extinction.Width.historyWidth H h0 terminal)
        (Ici (Extinction.Width.historyStageTime H i.succ))
        (Extinction.Width.historyStageTime H i.succ))
    (hjump : ∀ i : Fin H.eventCount,
      ENNReal.ofReal (Extinction.Width.historyWidth H h0 terminal
          (Extinction.Width.historyStageTime H i.succ)) ≤
        liminf (fun t : Icc (0 : ℝ) H.horizon =>
          ENNReal.ofReal (Extinction.Width.historyWidth H h0 terminal t))
          (𝓝[<] (Extinction.Width.historyStageTime H i.succ))) :
    Nonempty (ObservedComparisonRecord H c A) :=
  observedComparisonRecord_of_historyWidth H h0 terminal hc hHpos hinitial hcont hrcont hjump
    (observedHistoryWidthValue_upperRightDiniLE_of_historyIncoming H h0 terminal hc hscalar)

end DifferentialGeometry.RicciFlow.Surgery.Extinction.Families
