module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Analysis.ODE.RiccatiComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabSpatialNoncollapsing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingScalarEvolutionRate

public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem closed_scalar_continuousWithinAt {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b : ℝ}
    (G : P.ClosedSlab a b) (y : P.Carrier) {c : ℝ} (hc : c ∈ Icc a b) :
    ContinuousWithinAt (fun v => G.flow.scalar v y) (Icc a b) c := by
  set φ := extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel y with hφ
  set W := interior φ.target with hWdef
  let F : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → ℝ := fun z =>
    DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) y
      (metricScalarAt (G.flow.metric z.1)) z.2
  have hF : ContDiffOn ℝ ∞ F (Icc a b ×ˢ W) :=
    DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.scalarOnE_contDiffOn_of_chartGramFamilySmoothWithinOn _ y
      (G.flow.chartGramFamilySmoothWithinOn_of_jointContMDiffOn G.smoothUpTo.jointContMDiffOn y)
  have hW : W = φ.target := (isOpen_extChartAt_target y).interior_eq
  have hya : (c, φ y) ∈ Icc a b ×ˢ W := ⟨hc, by rw [hW]; exact mem_extChartAt_target y⟩
  have hfun : (fun v => G.flow.scalar v y) = fun v => F (v, φ y) := by
    funext v
    exact (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE_extChartAt y _
      (mem_extChartAt_source y)).symm
  rw [hfun]
  have hpair : ContinuousWithinAt (fun v : ℝ => (v, φ y)) (Icc a b) c :=
    continuousWithinAt_id.prodMk continuousWithinAt_const
  have hmaps : MapsTo (fun v : ℝ => (v, φ y)) (Icc a b) (Icc a b ×ˢ W) :=
    fun v hv => ⟨hv, by rw [hW]; exact mem_extChartAt_target y⟩
  exact ContinuousWithinAt.comp (g := F) (f := fun v : ℝ => (v, φ y))
    (hF.continuousOn.continuousWithinAt hya) hpair hmaps

theorem closed_hasDerivAt_scalar {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b : ℝ}
    (G : P.ClosedSlab a b) {t : ℝ} (ht : t ∈ Ioo a b) (y : P.Carrier) :
    HasDerivAt (fun v => G.flow.scalar v y) (scalarEvolutionRate (G.flow.metric t) y) t := by
  have h := scalar_curvature_evolution G.flow G.equation ⟨t, ht⟩ y
  have hnhds : (Analysis.TimeInterval.RealTimeInterval.closed a b G.lt.le).carrier ∈ 𝓝 t :=
    mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
  refine (h.hasDerivAt hnhds).congr_deriv ?_
  rw [scalarEvolutionRate_def]
  simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt
    ]
  rfl

theorem top_stage_barrier (H : EventData.ObservedHistory.{u}) {C M β a0 : ℝ} {θ : ℝ → ℝ}
    (hC : 0 < C) (hβ : 0 < β) (hβM : β * M < 1)
    (hP2e : ∀ (i : Fin H.eventCount) (y : (H.stage i.castSucc).Carrier),
      ∀ t ∈ Ioo (H.time i.castSucc) (H.time i.succ),
      θ t < (H.event i).incoming.flow.scalar t y →
      |derivWithin (fun v => (H.event i).incoming.flow.scalar v y) (Iic t) t| ≤
        C * (H.event i).incoming.flow.scalar t y ^ 2)
    (hP2f : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      ∀ (y : (H.stage (Fin.last H.eventCount)).Carrier),
      ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) H.horizon,
      θ t < (H.finalSlab h).flow.scalar t y →
      |derivWithin (fun v => (H.finalSlab h).flow.scalar v y) (Iic t) t| ≤
        C * (H.finalSlab h).flow.scalar t y ^ 2)
    (u : Icc (0 : ℝ) H.horizon) (hθ : ∀ t, a0 ≤ t → t ≤ (u : ℝ) → θ t ≤ M)
    (hreg : H.time (H.activeStage u) < (u : ℝ)) (ha0u : a0 ≤ (u : ℝ))
    (hden : 0 < β - 2 * C * ((u : ℝ) - a0))
    (y : (H.stage (H.activeStage u)).Carrier)
    (hy : metricScalarAt (H.stageMetric (H.activeStage u) u) y < β⁻¹) :
    ∀ t ∈ H.stageDomain (H.activeStage u), a0 ≤ t → t ≤ (u : ℝ) →
      metricScalarAt (H.stageMetric (H.activeStage u) t) y ≤ (β - 2 * C * ((u : ℝ) - t))⁻¹ := by
  have hdenc : ∀ c : ℝ, a0 ≤ c → 0 < β - 2 * C * ((u : ℝ) - c) := fun c hc => by
    have : 2 * C * ((u : ℝ) - c) ≤ 2 * C * ((u : ℝ) - a0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have gen : ∀ j : Fin (H.eventCount + 1), H.activeStage u = j → H.time j < (u : ℝ) →
      ∀ y : (H.stage j).Carrier, metricScalarAt (H.stageMetric j u) y < β⁻¹ →
      ∀ t ∈ H.stageDomain j, a0 ≤ t → t ≤ (u : ℝ) →
        metricScalarAt (H.stageMetric j t) y ≤ (β - 2 * C * ((u : ℝ) - t))⁻¹ := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      intro hj hlt y hy t ht hat htu
      have h : H.time (Fin.last H.eventCount) < H.horizon := hlt.trans_le u.2.2
      have hm : H.stageMetric (Fin.last H.eventCount) = (H.finalSlab h).flow.metric := by
        simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_last, h, dite_true]
      have hd : t ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon := by
        simpa [EventData.ObservedHistory.stageDomain] using ht
      rw [hm] at hy ⊢
      have hbar := Analysis.ODE.le_inv_sub_of_derivWithin_le_sq (f := fun v => (H.finalSlab h).flow.scalar v y) (θ := θ)
        (a := max a0 (H.time (Fin.last H.eventCount))) (b := (u : ℝ)) (M := M) (β := β) (C := C)
        (max_le ha0u hlt.le) hC hβ hβM
        (fun v hv => (closed_scalar_continuousWithinAt (H.finalSlab h) y
          ⟨(le_max_right _ _).trans hv.1, hv.2.trans u.2.2⟩).mono
          (Icc_subset_Icc (le_max_right _ _) u.2.2))
        (fun v hv => (closed_hasDerivAt_scalar (H.finalSlab h)
          ⟨lt_of_le_of_lt (le_max_right _ _) hv.1, lt_of_lt_of_le hv.2 u.2.2⟩ y).differentiableAt)
        (fun v hv hθv => hP2f h y v
          ⟨lt_of_le_of_lt (le_max_right _ _) hv.1, lt_of_lt_of_le hv.2 u.2.2⟩ hθv)
        (fun v hv => hθ v ((le_max_left _ _).trans hv.1.le) hv.2.le)
        (hdenc _ (le_max_left _ _)) hy
      exact hbar t ⟨max_le hat hd.1, htu⟩
    | cast i =>
      intro hj hlt y hy t ht hat htu
      have hval : (H.activeStage u).val < H.eventCount := by rw [hj]; exact i.isLt
      have hnext : (u : ℝ) < H.time i.succ := by
        have h := H.activeStage_before_next u hval
        have he : (⟨(H.activeStage u).val + 1, by omega⟩ : Fin (H.eventCount + 1)) = i.succ := by
          ext; simp [hj]
        rw [he] at h; exact h
      have hm : H.stageMetric i.castSucc = (H.event i).incoming.flow.metric := by
        simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc]
      have hd : t ∈ Ico (H.time i.castSucc) (H.time i.succ) := by
        simpa [EventData.ObservedHistory.stageDomain] using ht
      rw [hm] at hy ⊢
      have hbar := Analysis.ODE.le_inv_sub_of_derivWithin_le_sq
        (f := fun v => (H.event i).incoming.flow.scalar v y) (θ := θ)
        (a := max a0 (H.time i.castSucc)) (b := (u : ℝ)) (M := M) (β := β) (C := C)
        (max_le ha0u hlt.le) hC hβ hβM
        (fun v hv => (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.continuousWithinAt_scalar_time (H.event i).incoming y
          ⟨(le_max_right _ _).trans hv.1, lt_of_le_of_lt hv.2 hnext⟩).mono
          (Icc_subset_Ico_right hnext |>.trans (Ico_subset_Ico_left (le_max_right _ _))))
        (fun v hv => ((H.event i).incoming.hasDerivAt_scalar_scalarEvolutionRate
          ⟨lt_of_le_of_lt (le_max_right _ _) hv.1, lt_trans hv.2 hnext⟩ y).differentiableAt)
        (fun v hv hθv => hP2e i y v
          ⟨lt_of_le_of_lt (le_max_right _ _) hv.1, lt_trans hv.2 hnext⟩ hθv)
        (fun v hv => hθ v ((le_max_left _ _).trans hv.1.le) hv.2.le)
        (hdenc _ (le_max_left _ _)) hy
      exact hbar t ⟨max_le hat hd.1, htu⟩
  exact gen _ rfl hreg y hy

end DifferentialGeometry.RicciFlow.LongTime
