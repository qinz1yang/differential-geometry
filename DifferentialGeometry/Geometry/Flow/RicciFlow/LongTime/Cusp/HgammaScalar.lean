import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgerySepWindow
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.TransportedNonneg
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem exists_window_range_and_neck_exclusion_of_scalar {δ : ℝ → ℝ} (pr : AnalyticSurgeryProfile F δ)
    (M : PrescribedCuspMeridianTop cores)
    (hrange : ∃ T₃ : ℝ, ∀ (N : ℕ) (i : Fin (F.observation.history N).eventCount)
      (hFL : i.castSucc ≤ i.succ)
      (J : Set ℝ) (hJh : ∀ t ∈ J, 0 ≤ t ∧ t ≤ (F.observation.history N).horizon)
      (hst : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ (F.observation.history N).horizon), t ∈ J →
        i.castSucc ≤ (F.observation.history N).activeStage ⟨t, h0, h1⟩ ∧
          (F.observation.history N).activeStage ⟨t, h0, h1⟩ ≤ i.succ)
      (s : ℝ) (hsJ : s ∈ J), (F.observation.history N).activeStage
        ⟨s, (hJh s hsJ).1, (hJh s hsJ).2⟩ = i.castSucc →
      ∀ (hs : M.exterior.start ≤ s), T₃ ≤ s → ∀ θ : loopCircle,
        M.transported s hs θ ∈ range (windowEmbed F.observation N i.castSucc i.succ hFL J hJh hst
          s hsJ))
    (hneg : ∃ T₄ : ℝ, ∀ (s : ℝ) (hs : M.exterior.start ≤ s), T₄ ≤ s →
      ∀ p ∈ cores.map M.model s (M.exterior.after_cores.trans hs) ''
        riemannianBallOf (cores.model M.model).metric (cores.model M.model).basepoint
          (cores.accuracy s)⁻¹, metricScalarAt (postMetric F.observation s) p < 0)
    (hRN : ∃ T₅ : ℝ, ∀ (N : ℕ) (i : Fin (F.observation.history N).eventCount) (s : ℝ)
      (h0 : 0 ≤ s) (h1 : s ≤ (F.observation.history N).horizon)
      (hact : (F.observation.history N).activeStage ⟨s, h0, h1⟩ = i.castSucc), T₅ ≤ s →
      ∀ (b : ((F.observation.history N).event i).RetainedBoundaryIndex),
        ∀ p ∈ sliceHomeo F.observation N i s h0 h1 hact ''
          neckSlab (pr.records N i) b (Icc 0 50),
          0 ≤ metricScalarAt (postMetric F.observation s) p) :
    ∃ T₃ : ℝ, ∀ (N : ℕ) (i : Fin (F.observation.history N).eventCount)
      (hFL : i.castSucc ≤ i.succ)
      (J : Set ℝ) (hJh : ∀ t ∈ J, 0 ≤ t ∧ t ≤ (F.observation.history N).horizon)
      (hst : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ (F.observation.history N).horizon), t ∈ J →
        i.castSucc ≤ (F.observation.history N).activeStage ⟨t, h0, h1⟩ ∧
          (F.observation.history N).activeStage ⟨t, h0, h1⟩ ≤ i.succ)
      (s : ℝ) (hsJ : s ∈ J)
      (hact : (F.observation.history N).activeStage ⟨s, (hJh s hsJ).1, (hJh s hsJ).2⟩ =
        i.castSucc)
      (hs : M.exterior.start ≤ s), T₃ ≤ s → ∀ θ : loopCircle,
        M.transported s hs θ ∈ range (windowEmbed F.observation N i.castSucc i.succ hFL J hJh hst
          s hsJ) ∧
        ∀ b : ((F.observation.history N).event i).RetainedBoundaryIndex,
          M.transported s hs θ ∉ sliceHomeo F.observation N i s (hJh s hsJ).1 (hJh s hsJ).2
            hact '' neckSlab (pr.records N i) b (Icc 0 50) := by
  obtain ⟨T₃, hr⟩ := hrange
  obtain ⟨T₄, hn⟩ := hneg
  obtain ⟨T₅, hR⟩ := hRN
  refine ⟨max T₃ (max T₄ T₅), fun N i hFL J hJh hst s hsJ hact hs hT θ => ⟨?_, ?_⟩⟩
  · exact hr N i hFL J hJh hst s hsJ hact hs ((le_max_left _ _).trans hT) θ
  · exact transported_not_mem_of_scalar_nonneg M hs
      (hn s hs (((le_max_left _ _).trans (le_max_right _ _)).trans hT))
      (fun b => sliceHomeo F.observation N i s (hJh s hsJ).1 (hJh s hsJ).2 hact ''
        neckSlab (pr.records N i) b (Icc 0 50))
      (hR N i s (hJh s hsJ).1 (hJh s hsJ).2 hact
        (((le_max_right _ _).trans (le_max_right _ _)).trans hT)) θ

end DifferentialGeometry.RicciFlow.LongTime
