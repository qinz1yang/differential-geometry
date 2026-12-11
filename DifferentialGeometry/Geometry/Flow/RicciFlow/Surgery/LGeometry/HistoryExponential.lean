module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Truncation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.ClosedIntervalExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.IndexForm.Basic
public import DifferentialGeometry.Topology.MetricSpace.IntervalSubordinatePartition
public import DifferentialGeometry.Geometry.Comparison.Variation.Curve.SmoothExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Regularity
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Regularity

@[expose] public section

section EventBaseSource

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman

variable {H : EventData.ObservedHistory.{u}}

section SeamBase

variable {first last : Fin (H.eventCount + 1)} (hle : first ≤ last) {T B v : ℝ}
  {α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier}

variable
  (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
    -B ≤ metricScalarAt (H.stageMetric j t) x)
  (hα : ∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (α j)
    (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val))
  (hcross : ∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
    (H.event i).RegularCrossing
      (α ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩ (Real.sqrt (T - H.time i.succ)))
      (α ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩ (Real.sqrt (T - H.time i.succ))))
  (hmin : H.regularizedExtendedAction first last T B 0 v α =
    H.regularizedCost first last hle T B 0 v (α ⟨last, hle, le_rfl⟩ 0)
      (α ⟨first, le_rfl, hle⟩ v))
  (hfin : H.regularizedExtendedAction first last T B 0 v α ≠ ⊤)
include hfloor hα hcross hmin hfin

private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_hasHistoryLInitialVector_of_eq_time (hv : 0 < v)
    (hT : H.time last = T) (hTe : T < H.stageEndTime last) :
    ∃ Z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (α ⟨last, hle, le_rfl⟩ 0),
      H.HasHistoryLInitialVector T α (α ⟨last, hle, le_rfl⟩ 0) Z := by
  classical
  obtain ⟨hupper, hlower⟩ := EventData.ObservedHistory.stage_time_membership_of_action_eq_cost hmin hfin
  have hfl : first < last := by
    refine lt_of_le_of_ne hle fun h => ?_
    subst h
    have := H.time_le_of_mem_stageDomain hlower
    nlinarith [pow_pos hv 2]
  obtain ⟨i, rfl⟩ : ∃ i : Fin H.eventCount, i.succ = last :=
    Fin.exists_succ_eq.2 (ne_of_gt ((Fin.zero_le first).trans_lt hfl))
  have hf : first ≤ i.castSucc := Fin.le_castSucc_iff.2 hfl
  have hnode : ∀ (i' : Fin H.eventCount) (hf' : first ≤ i'.castSucc) (hl' : i'.succ ≤ i.succ),
      ∃ z : (H.event i').old,
        z.val.val = α ⟨i'.castSucc, hf', i'.castSucc_lt_succ.le.trans hl'⟩
          (Real.sqrt (T - H.time i'.succ)) ∧
        (H.event i').oldOutput z = α ⟨i'.succ, hf'.trans i'.castSucc_lt_succ.le, hl'⟩
          (Real.sqrt (T - H.time i'.succ)) := fun i' hf' hl' =>
    let ⟨z, _, h1, h2⟩ := hcross i' hf' hl'
    ⟨z, h1, h2⟩
  have hs0 : Real.sqrt (T - H.time i.succ) = 0 := by rw [hT, sub_self, Real.sqrt_zero]
  have hcs : H.time i.castSucc < T := hT ▸ H.time_strictMono i.castSucc_lt_succ
  have hvT : T - v ^ 2 < T := by nlinarith [pow_pos hv 2]
  have hso : H.regularizedStageStart T 0 i.castSucc = 0 := by
    simp only [EventData.ObservedHistory.regularizedStageStart, EventData.ObservedHistory.stageEndTime_castSucc, hT]
    norm_num
  have hen : H.regularizedStageEnd T v i.succ = 0 := by
    simp only [EventData.ObservedHistory.regularizedStageEnd, hT, max_eq_right hvT.le, sub_self, Real.sqrt_zero]
  have hmax : max (T - v ^ 2) (H.time i.castSucc) < T := max_lt hvT hcs
  have hvo : 0 < H.regularizedStageEnd T v i.castSucc :=
    Real.sqrt_pos.2 (by simp only [EventData.ObservedHistory.regularizedStageEnd] at *; linarith)
  have hve2 : H.regularizedStageEnd T v i.castSucc ^ 2 =
      T - max (T - v ^ 2) (H.time i.castSucc) := Real.sq_sqrt (by linarith)
  have hbo := (H.regularizedStage_bounds le_rfl hv.le hupper hlower
    ⟨i.castSucc, hf, i.castSucc_lt_succ.le⟩).2.2
  have hco : ContinuousOn (α ⟨i.castSucc, hf, i.castSucc_lt_succ.le⟩)
      (Icc 0 (H.regularizedStageEnd T v i.castSucc)) := by
    have h : ContinuousOn (α ⟨i.castSucc, hf, i.castSucc_lt_succ.le⟩)
        (uIcc (H.regularizedStageStart T 0 i.castSucc) (H.regularizedStageEnd T v i.castSucc)) :=
      (hα _).1
    rwa [hso, uIcc_of_le hvo.le] at h
  have hcr := hcross i hf le_rfl
  rw [hs0] at hcr
  obtain ⟨x, -, hx1, -⟩ := hcr
  let p₀ : (H.event i).incoming.terminalRegularOpen := (H.event i).oldTerminal x
  have hp₀ : p₀.val = α ⟨i.castSucc, hf, i.castSucc_lt_succ.le⟩ 0 :=
    ((H.event i).oldTerminal_eq x).trans hx1
  have hcr' := hcross i hf le_rfl
  rw [hs0] at hcr'
  obtain ⟨F, hsource, hpF, -, hFt, hFcross, -⟩ :=
    EventData.MetricCutCapEvent.RegularCrossing.exists_survivor_partialDiffeomorph (H.event i) (p := p₀)
      (by rw [hp₀]; exact hcr')
  let Wo : TopologicalSpace.Opens (H.event i).incoming.terminalRegularOpen :=
    ⟨F.source, F.open_source⟩
  have hW : ∀ y ∈ Wo, y.val ∈ interior (Subtype.val '' (H.event i).old) := by
    intro y hy
    change y ∈ F.source at hy
    rw [hsource] at hy
    exact hy
  have hUo : IsOpen (Subtype.val '' (Wo : Set (H.event i).incoming.terminalRegularOpen)) :=
    (H.event i).incoming.terminalRegularOpen.isOpen.isOpenMap_subtype_val _ F.open_source
  obtain ⟨b, hb0, hbv', hbmaps⟩ : ∃ b, 0 < b ∧ b < H.regularizedStageEnd T v i.castSucc ∧
      MapsTo (α ⟨i.castSucc, hf, i.castSucc_lt_succ.le⟩) (Icc 0 b)
        (Subtype.val '' (Wo : Set (H.event i).incoming.terminalRegularOpen)) := by
    have hmem : α ⟨i.castSucc, hf, i.castSucc_lt_succ.le⟩ ⁻¹'
        (Subtype.val '' (Wo : Set (H.event i).incoming.terminalRegularOpen)) ∈ 𝓝[≥] 0 := by
      rw [← nhdsWithin_Icc_eq_nhdsGE hvo]
      exact (hco _ ⟨le_rfl, hvo.le⟩).preimage_mem_nhdsWithin (hUo.mem_nhds ⟨p₀, hpF, hp₀⟩)
    obtain ⟨b₀, hb₀, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hmem
    exact ⟨min b₀ (H.regularizedStageEnd T v i.castSucc / 2), lt_min hb₀ (by linarith),
      (min_le_right _ _).trans_lt (by linarith),
      fun s hs => hsub ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
  have hbw2 : b ^ 2 < H.regularizedStageEnd T v i.castSucc ^ 2 :=
    pow_lt_pow_left₀ hbv' hb0.le two_ne_zero
  have hse : H.time i.succ < H.stageEndTime i.succ := hT ▸ hTe
  have hup : T - (0 : ℝ) ^ 2 ∈ H.stageDomain i.succ :=
    EventData.ObservedHistory.mem_stageDomain_of_le_of_lt (by rw [hT]; norm_num) (by simpa using hTe)
  have hdown₀ : H.time i.castSucc < T - b ^ 2 := by
    have := le_max_right (T - v ^ 2) (H.time i.castSucc)
    linarith
  have hdown₁ : T - b ^ 2 < H.time i.succ := by
    rw [hT]
    nlinarith [pow_pos hb0 2]
  obtain ⟨G, hG0, hGstage⟩ := H.exists_incomingSlab_stageMetric i.succ hse
  obtain ⟨Wn, hWa, hWb, hrange⟩ := EventData.ObservedHistory.LWindow.exists_seam i G (hG0.trans (H.event_output i).symm)
    hGstage Wo ⟨p₀, hpF⟩ hW le_rfl hb0 hup (by simpa using hTe) hdown₀ hdown₁
  have htarget : F.target ⊆ range (Wn.f ⟨i.succ, i.castSucc_lt_succ.le, le_rfl⟩) := by
    intro q hq
    have hy : F.toPartialEquiv.symm q ∈ F.source := F.toPartialEquiv.map_target hq
    obtain ⟨z, hz⟩ : (F.toPartialEquiv.symm q).val ∈
        range (Wn.f ⟨i.castSucc, le_rfl, i.castSucc_lt_succ.le⟩) := by
      rw [hrange]
      exact ⟨_, hy, rfl⟩
    refine ⟨z, ?_⟩
    have h1 := Wn.crossing i le_rfl le_rfl z
    rw [hz] at h1
    have h2 := hFcross _ hy
    have h3 : F (F.toPartialEquiv.symm q) = q := F.toPartialEquiv.right_inv hq
    rw [h3] at h2
    exact (H.event i).regularCrossing_right_unique h1 h2
  have hcases : ∀ k : Fin (H.eventCount + 1), i.castSucc ≤ k → k ≤ i.succ →
      k = i.castSucc ∨ k = i.succ := by
    intro k h1 h2
    rcases h1.lt_or_eq with h | h
    · exact Or.inr (le_antisymm h2 (Fin.castSucc_lt_iff_succ_le.1 h))
    · exact Or.inl h.symm
  have hrange' : ∀ j : H.StageInterval i.castSucc i.succ,
      MapsTo (α ⟨j.val, hf.trans j.property.1, j.property.2.trans le_rfl⟩)
        (Icc (H.regularizedStageStart T Wn.a j.val) (H.regularizedStageEnd T Wn.b j.val))
        (range (Wn.f j)) := by
    rintro ⟨k, h1, h2⟩
    rcases hcases k h1 h2 with rfl | rfl
    · dsimp only
      rw [Wn.regularizedStageStart_castSucc_eq, Wn.regularizedStageEnd_castSucc_eq, hWb, hs0]
      intro s hs
      change _ ∈ range (Wn.f ⟨i.castSucc, le_rfl, i.castSucc_lt_succ.le⟩)
      rw [hrange]
      exact hbmaps hs
    · dsimp only
      rw [Wn.regularizedStageStart_succ_eq, Wn.regularizedStageEnd_succ_eq, hWa, hs0]
      intro s hs
      obtain rfl : s = 0 := le_antisymm hs.2 hs.1
      exact htarget hFt
  have hbv : Wn.b ≤ v := by rw [hWb]; linarith
  obtain ⟨γ, hγc, hγ, heq, -⟩ := Wn.exists_lift_isLRegularizedGeodesicOn_of_regularizedCost_eq
    hle hf le_rfl le_rfl hWa.ge hbv hupper hlower hfloor α hα hnode hmin hfin hrange'
  obtain ⟨Zx, ⟨hdom, hZeq⟩, -⟩ := Wn.existsUnique_eqOn_lRegularizedCurve_of_regularizedCost_eq
    hle hf le_rfl hWa hbv hupper hlower hfloor α hα hnode hmin hfin γ hγc hγ heq
  have hp : Wn.f ⟨i.succ, Wn.le, le_rfl⟩ (γ 0) = α ⟨i.succ, hle, le_rfl⟩ 0 := by
    have h := heq ⟨i.succ, i.castSucc_lt_succ.le, le_rfl⟩
    rw [Wn.regularizedStageStart_succ_eq, Wn.regularizedStageEnd_succ_eq, hWa, hs0] at h
    exact h ⟨le_rfl, le_rfl⟩
  refine ⟨mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Wn.f ⟨i.succ, Wn.le, le_rfl⟩) (γ 0) Zx, i.castSucc, hf,
    Wn, γ 0, Zx, hWa, hp, rfl, hdom, fun j r hr => ?_⟩
  have hr' : r ∈ Icc (H.regularizedStageStart T Wn.a j.val)
      (H.regularizedStageEnd T Wn.b j.val) := by rwa [hWa]
  have hsub := Wn.piece_subset j hr'
  rw [hWa] at hsub
  simp only [Function.comp_apply]
  rw [hZeq hsub]
  exact heq j hr'

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_hasHistoryLInitialVector_of_regularizedCost_eq_of_mem_Ico (hv : 0 < v)
    (hT : T ∈ Ico (H.time last) (H.stageEndTime last)) :
    ∃ Z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (α ⟨last, hle, le_rfl⟩ 0),
      H.HasHistoryLInitialVector T α (α ⟨last, hle, le_rfl⟩ 0) Z := by
  rcases hT.1.lt_or_eq with hlt | heq
  · exact EventData.ObservedHistory.exists_hasHistoryLInitialVector_of_regularizedCost_eq hle hfloor hα hcross hmin hfin hv
      ⟨hlt, hT.2⟩
  · exact EventData.ObservedHistory.exists_hasHistoryLInitialVector_of_eq_time hle hfloor hα hcross hmin hfin hv heq hT.2

end SeamBase

section MinDomain

variable {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {T B v : ℝ}
  {p : (H.stage last).Carrier}

variable (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
  -B ≤ metricScalarAt (H.stageMetric j t) x)
include hfloor

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_historyLExp_eq_of_mem_regularMinimizerEndpoints_of_mem_Ico (hv : 0 < v)
    (hT : T ∈ Ico (H.time last) (H.stageEndTime last)) {q : (H.stage first).Carrier}
    (hq : q ∈ H.regularMinimizerEndpoints first last hle T B v p)
    (hfin : H.regularizedCost first last hle T B 0 v p q ≠ ⊤) :
    ∃ Z : H.historyLExpDomain hle T v p,
      Z.1 ∈ H.historyMinDomain hle T B v p ∧ H.historyLExp hle T v p Z = q := by
  obtain ⟨α, hac, hp, hq, hcross, hmin⟩ := hq
  subst hp hq
  have hfin' : H.regularizedExtendedAction first last T B 0 v α ≠ ⊤ := by
    rw [hmin]
    exact hfin
  have hgeo := EventData.ObservedHistory.isHistoryLGeodesicOn_of_regularizedCost_eq hle hfloor hac hcross hmin hfin' hv
  obtain ⟨Z, hZ⟩ := EventData.ObservedHistory.exists_hasHistoryLInitialVector_of_regularizedCost_eq_of_mem_Ico hle hfloor
    hac hcross hmin hfin' hv hT
  exact ⟨⟨Z, α, hgeo, hZ⟩, ⟨α, hgeo, hZ, hac, rfl, hmin, hfin'⟩, EventData.ObservedHistory.historyLExp_eq hv _ hgeo hZ⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.image_historyMinDomain_of_mem_Ico (hv : 0 < v)
    (hT : T ∈ Ico (H.time last) (H.stageEndTime last)) :
    H.historyLExp hle T v p '' (Subtype.val ⁻¹' H.historyMinDomain hle T B v p) =
      H.regularMinimizerEndpoints first last hle T B v p ∩
        {q | H.regularizedCost first last hle T B 0 v p q ≠ ⊤} := by
  refine (EventData.ObservedHistory.image_historyMinDomain_subset hv).antisymm fun q ⟨hq, hfin⟩ => ?_
  obtain ⟨Z, hZ, rfl⟩ :=
    EventData.ObservedHistory.exists_historyLExp_eq_of_mem_regularMinimizerEndpoints_of_mem_Ico hfloor hv hT hq hfin
  exact ⟨Z, hZ, rfl⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.setLIntegral_regularMinimizerEndpoints_eq_of_mem_Ico (hv : 0 < v)
    (hT : T ∈ Ico (H.time last) (H.stageEndTime last))
    [MeasurableSpace (H.stage first).Carrier] (μ : Measure (H.stage first).Carrier) :
    ∫⁻ q in H.regularMinimizerEndpoints first last hle T B v p,
      H.regularizedDensity first last hle T B v p q ∂μ =
    ∫⁻ q in H.historyLExp hle T v p '' (Subtype.val ⁻¹' H.historyMinDomain hle T B v p),
      H.regularizedDensity first last hle T B v p q ∂μ := by
  refine MeasureTheory.setLIntegral_eq_of_subset_of_eq_zero_on_sdiff μ
    (s := H.historyLExp hle T v p '' (Subtype.val ⁻¹' H.historyMinDomain hle T B v p))
    (t := H.regularMinimizerEndpoints first last hle T B v p)
    ((EventData.ObservedHistory.image_historyMinDomain_subset hv).trans inter_subset_left) ?_
  intro q hq
  have hI : H.historyLExp hle T v p '' (Subtype.val ⁻¹' H.historyMinDomain hle T B v p) =
      H.regularMinimizerEndpoints first last hle T B v p ∩
        {q | H.regularizedCost first last hle T B 0 v p q ≠ ⊤} :=
    EventData.ObservedHistory.image_historyMinDomain_of_mem_Ico hfloor hv hT
  rw [hI] at hq
  apply EventData.ObservedHistory.regularizedDensity_eq_zero_of_regularizedCost_eq_top
  by_contra hne
  exact hq.2 ⟨hq.1, hne⟩

end MinDomain

section InitialVector

private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_mfderivWithin_castSucc_eq {first : Fin (H.eventCount + 1)}
    {i : Fin H.eventCount} {T : ℝ} (hT : H.time i.succ = T)
    {α : (j : H.StageInterval first i.succ) → ℝ → (H.stage j.val).Carrier}
    {lo : Fin (H.eventCount + 1)} (hlo : first ≤ lo) (W : H.LWindow lo i.succ T)
    (hl : lo ≤ i.castSucc) (x : W.X) (Zx : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) (ha : W.a = 0)
    (heq : ∀ j : H.StageInterval lo i.succ,
      EqOn (W.f j ∘ lRegularizedCurve W.S W.D T x Zx) (α ⟨j.val, hlo.trans j.property.1, j.property.2⟩)
        (Icc (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T W.b j.val))) :
    W.f ⟨i.castSucc, hl, i.castSucc_lt_succ.le⟩ x =
        α ⟨i.castSucc, hlo.trans hl, i.castSucc_lt_succ.le⟩ 0 ∧
      ∃ e > 0, ∀ e' ∈ Ioc 0 e, mfderivWithin 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (α ⟨i.castSucc, hlo.trans hl, i.castSucc_lt_succ.le⟩) (Icc 0 e') 0 1 =
          (2 : ℝ) • mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (W.f ⟨i.castSucc, hl, i.castSucc_lt_succ.le⟩) x Zx := by
  have hb : 0 < W.b := ha ▸ W.lt
  have hTreg : T ∈ W.D.regular := by simpa [ha] using W.regular W.a ⟨le_rfl, W.lt.le⟩
  have hcs : H.time i.castSucc < T := hT ▸ H.time_strictMono i.castSucc_lt_succ
  have hstart : H.regularizedStageStart T 0 i.castSucc = 0 := by
    simp only [EventData.ObservedHistory.regularizedStageStart, EventData.ObservedHistory.stageEndTime_castSucc, hT]
    norm_num
  have hepos : 0 < H.regularizedStageEnd T W.b i.castSucc := by
    apply Real.sqrt_pos.2
    have := max_lt (show T - W.b ^ 2 < T by nlinarith) hcs
    linarith
  have hEq : EqOn (W.f ⟨i.castSucc, hl, i.castSucc_lt_succ.le⟩ ∘ lRegularizedCurve W.S W.D T x Zx)
      (α ⟨i.castSucc, hlo.trans hl, i.castSucc_lt_succ.le⟩)
      (Icc 0 (H.regularizedStageEnd T W.b i.castSucc)) := by
    have := heq ⟨i.castSucc, hl, i.castSucc_lt_succ.le⟩
    rw [hstart] at this
    exact this
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (lRegularizedCurve W.S W.D T x Zx) 0 := by
    have hpair : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).prod 𝓘(ℝ, ℝ)) ∞
        (fun r : ℝ => ((Zx, r) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace × ℝ)) 0 :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    exact ((lRegularizedCurve_smoothAt W.S W.solution T x Zx hTreg).comp 0 hpair).mdifferentiableAt
      (by simp)
  have hfd : MDifferentiableAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W.f ⟨i.castSucc, hl, i.castSucc_lt_succ.le⟩)
      (lRegularizedCurve W.S W.D T x Zx 0) :=
    (W.localDiffeomorph _ _).mdifferentiableAt (by simp)
  refine ⟨?_, _, hepos, fun e' he' => ?_⟩
  · have h0 := hEq ⟨le_rfl, hepos.le⟩
    simp only [Function.comp_apply, lRegularizedCurve_zero] at h0
    exact h0
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) e') 0 :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc he'.1 0 ⟨le_rfl, he'.1.le⟩)
  have hEq' := hEq.mono (Icc_subset_Icc le_rfl he'.2)
  have key : mfderivWithin 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (α ⟨i.castSucc, hlo.trans hl, i.castSucc_lt_succ.le⟩) (Icc 0 e') 0 =
      mfderivWithin 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (W.f ⟨i.castSucc, hl, i.castSucc_lt_succ.le⟩ ∘ lRegularizedCurve W.S W.D T x Zx)
        (Icc 0 e') 0 :=
    (mfderivWithin_congr hEq' (hEq' ⟨le_rfl, he'.1.le⟩)).symm
  rw [key, mfderivWithin_eq_mfderiv hu (hfd.comp 0 hcd), mfderiv_comp 0 hfd hcd]
  change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W.f ⟨i.castSucc, hl, i.castSucc_lt_succ.le⟩)
    (lRegularizedCurve W.S W.D T x Zx 0)
    (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (lRegularizedCurve W.S W.D T x Zx) 0) = _
  rw [lRegularizedCurve_velocity_zero W.S W.solution T x Zx hTreg]
  have key₂ : ∀ y : W.X, y = x →
      mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W.f ⟨i.castSucc, hl, i.castSucc_lt_succ.le⟩) y
        ((2 : ℝ) • Zx) =
      (2 : ℝ) • mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (W.f ⟨i.castSucc, hl, i.castSucc_lt_succ.le⟩) x Zx := by
    rintro y rfl
    rw [map_smul]
  exact key₂ _ (lRegularizedCurve_zero _ _ _ _)

private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.lo_le_castSucc {lo : Fin (H.eventCount + 1)} {i : Fin H.eventCount} {T : ℝ}
    (hT : H.time i.succ = T) (W : H.LWindow lo i.succ T) (ha : W.a = 0) : lo ≤ i.castSucc := by
  refine Fin.le_castSucc_iff.2 (lt_of_le_of_ne W.le fun h => ?_)
  have hlow : T - W.b ^ 2 ∈ H.stageDomain i.succ := h ▸ W.lower
  have := H.time_le_of_mem_stageDomain hlow
  have hb : 0 < W.b := ha ▸ W.lt
  nlinarith [pow_pos hb 2]

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.HasHistoryLInitialVector.eq_of_eqOn_of_time_succ_eq {first : Fin (H.eventCount + 1)}
    {i : Fin H.eventCount} (hf : first ≤ i.castSucc) {T : ℝ} (hT : H.time i.succ = T)
    {α β : (j : H.StageInterval first i.succ) → ℝ → (H.stage j.val).Carrier}
    {p : (H.stage i.succ).Carrier} {Z Z' : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p}
    (hα : H.HasHistoryLInitialVector T α p Z) (hβ : H.HasHistoryLInitialVector T β p Z')
    {η : ℝ} (hη : 0 < η)
    (h : EqOn (α ⟨i.castSucc, hf, i.castSucc_lt_succ.le⟩)
      (β ⟨i.castSucc, hf, i.castSucc_lt_succ.le⟩)
      (Icc 0 η)) : Z = Z' := by
  classical
  obtain ⟨lo₁, hlo₁, W₁, x₁, Zx₁, ha₁, -, hZ₁, -, heq₁⟩ := hα
  obtain ⟨lo₂, hlo₂, W₂, x₂, Zx₂, ha₂, -, hZ₂, -, heq₂⟩ := hβ
  have hl₁ := EventData.ObservedHistory.lo_le_castSucc hT W₁ ha₁
  have hl₂ := EventData.ObservedHistory.lo_le_castSucc hT W₂ ha₂
  obtain ⟨hx₁, e₁, he₁, hd₁⟩ := EventData.ObservedHistory.exists_mfderivWithin_castSucc_eq hT hlo₁ W₁ hl₁ x₁ Zx₁ ha₁ heq₁
  obtain ⟨hx₂, e₂, he₂, hd₂⟩ := EventData.ObservedHistory.exists_mfderivWithin_castSucc_eq hT hlo₂ W₂ hl₂ x₂ Zx₂ ha₂ heq₂
  have hy : W₂.f ⟨i.castSucc, hl₂, i.castSucc_lt_succ.le⟩ x₂ =
      W₁.f ⟨i.castSucc, hl₁, i.castSucc_lt_succ.le⟩ x₁ :=
    hx₂.trans ((h ⟨le_rfl, hη.le⟩).symm.trans hx₁.symm)
  have he : 0 < min η (min e₁ e₂) := lt_min hη (lt_min he₁ he₂)
  have hc := mfderivWithin_congr (I := 𝓘(ℝ, ℝ)) (I' := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (h.mono (Icc_subset_Icc le_rfl (min_le_left η (min e₁ e₂)))) (h ⟨le_rfl, hη.le⟩)
  have k₁ := hd₁ _ ⟨he, (min_le_right _ _).trans (min_le_left _ _)⟩
  have k₂ := hd₂ _ ⟨he, (min_le_right _ _).trans (min_le_right _ _)⟩
  rw [hc] at k₁
  have hV : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W₁.f ⟨i.castSucc, hl₁, i.castSucc_lt_succ.le⟩) x₁ Zx₁ =
      mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W₂.f ⟨i.castSucc, hl₂, i.castSucc_lt_succ.le⟩) x₂ Zx₂ :=
    smul_right_injective DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (two_ne_zero : (2 : ℝ) ≠ 0) (k₁.symm.trans k₂)
  have : Nonempty W₁.X := ⟨x₁⟩
  have hψ₁ := W₁.eventually_regularCrossing_invFun i hl₁ le_rfl x₁
  set ψ : (H.stage i.castSucc).Carrier → (H.stage i.succ).Carrier := fun q =>
    W₁.f ⟨i.succ, hl₁.trans i.castSucc_lt_succ.le, le_rfl⟩
      (Function.invFun (W₁.f ⟨i.castSucc, hl₁, i.castSucc_lt_succ.le.trans le_rfl⟩) q) with hψdef
  have hψ₂ : ∀ᶠ q in 𝓝 (W₂.f ⟨i.castSucc, hl₂, i.castSucc_lt_succ.le.trans le_rfl⟩ x₂),
      (H.event i).RegularCrossing q (ψ q) := by
    change ∀ᶠ q in 𝓝 (W₂.f ⟨i.castSucc, hl₂, i.castSucc_lt_succ.le⟩ x₂), _
    rw [hy]
    exact hψ₁
  have m₁ := W₁.mfderiv_apply_mfderiv_eq_of_regularCrossing i hl₁ le_rfl x₁ hψ₁ Zx₁
  have m₂ := W₂.mfderiv_apply_mfderiv_eq_of_regularCrossing i hl₂ le_rfl x₂ hψ₂ Zx₂
  rw [← hZ₁, ← hZ₂]
  change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (W₁.f ⟨i.succ, hl₁.trans i.castSucc_lt_succ.le, le_rfl⟩) x₁ Zx₁ =
    mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W₂.f ⟨i.succ, hl₂.trans i.castSucc_lt_succ.le, le_rfl⟩) x₂ Zx₂
  rw [← m₁, ← m₂]
  change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ψ (W₁.f ⟨i.castSucc, hl₁, i.castSucc_lt_succ.le⟩ x₁)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W₁.f ⟨i.castSucc, hl₁, i.castSucc_lt_succ.le⟩) x₁ Zx₁) =
    mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ψ (W₂.f ⟨i.castSucc, hl₂, i.castSucc_lt_succ.le⟩ x₂)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W₂.f ⟨i.castSucc, hl₂, i.castSucc_lt_succ.le⟩) x₂ Zx₂)
  rw [hV, hy]

end InitialVector

section Injective

variable {first last k : Fin (H.eventCount + 1)} {hle : first ≤ last} {T B v₁ v₂ : ℝ}
  {p : (H.stage last).Carrier}

private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.eqOn_of_truncate_eq (hkl : k ≤ last)
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B ≤ metricScalarAt (H.stageMetric j t) x)
    (hv₁ : 0 < v₁) (h12 : v₁ < v₂) (hk : T - v₁ ^ 2 ∈ H.stageDomain k)
    {α β : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier}
    (hαg : H.IsHistoryLGeodesicOn hle T v₂ α)
    (hαac : ∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (α j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v₂ j.val))
    (hαp : α ⟨last, hle, le_rfl⟩ 0 = p)
    (hαmin : H.regularizedExtendedAction first last T B 0 v₂ α =
      H.regularizedCost first last hle T B 0 v₂ (α ⟨last, hle, le_rfl⟩ 0)
        (α ⟨first, le_rfl, hle⟩ v₂))
    (hαfin : H.regularizedExtendedAction first last T B 0 v₂ α ≠ ⊤)
    (hβg : H.IsHistoryLGeodesicOn hle T v₂ β)
    (hβac : ∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (β j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v₂ j.val))
    (hβp : β ⟨last, hle, le_rfl⟩ 0 = p)
    (hβmin : H.regularizedExtendedAction first last T B 0 v₂ β =
      H.regularizedCost first last hle T B 0 v₂ (β ⟨last, hle, le_rfl⟩ 0)
        (β ⟨first, le_rfl, hle⟩ v₂))
    (hβfin : H.regularizedExtendedAction first last T B 0 v₂ β ≠ ⊤)
    (hfk : first ≤ k) (hx : α ⟨k, hfk, hkl⟩ v₁ = β ⟨k, hfk, hkl⟩ v₁)
    (j : H.StageInterval first last) (hkj : k ≤ j.val) {r : ℝ}
    (hr : r ∈ Icc (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v₂ j.val))
    (hrv : r ≤ v₁) : α j r = β j r := by
  classical
  obtain ⟨hupper, hlower⟩ := EventData.ObservedHistory.stage_time_membership_of_action_eq_cost hαmin hαfin
  have hv₂ : 0 < v₂ := hv₁.trans h12
  have hkI : T - v₁ ^ 2 ∈ Icc (H.time k) (H.stageEndTime k) :=
    ⟨H.time_le_of_mem_stageDomain hk, H.le_stageEndTime_of_mem_stageDomain hk⟩
  have hnode : ∀ {γ : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier},
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        (H.event i).RegularCrossing
          (γ ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩ (Real.sqrt (T - H.time i.succ)))
          (γ ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩ (Real.sqrt (T - H.time i.succ)))) →
      ∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∃ z : (H.event i).old,
          z.val.val = γ ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩
            (Real.sqrt (T - H.time i.succ)) ∧
          (H.event i).oldOutput z = γ ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩
            (Real.sqrt (T - H.time i.succ)) := fun hc i hf hl =>
    let ⟨z, _, h1, h2⟩ := hc i hf hl
    ⟨z, h1, h2⟩
  have hcα := EventData.ObservedHistory.regularizedExtendedAction_truncate_eq_regularizedCost hle hfk hkl hv₁.le h12.le hk
    hfloor α hαac (hnode hαg.2.1) hαmin hαfin
  have hcβ := EventData.ObservedHistory.regularizedExtendedAction_truncate_eq_regularizedCost hle hfk hkl hv₁.le h12.le hk
    hfloor β hβac (hnode hβg.2.1) hβmin hβfin
  have hU : H.regularizedExtendedAction k last T B 0 v₁
        (fun j => α ⟨j.val, hfk.trans j.property.1, j.property.2⟩) =
      H.regularizedExtendedAction k last T B 0 v₁
        (fun j => β ⟨j.val, hfk.trans j.property.1, j.property.2⟩) := by
    rw [hcα.1, hcβ.1, hαp, hβp, hx]
  let γ : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier := fun j =>
    if k < j.val then β j else if j.val < k then α j else piecewise (Iic v₁) (β j) (α j)
  have hγgt : ∀ j : H.StageInterval first last, k < j.val → γ j = β j := fun j h => by
    simp only [γ, ite_eq_left h]
  have hγlt : ∀ j : H.StageInterval first last, j.val < k → γ j = α j := fun j h => by
    simp only [γ, ite_eq_right (not_lt.2 h.le), ite_eq_left h]
  have hγeq : ∀ j : H.StageInterval first last, j.val = k →
      γ j = piecewise (Iic v₁) (β j) (α j) := fun j h => by
    simp only [γ, h, lt_irrefl, ite_false]
  have hγle : ∀ (j : H.StageInterval first last) (r : ℝ), k ≤ j.val → r ≤ v₁ → γ j r = β j r := by
    intro j r hj hr
    rcases hj.lt_or_eq with h | h
    · rw [hγgt j h]
    · rw [hγeq j h.symm, piecewise_eq_of_mem _ _ _ (mem_Iic.2 hr)]
  have hγge : ∀ (j : H.StageInterval first last) (r : ℝ), j.val ≤ k → v₁ ≤ r → γ j r = α j r := by
    intro j r hj hr
    rcases hj.lt_or_eq with h | h
    · rw [hγlt j h]
    rcases hr.lt_or_eq with h' | h'
    · rw [hγeq j h, piecewise_eq_of_notMem _ _ _ fun hm => absurd (mem_Iic.1 hm) (not_le.2 h')]
    · subst h'
      obtain rfl : j = ⟨k, hfk, hkl⟩ := Subtype.ext h
      rw [hγeq _ rfl, piecewise_eq_of_mem _ _ _ (mem_Iic.2 le_rfl)]
      exact hx.symm
  have hγac : ∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (γ j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v₂ j.val) := by
    intro j
    rcases lt_trichotomy j.val k with h | h | h
    · rw [hγlt j h]
      exact hαac j
    · obtain rfl : j = ⟨k, hfk, hkl⟩ := Subtype.ext h
      rw [hγeq _ rfl]
      have hs : H.regularizedStageStart T 0 k ≤ v₁ :=
        (EventData.ObservedHistory.regularizedStageStart_le_of_le le_rfl hv₁.le k).trans
          (H.regularizedStageStart_eq_of_mem_Icc hv₁.le hkI).le
      have he : v₁ ≤ H.regularizedStageEnd T v₂ k :=
        (H.regularizedStageEnd_eq_of_mem_stageDomain hv₁.le hk).symm.le.trans
          (EventData.ObservedHistory.regularizedStageEnd_le_of_le hv₁.le h12.le k)
      have hb := (H.regularizedStage_bounds le_rfl hv₂.le hupper hlower ⟨k, hfk, hkl⟩).2.1
      dsimp only at hb ⊢
      refine Manifold.absolutelyContinuousOnInterval_piecewise_Iic ?_ ?_ hs he hx.symm
      · apply Manifold.absolutelyContinuousOnInterval_mono (hβac _)
        rw [uIcc_of_le hs, uIcc_of_le hb]
        exact Icc_subset_Icc le_rfl he
      · apply Manifold.absolutelyContinuousOnInterval_mono (hαac _)
        rw [uIcc_of_le he, uIcc_of_le hb]
        exact Icc_subset_Icc hs le_rfl
    · rw [hγgt j h]
      exact hβac j
  have hγp : γ ⟨last, hle, le_rfl⟩ 0 = p := (hγle _ 0 hkl hv₁.le).trans hβp
  have hγq : γ ⟨first, le_rfl, hle⟩ v₂ = α ⟨first, le_rfl, hle⟩ v₂ := hγge _ v₂ hfk h12.le
  have hγcross : ∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      (H.event i).RegularCrossing
        (γ ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩ (Real.sqrt (T - H.time i.succ)))
        (γ ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩ (Real.sqrt (T - H.time i.succ))) := by
    intro i hf hl
    rcases le_or_gt k i.castSucc with hki | hik
    · have hks := hki.trans_lt i.castSucc_lt_succ
      have hw : Real.sqrt (T - H.time i.succ) ≤ v₁ := by
        have h1 := EventData.ObservedHistory.lt_stageEndTime_of_mem_stageDomain_of_lt hk hks
        have h2 := EventData.ObservedHistory.stageEndTime_le_time_of_lt hks
        exact ((Real.sqrt_lt' hv₁).2 (by linarith)).le
      rw [hγle ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩ _ hki hw,
        hγle ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩ _ hks.le hw]
      exact hβg.2.1 i hf hl
    · have hsk : i.succ ≤ k := Fin.castSucc_lt_iff_succ_le.1 hik
      have hw : v₁ ≤ Real.sqrt (T - H.time i.succ) := by
        apply Real.le_sqrt_of_sq_le
        have := (H.time_strictMono.monotone hsk).trans (H.time_le_of_mem_stageDomain hk)
        linarith
      rw [hγge ⟨i.castSucc, hf, i.castSucc_lt_succ.le.trans hl⟩ _ hik.le hw,
        hγge ⟨i.succ, hf.trans i.castSucc_lt_succ.le, hl⟩ _ hsk hw]
      exact hαg.2.1 i hf hl
  have hsc : ∀ t ∈ Ioo (H.regularizedStageStart T 0 k) (H.regularizedStageEnd T v₂ k),
      ∀ x : (H.stage k).Carrier, -B ≤ metricScalarAt (H.stageMetric k (T - t ^ 2)) x :=
    fun t ht x => hfloor k _ (H.mapsTo_regularizedStage_Ioo T 0 v₂ k ht) x
  have hsplitγ := EventData.ObservedHistory.regularizedExtendedAction_eq_add_at_parameter k hfk hkl le_rfl hv₁.le h12.le hk
    hsc γ hγac
  have hsplitα := EventData.ObservedHistory.regularizedExtendedAction_eq_add_at_parameter k hfk hkl le_rfl hv₁.le h12.le hk
    hsc α hαac
  have hUγ : H.regularizedExtendedAction k last T B 0 v₁
        (fun j => γ ⟨j.val, hfk.trans j.property.1, j.property.2⟩) =
      H.regularizedExtendedAction k last T B 0 v₁
        (fun j => β ⟨j.val, hfk.trans j.property.1, j.property.2⟩) := by
    unfold EventData.ObservedHistory.regularizedExtendedAction
    refine Finset.sum_congr rfl fun j _ =>
      H.stageRegularizedExtendedAction_congr j.val T B _ _ _ _ fun r hr => ?_
    have hb := (H.regularizedStage_bounds le_rfl hv₁.le hupper hk j).2.2
    exact hγle _ r j.property.1 (hr.2.le.trans hb)
  have hLγ : H.regularizedExtendedAction first k T B v₁ v₂
        (fun j => γ ⟨j.val, j.property.1, j.property.2.trans hkl⟩) =
      H.regularizedExtendedAction first k T B v₁ v₂
        (fun j => α ⟨j.val, j.property.1, j.property.2.trans hkl⟩) := by
    unfold EventData.ObservedHistory.regularizedExtendedAction
    refine Finset.sum_congr rfl fun j _ =>
      H.stageRegularizedExtendedAction_congr j.val T B _ _ _ _ fun r hr => ?_
    have hb := (H.regularizedStage_bounds hv₁.le h12.le hkI hlower j).1
    exact hγge _ r j.property.2 (hb.trans hr.1.le)
  have hγact : H.regularizedExtendedAction first last T B 0 v₂ γ =
      H.regularizedExtendedAction first last T B 0 v₂ α := by
    rw [hsplitγ, hsplitα, hUγ, hLγ, ← hU]
  have hγmin : H.regularizedExtendedAction first last T B 0 v₂ γ =
      H.regularizedCost first last hle T B 0 v₂ (γ ⟨last, hle, le_rfl⟩ 0)
        (γ ⟨first, le_rfl, hle⟩ v₂) := by
    rw [hγact, hγp, hγq, hαmin, hαp]
  have hγfin : H.regularizedExtendedAction first last T B 0 v₂ γ ≠ ⊤ := by
    rw [hγact]
    exact hαfin
  have hagree := EventData.ObservedHistory.IsHistoryLGeodesicOn.eqOn_of_eqOn_Ioi hfloor hαg hαac hγac hγcross hγmin hγfin
    hv₂ h12 fun j r hr hvr => by
      rcases le_or_gt j.val k with hjk | hkj
      · exact (hγge j r hjk hvr.le).symm
      · have he := H.regularizedStageEnd_eq_of_lt hk hkj (pow_le_pow_left₀ hv₁.le h12.le 2)
        have hb := (H.regularizedStage_bounds le_rfl hv₁.le hupper hk
          ⟨j.val, hkj.le, j.property.2⟩).2.2
        dsimp only at hb
        linarith [hr.2]
  exact (hagree j hr).trans (hγle j r hkj hrv)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.injOn_historyLExp_of_lt_of_mem_Ico (hkl : k ≤ last)
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B ≤ metricScalarAt (H.stageMetric j t) x)
    (hT : T ∈ Ico (H.time last) (H.stageEndTime last)) (hv₁ : 0 < v₁) (h12 : v₁ < v₂)
    (hk : T - v₁ ^ 2 ∈ H.stageDomain k) :
    InjOn (H.historyLExp hkl T v₁ p) (Subtype.val ⁻¹' H.historyMinDomain hle T B v₂ p) := by
  classical
  intro Z₁ hZ₁ Z₂ hZ₂ hE
  apply Subtype.ext
  obtain ⟨α, hαg, hαi, hαac, hαp, hαmin, hαfin⟩ := hZ₁
  obtain ⟨β, hβg, hβi, hβac, hβp, hβmin, hβfin⟩ := hZ₂
  rw [← hαp] at hαmin
  rw [← hβp] at hβmin
  obtain ⟨hupper, hlower⟩ := EventData.ObservedHistory.stage_time_membership_of_action_eq_cost hαmin hαfin
  have hv₂ : 0 < v₂ := hv₁.trans h12
  have hfk := EventData.ObservedHistory.first_le_of_mem_stageDomain hv₁.le h12.le hlower hk
  have hxα : H.historyLExp hkl T v₁ p Z₁ = α ⟨k, hfk, hkl⟩ v₁ :=
    EventData.ObservedHistory.historyLExp_eq hv₁ Z₁ (EventData.ObservedHistory.isHistoryLGeodesicOn_truncate hfloor hfk hkl hv₁ h12.le hk hαg hαac
      hαmin hαfin) (hαi.truncate hv₁ hfk hk)
  have hxβ : H.historyLExp hkl T v₁ p Z₂ = β ⟨k, hfk, hkl⟩ v₁ :=
    EventData.ObservedHistory.historyLExp_eq hv₁ Z₂ (EventData.ObservedHistory.isHistoryLGeodesicOn_truncate hfloor hfk hkl hv₁ h12.le hk hβg hβac
      hβmin hβfin) (hβi.truncate hv₁ hfk hk)
  have hx : α ⟨k, hfk, hkl⟩ v₁ = β ⟨k, hfk, hkl⟩ v₁ := hxα.symm.trans (hE.trans hxβ)
  have hagree := EventData.ObservedHistory.eqOn_of_truncate_eq hkl hfloor hv₁ h12 hk hαg hαac hαp hαmin hαfin hβg hβac hβp
    hβmin hβfin hfk hx
  rcases hT.1.lt_or_eq with hlt | heq
  · have hstart : H.regularizedStageStart T 0 last = 0 :=
      H.regularizedStageStart_eq_of_mem_Icc le_rfl hupper
    have hη : 0 < min v₁ (H.regularizedStageEnd T v₂ last) := by
      refine lt_min hv₁ (Real.sqrt_pos.2 ?_)
      have := max_lt (show T - v₂ ^ 2 < T by nlinarith) hlt
      linarith
    refine EventData.ObservedHistory.HasHistoryLInitialVector.eq_of_eqOn hle hlt hαi hβi hη fun r hr => ?_
    exact hagree ⟨last, hle, le_rfl⟩ hkl
      ⟨hstart.le.trans hr.1, hr.2.trans (min_le_right _ _)⟩ (hr.2.trans (min_le_left _ _))
  · have hfl : first < last := by
      refine lt_of_le_of_ne hle fun h => ?_
      subst h
      have := H.time_le_of_mem_stageDomain hlower
      nlinarith [pow_pos hv₂ 2]
    obtain ⟨i, rfl⟩ : ∃ i : Fin H.eventCount, i.succ = last :=
      Fin.exists_succ_eq.2 (ne_of_gt ((Fin.zero_le first).trans_lt hfl))
    have hf : first ≤ i.castSucc := Fin.le_castSucc_iff.2 hfl
    have hks : k ≤ i.castSucc := by
      refine Fin.le_castSucc_iff.2 (lt_of_le_of_ne hkl fun h => ?_)
      subst h
      have := H.time_le_of_mem_stageDomain hk
      nlinarith [pow_pos hv₁ 2]
    have hcs : H.time i.castSucc < T := heq ▸ H.time_strictMono i.castSucc_lt_succ
    have hstart : H.regularizedStageStart T 0 i.castSucc = 0 := by
      simp only [EventData.ObservedHistory.regularizedStageStart, EventData.ObservedHistory.stageEndTime_castSucc, ← heq]
      norm_num
    have hη : 0 < min v₁ (H.regularizedStageEnd T v₂ i.castSucc) := by
      refine lt_min hv₁ (Real.sqrt_pos.2 ?_)
      have := max_lt (show T - v₂ ^ 2 < T by nlinarith) hcs
      linarith
    refine EventData.ObservedHistory.HasHistoryLInitialVector.eq_of_eqOn_of_time_succ_eq hf heq hαi hβi hη fun r hr => ?_
    exact hagree ⟨i.castSucc, hf, i.castSucc_lt_succ.le⟩ hks
      ⟨hstart.le.trans hr.1, hr.2.trans (min_le_right _ _)⟩ (hr.2.trans (min_le_left _ _))

end Injective

end ObservedHistory

namespace RetainedCoreHistory

variable (H : RetainedCoreHistory.{u})

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : MeasurableSpace P.Carrier :=
  borel P.Carrier

theorem exists_reducedVolume_eq_lintegral_image_historyMinDomain_of_mem_Ico :
    ∃ b : ℝ, ∀ B₀ : ℝ, b ≤ B₀ → ∀ (k : Fin (H.eventCount + 1)) (p : (H.stage k).Carrier)
      (T v : ℝ)
      (hle : H.toHistory.activeStage (projIcc 0 H.horizon H.horizon_nonneg (T - v ^ 2)) ≤ k),
      0 < v → T ∈ Ico (H.toHistory.time k) (H.toHistory.stageEndTime k) →
      H.reducedVolume k p T v =
        ∫⁻ q in H.toHistory.historyLExp hle T v p ''
            (Subtype.val ⁻¹' H.toHistory.historyMinDomain hle T B₀ v p),
          H.toHistory.regularizedDensity _ k hle T B₀ v p q
          ∂riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (H.stage (H.toHistory.activeStage
              (projIcc 0 H.horizon H.horizon_nonneg (T - v ^ 2)))).Carrier
            (H.toHistory.stageMetric _ (T - v ^ 2)) := by
  obtain ⟨b, hb⟩ := H.exists_reducedVolume_eq_lintegral
  obtain ⟨b', -, hfloor⟩ := H.exists_stageMetric_scalar_lower_bound
  refine ⟨max b b', fun B₀ hB₀ k p T v hle hv hT => ?_⟩
  refine (hb B₀ (le_of_max_le_left hB₀) k p T v hle).trans ?_
  exact EventData.ObservedHistory.setLIntegral_regularMinimizerEndpoints_eq_of_mem_Ico (H := H.toHistory)
    (first := H.toHistory.activeStage (projIcc 0 H.horizon H.horizon_nonneg (T - v ^ 2)))
    (last := k) (hle := hle) (T := T) (B := B₀) (v := v) (p := p)
    (fun j t ht x => (neg_le_neg (le_of_max_le_right hB₀)).trans (hfloor j t ht x)) hv hT _

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end EventBaseSource

section WindowChainSource

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman

universe u

namespace LWindowChain
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem exists_contMDiff_eqOn {X : Type u} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    {γ : ℝ → X} {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ γ (Ioo (a - r) (b + r))) :
    ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ η ∧ EqOn η γ (Ioo (a - r / 2) (b + r / 2)) :=
  DifferentialGeometry.Geometry.Comparison.Variation.Curve.exists_contMDiff_eqOn_of_contMDiffOn
    hab hr hγ

private theorem mem_regularizedStage_Ioo' {H : ObservedHistory.{u}} {T a b r : ℝ} (ha : 0 ≤ a)
    (hr : r ∈ Ioo a b) {j : Fin (H.eventCount + 1)}
    (ht : T - r ^ 2 ∈ Ioo (H.time j) (H.stageEndTime j)) :
    r ∈ Ioo (H.regularizedStageStart T a j) (H.regularizedStageEnd T b j) := by
  have hr0 : 0 < r := ha.trans_lt hr.1
  have ha2 : a ^ 2 < r ^ 2 := pow_lt_pow_left₀ hr.1 ha two_ne_zero
  have hb2 : r ^ 2 < b ^ 2 := pow_lt_pow_left₀ hr.2 hr0.le two_ne_zero
  constructor
  · apply (Real.sqrt_lt' hr0).2
    have := lt_min (show T - r ^ 2 < T - a ^ 2 by linarith) ht.2
    linarith
  · apply (Real.lt_sqrt hr0.le).2
    have := max_lt (show T - b ^ 2 < T - r ^ 2 by linarith) ht.1
    linarith

end LWindowChain

variable {H : ObservedHistory.{u}}

private def PieceData {fst last : Fin (H.eventCount + 1)} (T v : ℝ)
    (α : (j : H.StageInterval fst last) → ℝ → (H.stage j.val).Carrier) (x y : ℝ) : Prop :=
  ∃ (lo hi : Fin (H.eventCount + 1)) (hlo : fst ≤ lo) (hhi : hi ≤ last) (W : H.LWindow lo hi T)
    (γ : ℝ → W.X), ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ γ ∧
    (∃ a b, a < x ∧ y < b ∧ IsLRegularizedGeodesicOn W.S W.D T γ (Ioo a b)) ∧
    Icc x y ⊆ Icc W.a W.b ∧ (0 < x → W.a < x) ∧ (y < v → y < W.b) ∧
    (∀ j : H.StageInterval lo hi, EqOn (W.f j ∘ γ)
      (α ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩)
      (Icc (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val))) ∧
    (∀ j, T - y ^ 2 ∈ H.stageDomain j → lo ≤ j) ∧ (∀ j, T - x ^ 2 ∈ H.stageDomain j → j ≤ hi)

private theorem pieceData_of_window {first last fst : Fin (H.eventCount + 1)} (hfst : first ≤ fst)
    {T v : ℝ} {α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier}
    {lo hi : Fin (H.eventCount + 1)} (hlo : first ≤ lo) (hhi : hi ≤ last)
    (W : H.LWindow lo hi T) (γ : ℝ → W.X) {a₀ b₀ : ℝ}
    (hgeo : IsLRegularizedGeodesicOn W.S W.D T γ (Ioo a₀ b₀))
    (heq : ∀ j : H.StageInterval lo hi, EqOn (W.f j ∘ γ)
      (α ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩)
      (Icc (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val)))
    {x y a' b' : ℝ} (hxy : x < y) (ha' : W.a ≤ a') (ha'x : a' ≤ x) (hx0 : 0 < x → a' < x)
    (hyb' : y < b') (hb' : b' ≤ W.b) (ha₀ : a₀ < a') (hb₀ : b' < b₀)
    {lo' hi' : Fin (H.eventCount + 1)} (hlo' : lo ≤ lo') (hhi' : hi' ≤ hi) (hle' : lo' ≤ hi')
    (hfst' : fst ≤ lo') (hup : T - a' ^ 2 ∈ H.stageDomain hi')
    (hdown : T - b' ^ 2 ∈ H.stageDomain lo') :
    PieceData T v (fun j : H.StageInterval fst last =>
      α ⟨j.val, hfst.trans j.property.1, j.property.2⟩) x y := by
  have hab' : a' < b' := ha'x.trans_lt (hxy.trans hyb')
  set r := min (a' - a₀) (b₀ - b') with hr
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  have hsub : Ioo (a' - r) (b' + r) ⊆ Ioo a₀ b₀ := Ioo_subset_Ioo (by
    have := min_le_left (a' - a₀) (b₀ - b'); linarith) (by
    have := min_le_right (a' - a₀) (b₀ - b'); linarith)
  obtain ⟨η, hη, hηeq⟩ := LWindowChain.exists_contMDiff_eqOn hab'.le hr0
    ((hgeo.contMDiffOn W.solution isOpen_Ioo).mono hsub)
  let W' := W.restrict hlo' hhi' hle' ha' hab' hb' hup hdown
  have hsub' : Ioo (a' - r / 2) (b' + r / 2) ⊆ Ioo a₀ b₀ :=
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans hsub
  refine ⟨lo', hi', hfst', hhi'.trans hhi, W', η, hη, ⟨a' - r / 2, b' + r / 2, by linarith,
    by linarith, ?_⟩, Icc_subset_Icc ha'x hyb'.le, fun hx => hx0 hx, fun _ => hyb', ?_, ?_, ?_⟩
  · have hg : IsLRegularizedGeodesicOn W.S W.D T γ (Ioo (a' - r / 2) (b' + r / 2)) :=
      fun t ht => hgeo t (hsub' ht)
    exact hg.congr_of_eventuallyEq fun t ht =>
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun t' ht' => hηeq ht'
  · intro j t ht
    have htab : t ∈ Icc a' b' := W'.piece_subset j ht
    have hηt : η t = γ t := hηeq ⟨by linarith [htab.1], by linarith [htab.2]⟩
    have ht' : t ∈ Icc (H.regularizedStageStart T W.a j.val)
        (H.regularizedStageEnd T W.b j.val) :=
      ⟨(regularizedStageStart_le_of_le W.nonneg ha' j.val).trans ht.1,
        ht.2.trans (regularizedStageEnd_le_of_le ((W.nonneg.trans ha').trans hab'.le) hb' j.val)⟩
    change W.f ⟨j.val, hlo'.trans j.property.1, j.property.2.trans hhi'⟩ (η t) = _
    rw [hηt]
    exact heq ⟨j.val, hlo'.trans j.property.1, j.property.2.trans hhi'⟩ ht'
  · intro j hj
    have hy0 : 0 ≤ y := (W.nonneg.trans ha').trans (ha'x.trans hxy.le)
    exact ObservedHistory.stageIndex_le_of_mem_stageDomain_of_le hdown hj (by nlinarith)
  · intro j hj
    have hx0' : 0 ≤ a' := W.nonneg.trans ha'
    exact ObservedHistory.stageIndex_le_of_mem_stageDomain_of_le hj hup (by nlinarith)

private theorem exists_stage_of_le {fst last : Fin (H.eventCount + 1)} {T v b : ℝ}
    (hT : T ∈ H.stageDomain last) (hvf : H.time fst < T - v ^ 2) (hb : 0 ≤ b)
    (hbv : b ≤ v + min v ((T - v ^ 2 - H.time fst) / (4 * v))) (hv : 0 < v) :
    ∃ j, T - b ^ 2 ∈ H.stageDomain j ∧ fst ≤ j := by
  set ε := min v ((T - v ^ 2 - H.time fst) / (4 * v)) with hε
  have hε1 : ε ≤ v := min_le_left _ _
  have hε2 : ε ≤ (T - v ^ 2 - H.time fst) / (4 * v) := min_le_right _ _
  have hε2' : 4 * v * ε ≤ T - v ^ 2 - H.time fst := by
    rw [le_div_iff₀ (by positivity)] at hε2
    linarith
  have hεnn : 0 ≤ ε := le_min hv.le (div_nonneg (by linarith) (by positivity))
  have htime : H.time fst < T - b ^ 2 := by nlinarith
  have hTh : T ≤ H.horizon := (H.le_stageEndTime_of_mem_stageDomain hT).trans
    (H.stageEndTime_le_horizon last)
  have hmem : T - b ^ 2 ∈ Icc (0 : ℝ) H.horizon :=
    ⟨(H.time_nonneg fst).trans htime.le, by nlinarith [sq_nonneg b]⟩
  refine ⟨_, H.activeStage_mem ⟨_, hmem⟩, ?_⟩
  exact ObservedHistory.stageIndex_le_of_mem_stageDomain_of_le (H.time_mem_stageDomain fst)
    (H.activeStage_mem ⟨_, hmem⟩) htime.le

private theorem exists_cover {first last : Fin (H.eventCount + 1)} (hle : first ≤ last)
    {T v₂ : ℝ} {α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier}
    (hgeo : H.IsHistoryLGeodesicOn hle T v₂ α) {p : (H.stage last).Carrier}
    {Z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p} (hZ : H.HasHistoryLInitialVector T α p Z)
    (hT : T ∈ H.stageDomain last) {v : ℝ} (hv : 0 < v) (hv₂ : v < v₂)
    {fst : Fin (H.eventCount + 1)} (hfst : first ≤ fst) (hvf : H.time fst < T - v ^ 2) :
    ∀ s ∈ Icc 0 v, ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧ ∀ x y, x < y → Icc x y ⊆ U →
      Icc x y ⊆ Icc 0 v → PieceData T v (fun j : H.StageInterval fst last =>
        α ⟨j.val, hfst.trans j.property.1, j.property.2⟩) x y := by
  set ε := min v ((T - v ^ 2 - H.time fst) / (4 * v)) with hε
  have hε0 : 0 < ε := lt_min hv (div_pos (by linarith) (by positivity))
  have hTh : T ≤ H.horizon := (H.le_stageEndTime_of_mem_stageDomain hT).trans
    (H.stageEndTime_le_horizon last)
  have hvT : 0 ≤ T - v ^ 2 := (H.time_nonneg fst).trans hvf.le
  intro s hs
  rcases eq_or_lt_of_le hs.1 with hs0 | hs0
  · subst hs0
    obtain ⟨lo₀, hlo₀, W₀, x₀, Zx, ha₀, -, -, hb₀, heq₀⟩ := hZ
    obtain ⟨α₂, J₂, hJo, hJc, h0J, hbJ, hcurve⟩ := hb₀
    have hgeo₀ : IsLRegularizedGeodesicOn W₀.S W₀.D T (lRegularizedCurve W₀.S W₀.D T x₀ Zx) J₂ :=
      hcurve.2.2.congr_of_eventuallyEq fun r hr => Filter.eventually_of_mem (hJo.mem_nhds hr)
        fun r' hr' => lRegularizedCurve_eqOn W₀.S W₀.solution T hJo hJc h0J hcurve hr'
    obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hJo 0 h0J
    have hb0 : 0 < W₀.b := ha₀ ▸ W₀.lt
    have hsubJ : Ioo (-r₁) W₀.b ⊆ J₂ := by
      intro t ht
      by_cases htr : t < r₁
      · apply hball
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨ht.1, htr⟩
      · exact hJc.Icc_subset h0J hbJ ⟨by linarith, ht.2.le⟩
    refine ⟨Ioo (-r₁) W₀.b, isOpen_Ioo, ⟨by linarith, hb0⟩, fun x y hxy hU hI => ?_⟩
    have hx : 0 ≤ x := (hI (left_mem_Icc.2 hxy.le)).1
    have hyv : y ≤ v := (hI (right_mem_Icc.2 hxy.le)).2
    have hyb : y < W₀.b := (hU (right_mem_Icc.2 hxy.le)).2
    set b' := min ((y + W₀.b) / 2) (y + ε) with hb'
    have hb'y : y < b' := lt_min (by linarith) (by linarith)
    have hb'b : b' < W₀.b := (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨lo', hlo'm, hfst'⟩ := exists_stage_of_le hT hvf (by linarith)
      ((min_le_right _ _).trans (by linarith)) hv
    have heq : ∀ j : H.StageInterval lo₀ last, EqOn (W₀.f j ∘ lRegularizedCurve W₀.S W₀.D T x₀ Zx)
        (α ⟨j.val, hlo₀.trans j.property.1, j.property.2.trans le_rfl⟩)
        (Icc (H.regularizedStageStart T W₀.a j.val) (H.regularizedStageEnd T W₀.b j.val)) := by
      rw [ha₀]
      exact heq₀
    refine pieceData_of_window hfst hlo₀ le_rfl W₀ _ (fun t ht => hgeo₀ t (hsubJ ht)) heq hxy
      ha₀.le hx (fun h => h) hb'y hb'b.le (by linarith) hb'b
      (ObservedHistory.stageIndex_le_of_mem_stageDomain_of_le W₀.lower hlo'm (by nlinarith))
      le_rfl (ObservedHistory.stageIndex_le_of_mem_stageDomain_of_le hlo'm hT (by nlinarith)) hfst'
      (by simpa using hT) hlo'm
  · obtain ⟨lo, hi, hlo, hhi, W, hsW, -, γ, hγ, heqW⟩ := hgeo.2.2.1 s ⟨hs0, hs.2.trans_lt hv₂⟩
    refine ⟨Ioo W.a W.b, isOpen_Ioo, hsW, fun x y hxy hU hI => ?_⟩
    have hxv : x ≤ v := (hI (left_mem_Icc.2 hxy.le)).2
    have hyv : y ≤ v := (hI (right_mem_Icc.2 hxy.le)).2
    have hxa : W.a < x := (hU (left_mem_Icc.2 hxy.le)).1
    have hyb : y < W.b := (hU (right_mem_Icc.2 hxy.le)).2
    set a' := (W.a + x) / 2 with ha'
    set b' := min ((y + W.b) / 2) (y + ε) with hb'
    have hb'y : y < b' := lt_min (by linarith) (by linarith)
    have hb'b : b' < W.b := (min_le_left _ _).trans_lt (by linarith)
    have ha'0 : 0 ≤ a' := by linarith [W.nonneg]
    obtain ⟨lo', hlo'm, hfst'⟩ := exists_stage_of_le hT hvf (by linarith [W.nonneg])
      ((min_le_right _ _).trans (by linarith)) hv
    have hmem : T - a' ^ 2 ∈ Icc (0 : ℝ) H.horizon :=
      ⟨by nlinarith, by nlinarith [sq_nonneg a']⟩
    have hhi'm := H.activeStage_mem ⟨_, hmem⟩
    refine pieceData_of_window hfst hlo hhi W γ hγ heqW hxy (by linarith) (by linarith)
      (fun _ => by linarith) hb'y hb'b.le (by linarith) hb'b
      (ObservedHistory.stageIndex_le_of_mem_stageDomain_of_le W.lower hlo'm (by nlinarith [W.nonneg]))
      (ObservedHistory.stageIndex_le_of_mem_stageDomain_of_le hhi'm W.upper (by nlinarith [W.nonneg]))
      (ObservedHistory.stageIndex_le_of_mem_stageDomain_of_le hlo'm hhi'm (by nlinarith [W.nonneg]))
      hfst' hhi'm hlo'm

private theorem mem_Ioo_of_mem_stageDomain {j : Fin (H.eventCount + 1)} {t : ℝ}
    (ht : t ∈ H.stageDomain j) (hne : t ∉ range H.time) (hh : t < H.horizon) :
    t ∈ Ioo (H.time j) (H.stageEndTime j) := by
  refine ⟨lt_of_le_of_ne (H.time_le_of_mem_stageDomain ht) fun h => hne ⟨j, h⟩, ?_⟩
  cases j using Fin.lastCases with
  | last => rw [stageEndTime_last]; exact hh
  | cast i =>
    simp only [stageDomain, Fin.lastCases_castSucc, mem_Ico] at ht
    rw [stageEndTime_castSucc]
    exact ht.2

theorem exists_lWindowChain {first last : Fin (H.eventCount + 1)} (hle : first ≤ last)
    {T v₂ : ℝ} {α : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier}
    (hgeo : H.IsHistoryLGeodesicOn hle T v₂ α) {p : (H.stage last).Carrier}
    {Z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p} (hZ : H.HasHistoryLInitialVector T α p Z)
    (hT : T ∈ H.stageDomain last) {v : ℝ} (hv : 0 < v) (hv₂ : v < v₂)
    {fst : Fin (H.eventCount + 1)} (hfst : first ≤ fst)
    (hvf : T - v ^ 2 ∈ Ioo (H.time fst) (H.stageEndTime fst)) {w : ℝ} (hw : 0 < w)
    (hwv : w < v) (hwF : T - w ^ 2 ∉ range H.time) :
    ∃ ch : H.LWindowChain T v (fun j : H.StageInterval fst last =>
      α ⟨j.val, hfst.trans j.property.1, j.property.2⟩), ∃ m, 0 < m ∧ m < ch.n ∧ ch.c m = w := by
  classical
  have hcov := exists_cover hle hgeo hZ hT hv hv₂ hfst hvf.1
  let O : ℝ → Set ℝ := fun s => if hs : s ∈ Icc 0 v then Classical.choose (hcov s hs) else univ
  have hO : ∀ s ∈ Icc 0 v, IsOpen (O s) ∧ s ∈ O s := fun s hs => by
    simp only [O, dite_eq_left hs]
    exact ⟨(Classical.choose_spec (hcov s hs)).1, (Classical.choose_spec (hcov s hs)).2.1⟩
  have hOP : ∀ s ∈ Icc 0 v, ∀ x y, x < y → Icc x y ⊆ O s → Icc x y ⊆ Icc 0 v →
      PieceData T v (fun j : H.StageInterval fst last =>
        α ⟨j.val, hfst.trans j.property.1, j.property.2⟩) x y := fun s hs => by
    simp only [O, dite_eq_left hs]
    exact (Classical.choose_spec (hcov s hs)).2.2
  have hwF' : w ∉ range (fun i => Real.sqrt (T - H.time i)) := by
    rintro ⟨i, hi⟩
    replace hi : Real.sqrt (T - H.time i) = w := hi
    apply hwF
    refine ⟨i, ?_⟩
    have hpos : 0 ≤ T - H.time i := by
      by_contra h
      rw [Real.sqrt_eq_zero'.2 (not_le.1 h).le] at hi
      linarith
    rw [← hi, Real.sq_sqrt hpos]
    ring
  obtain ⟨n, c, hc0, hcn, hlt, hcF, ⟨m, hm0, hmn, hcm⟩, hcI, hcO⟩ :=
    Topology.exists_partition_subordinate_of_isCompact_Icc hw hwv (Set.finite_range _) hwF' O hO
  have hpd : ∀ k, PieceData T v (fun j : H.StageInterval fst last =>
      α ⟨j.val, hfst.trans j.property.1, j.property.2⟩) (c (min k (n - 1)))
        (c (min k (n - 1) + 1)) := by
    intro k
    have hk : min k (n - 1) < n := (min_le_right _ _).trans_lt (by omega)
    obtain ⟨s, hs, hsub⟩ := hcO _ hk
    exact hOP s hs _ _ (hlt _ hk) hsub (Icc_subset_Icc (hcI _ hk.le).1 (hcI _ hk).2)
  choose lo hi hlo hhi W γ hγ hgeo' hpiece hxa hyb heq hstlo hsthi using hpd
  have hmin : ∀ k < n, min k (n - 1) = k := fun k hk => min_eq_left (by omega)
  have hTh : T ≤ H.horizon := (H.le_stageEndTime_of_mem_stageDomain hT).trans
    (H.stageEndTime_le_horizon last)
  have hvT : 0 ≤ T - v ^ 2 := (H.time_nonneg fst).trans hvf.1.le
  have hmemI : ∀ j ≤ n, T - c j ^ 2 ∈ Icc (0 : ℝ) H.horizon := fun j hj => by
    have h := hcI j hj
    constructor <;> nlinarith [h.1, h.2]
  let stg : ℕ → Fin (H.eventCount + 1) := fun j =>
    if j = 0 then last else if j = n then fst else
      if h : T - c j ^ 2 ∈ Icc (0 : ℝ) H.horizon then H.activeStage ⟨_, h⟩ else last
  have hstg : ∀ j (hj : 0 < j) (hjn : j < n), stg j = H.activeStage ⟨_, hmemI j hjn.le⟩ := by
    intro j hj hjn
    simp only [stg, ite_eq_right hj.ne', ite_eq_right hjn.ne, dite_eq_left (hmemI j hjn.le)]
  have hstgmem : ∀ j ≤ n, T - c j ^ 2 ∈ H.stageDomain (stg j) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp only [stg, ite_eq_left rfl, hc0]
      simpa using hT
    rcases eq_or_lt_of_le hj with rfl | hjn
    · simp only [stg, ite_eq_right hpos.ne', hcn]
      exact H.mem_stageDomain_of_mem_Ioo hvf
    · rw [hstg j hpos hjn]
      exact H.activeStage_mem _
  refine ⟨
    { n := n, c := c, c_zero := hc0, c_n := hcn, lt := hlt, lo := lo, hi := hi
      first_le := hlo, le_last := hhi, W := W, γ := γ, geodesic := ?_, piece := ?_
      eqOn := ?_, contMDiff := hγ, stage := stg, stage_zero := (by simp [stg])
      stage_n := ?_, mem_stageDomain := hstgmem, lo_le_stage := ?_, stage_le_hi := ?_
      node := ?_ },
    m, hm0, hmn, hcm⟩
  · intro k hk
    have h := hgeo' k
    rw [hmin k hk] at h
    exact h
  · intro k hk
    have h := hpiece k
    rw [hmin k hk] at h
    exact h
  · intro k _ j
    exact heq k j
  · show stg n = fst
    simp [stg, show n ≠ 0 by omega]
  · intro k hk
    have h := hstlo k
    rw [hmin k hk] at h
    exact h _ (hstgmem (k + 1) hk)
  · intro k hk
    have h := hsthi k
    rw [hmin k hk] at h
    exact h _ (hstgmem k hk.le)
  · intro k hk
    have hk' : k < n := by omega
    have hmono : ∀ i j, i < j → j ≤ n → c i < c j := by
      intro i j hij hjn
      induction j with
      | zero => omega
      | succ j ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
        · exact (ih h (by omega)).trans (hlt j (by omega))
        · exact hlt i (by omega)
    have hpos : 0 < c (k + 1) := hc0 ▸ hmono 0 (k + 1) (by omega) hk.le
    have hcv : c (k + 1) < v := hcn ▸ hmono (k + 1) n hk le_rfl
    have hT' : T - c (k + 1) ^ 2 < H.horizon := by nlinarith
    have hne : T - c (k + 1) ^ 2 ∉ range H.time := by
      rintro ⟨i, hi⟩
      apply hcF (k + 1) (by omega) hk
      refine ⟨i, ?_⟩
      change Real.sqrt (T - H.time i) = c (k + 1)
      rw [hi, show T - (T - c (k + 1) ^ 2) = c (k + 1) ^ 2 by ring, Real.sqrt_sq hpos.le]
    have hIoo := mem_Ioo_of_mem_stageDomain (hstgmem (k + 1) hk.le) hne hT'
    have p₁ := hpiece k
    have p₂ := hpiece (k + 1)
    have y₁ := hyb k
    have x₂ := hxa (k + 1)
    rw [hmin k hk'] at p₁ y₁
    rw [hmin (k + 1) hk] at p₂ x₂
    refine ⟨LWindowChain.mem_regularizedStage_Ioo' (W k).nonneg ⟨?_, y₁ hcv⟩ hIoo,
      LWindowChain.mem_regularizedStage_Ioo' (W (k + 1)).nonneg ⟨x₂ hpos, ?_⟩ hIoo⟩
    · exact (p₁ (left_mem_Icc.2 (hlt k hk').le)).1.trans_lt (hlt k hk')
    · exact (hlt (k + 1) hk).trans_le (p₂ (right_mem_Icc.2 (hlt (k + 1) hk).le)).2

section Minimizer

variable {first last fst : Fin (H.eventCount + 1)} {hle : first ≤ last} {T B v₂ v : ℝ}
  {β : (j : H.StageInterval first last) → ℝ → (H.stage j.val).Carrier}

private theorem truncate_facts (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B ≤ metricScalarAt (H.stageMetric j t) x)
    (hgeo : H.IsHistoryLGeodesicOn hle T v₂ β)
    (hac : ∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (β j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v₂ j.val))
    (hmin : H.regularizedExtendedAction first last T B 0 v₂ β =
      H.regularizedCost first last hle T B 0 v₂ (β ⟨last, hle, le_rfl⟩ 0)
        (β ⟨first, le_rfl, hle⟩ v₂))
    (hfin : H.regularizedExtendedAction first last T B 0 v₂ β ≠ ⊤) (hv : 0 < v) (hv₂ : v ≤ v₂)
    (hfst : first ≤ fst) (hfl : fst ≤ last) (hvk : T - v ^ 2 ∈ H.stageDomain fst) :
    (∀ j : H.StageInterval fst last, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (β ⟨j.val, hfst.trans j.property.1, j.property.2⟩)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) ∧
    H.regularizedExtendedAction fst last T B 0 v
        (fun j => β ⟨j.val, hfst.trans j.property.1, j.property.2⟩) =
      H.regularizedCost fst last hfl T B 0 v (β ⟨last, hle, le_rfl⟩ 0)
        (β ⟨fst, hfst, hfl⟩ v) := by
  refine ⟨fun j => ?_, (regularizedExtendedAction_truncate_eq_regularizedCost hle hfst hfl hv.le
    hv₂ hvk hfloor β hac (fun i hf hl => ?_) hmin hfin).1⟩
  · have hne : (H.regularizedActionValues first last hle T B 0 v₂ (β ⟨last, hle, le_rfl⟩ 0)
        (β ⟨first, le_rfl, hle⟩ v₂)).Nonempty := by
      by_contra h
      exact hfin (hmin.trans (H.regularizedCost_eq_top_of_no_competitor first last hle T B 0 v₂
        _ _ (not_nonempty_iff_eq_empty.1 h)))
    obtain ⟨A, -, -, hupper, hlower, -⟩ := hne
    apply Manifold.absolutelyContinuousOnInterval_mono (hac _)
    have hb := H.regularizedStage_bounds le_rfl hv.le hupper hvk j
    have hb₂ := H.regularizedStage_bounds le_rfl (hv.le.trans hv₂) hupper hlower
      ⟨j.val, hfst.trans j.property.1, j.property.2⟩
    rw [uIcc_of_le hb.2.1, uIcc_of_le hb₂.2.1]
    exact Icc_subset_Icc le_rfl (regularizedStageEnd_le_of_le hv.le hv₂ j.val)
  · obtain ⟨z, -, h1, h2⟩ := hgeo.2.1 i hf hl
    exact ⟨z, h1, h2⟩

theorem LWindowChain.historyLIndex_nonneg_of_minimizer
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B ≤ metricScalarAt (H.stageMetric j t) x)
    (hgeo : H.IsHistoryLGeodesicOn hle T v₂ β)
    (hac : ∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (β j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v₂ j.val))
    (hmin : H.regularizedExtendedAction first last T B 0 v₂ β =
      H.regularizedCost first last hle T B 0 v₂ (β ⟨last, hle, le_rfl⟩ 0)
        (β ⟨first, le_rfl, hle⟩ v₂))
    (hfin : H.regularizedExtendedAction first last T B 0 v₂ β ≠ ⊤) (hv : 0 < v) (hv₂ : v ≤ v₂)
    (hfst : first ≤ fst) (hfl : fst ≤ last) (hvk : T - v ^ 2 ∈ H.stageDomain fst)
    (ch : H.LWindowChain T v (fun j : H.StageInterval fst last =>
      β ⟨j.val, hfst.trans j.property.1, j.property.2⟩)) (V : ch.Field)
    (hV : ∀ k < ch.n, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel.tangent 8 (fun t => (Bundle.TotalSpace.mk'
      DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (E := (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel : (ch.W k).X → Type _)) (ch.γ k t) (V k t) :
        TangentBundle DifferentialGeometry.Topology.Manifold.Background.ThreeModel (ch.W k).X)))
    (hVg : ch.IsGlued V) (hV0 : V 0 0 = 0) (hVv : V (ch.n - 1) v = 0) :
    0 ≤ ch.historyLIndex V V := by
  obtain ⟨hac', hmin'⟩ := truncate_facts hfloor hgeo hac hmin hfin hv hv₂ hfst hfl hvk
  have hn : 0 < ch.n := Nat.pos_of_ne_zero fun h => by
    have := ch.c_n
    rw [h, ch.c_zero] at this
    linarith
  exact ch.historyLIndex_nonneg hn hfl hfloor hac' hmin' V hV hVg hV0 hVv

theorem LWindowChain.eqOn_zero_of_conjugate_of_minimizer
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B ≤ metricScalarAt (H.stageMetric j t) x)
    (hgeo : H.IsHistoryLGeodesicOn hle T v₂ β)
    (hac : ∀ j, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (β j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v₂ j.val))
    (hmin : H.regularizedExtendedAction first last T B 0 v₂ β =
      H.regularizedCost first last hle T B 0 v₂ (β ⟨last, hle, le_rfl⟩ 0)
        (β ⟨first, le_rfl, hle⟩ v₂))
    (hfin : H.regularizedExtendedAction first last T B 0 v₂ β ≠ ⊤) (hv : 0 < v) (hv₂ : v ≤ v₂)
    (hfst : first ≤ fst) (hfl : fst ≤ last) (hvk : T - v ^ 2 ∈ H.stageDomain fst)
    (ch : H.LWindowChain T v (fun j : H.StageInterval fst last =>
      β ⟨j.val, hfst.trans j.property.1, j.property.2⟩)) {k₀ : ℕ} (hk₀ : k₀ + 1 < ch.n)
    (J : ch.Field)
    (hJs : ∀ k ≤ k₀, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel.tangent ∞ (fun t => (Bundle.TotalSpace.mk'
      DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (E := (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel : (ch.W k).X → Type _)) (ch.γ k t) (J k t) :
        TangentBundle DifferentialGeometry.Topology.Manifold.Background.ThreeModel (ch.W k).X)))
    (hJj : ∀ k ≤ k₀, ∃ a b, a < ch.c k ∧ ch.c (k + 1) < b ∧
      IsLRegularizedJacobi (ch.W k).S T (ch.γ k) (J k) (Ioo a b))
    (hJg : ∀ k (hk : k + 1 < ch.n), k + 1 ≤ k₀ →
      ch.GluedAt J hk ∧ ch.GluedAt (ch.covDerivField J) hk)
    (hJ0 : J 0 0 = 0) (hJ1 : J k₀ (ch.c (k₀ + 1)) = 0) :
    ∀ k ≤ k₀, ∀ s ∈ Icc (ch.c k) (ch.c (k + 1)), J k s = 0 := by
  obtain ⟨hac', hmin'⟩ := truncate_facts hfloor hgeo hac hmin hfin hv hv₂ hfst hfl hvk
  exact ch.eqOn_zero_of_conjugate hfl hfloor hac' hmin' hk₀ J hJs hJj hJg hJ0 hJ1

end Minimizer

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end WindowChainSource

section DefsSource

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman

universe u

variable {H : ObservedHistory.{u}}

structure LFamilyChain (H : ObservedHistory.{u}) {first last fst : Fin (H.eventCount + 1)}
    (hle : first ≤ last) (hfst : first ≤ fst) (T w v : ℝ) (p : (H.stage last).Carrier)
    (Z₀ : H.historyLExpDomain hle T w p) extends
    H.LWindowChain T v (fun j : H.StageInterval fst last =>
      H.historyLCurve hle T w p Z₀ ⟨j.val, hfst.trans j.property.1, j.property.2⟩) where
  V : ℕ → Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
  K : ℕ → Set ℝ
  β : (k : ℕ) → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace × ℝ → (W k).X
  isOpen_V : ∀ k, IsOpen (V k)
  mem_V : ∀ k, Z₀.1 ∈ V k
  V_sub : ∀ k, ∀ Z ∈ V k, (Z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) ∈ H.historyLExpDomain hle T w p
  isOpen_K : ∀ k, IsOpen (K k)
  piece_K : ∀ k < n, Icc (c k) (c (k + 1)) ⊆ K k
  K_W : ∀ k, K k ∩ Ioi 0 ⊆ Ioo (W k).a (W k).b
  smooth : ∀ k, ContMDiffOn (𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (β k) (V k ×ˢ K k)
  family : ∀ k, ∀ Z ∈ V k, IsLRegularizedGeodesicOn (W k).S (W k).D T (fun r => β k (Z, r)) (K k)
  curve : ∀ k, ∀ s ∈ K k, β k (Z₀.1, s) = γ k s
  rep : ∀ k, ∀ Z (hZ : Z ∈ V k) (j : H.StageInterval (lo k) (hi k)),
    ∀ r ∈ K k ∩ Ioo (H.regularizedStageStart T (W k).a j.val)
      (H.regularizedStageEnd T (W k).b j.val),
      H.historyLCurve hle T w p ⟨Z, V_sub k Z hZ⟩
        ⟨j.val, hfst.trans ((first_le k).trans j.property.1), j.property.2.trans (le_last k)⟩ r =
        (W k).f j (β k (Z, r))
  base : ∃ (x : (W 0).X) (L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), Function.Injective L ∧
    ∀ Z ∈ V 0, ∀ s ∈ K 0, s ∈ lRegularizedDomain (W 0).S (W 0).D T x (L Z) ∧
      β 0 (Z, s) = lRegularizedCurve (W 0).S (W 0).D T x (L Z) s

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end DefsSource

section LCurveFamilyAgreementSource

open DifferentialGeometry.RicciFlow.Perelman

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (mem_regularizedStage_Ioo)

universe u

variable {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {T w : ℝ} {p : (H.stage last).Carrier}

theorem historyLCurve_eq_of_family (Z₀ : H.historyLExpDomain hle T w p)
    {lo hi : Fin (H.eventCount + 1)} (hlo : first ≤ lo) (hhi : hi ≤ last) (W : H.LWindow lo hi T)
    {K : Set ℝ} (hK : IsOpen K) {β : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace × ℝ → W.X}
    (hβc : ∀ r ∈ K, ContinuousAt (fun s => β (Z₀.1, s)) r)
    (hrep : ∀ j : H.StageInterval lo hi, ∀ r ∈ K ∩ Ioo (H.regularizedStageStart T W.a j.val)
      (H.regularizedStageEnd T W.b j.val),
      H.historyLCurve hle T w p Z₀ ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ r =
        W.f j (β (Z₀.1, r)))
    (j : H.StageInterval lo hi) {r : ℝ} (hrK : r ∈ K) (hrW : r ∈ Ioo W.a W.b) (hrw : r < w)
    (hr : r ∈ Icc (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val)) :
    H.historyLCurve hle T w p Z₀ ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ r =
      W.f j (β (Z₀.1, r)) := by
  have ht : T - r ^ 2 ∈ Icc (H.time j.val) (H.stageEndTime j.val) := W.mem_Icc_of_mem_piece j hr
  have hr0 : 0 < r := W.nonneg.trans_lt hrW.1
  obtain ⟨lo'', hi'', hlo'', hhi'', W'', hrW'', -, γ'', hγ'', heq''⟩ :=
    (isHistoryLGeodesicOn_historyLCurve Z₀).2.2.1 r ⟨hr0, hrw⟩
  have hj'' := LWindow.mem_range_of_mem_clock_Icc W'' hrW'' ht
  have hQ : ∀ s ∈ Ioo W''.a W''.b, T - s ^ 2 ∈ Icc (H.time j.val) (H.stageEndTime j.val) →
      H.historyLCurve hle T w p Z₀ ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ s =
        W''.f ⟨j.val, hj''⟩ (γ'' s) := fun s hs hts =>
    (heq'' ⟨j.val, hj''⟩ (mem_regularizedStage_Icc W''.nonneg ⟨hs.1.le, hs.2.le⟩ hts)).symm
  have key : ∀ (l : Filter ℝ) [l.NeBot], l ≤ 𝓝 r →
      (∀ᶠ s in l, T - s ^ 2 ∈ Ioo (H.time j.val) (H.stageEndTime j.val)) →
      H.historyLCurve hle T w p Z₀ ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ r =
        W.f j (β (Z₀.1, r)) := by
    intro l _ hl hstage
    have hc1 : Tendsto (fun s => W.f j (β (Z₀.1, s))) l (𝓝 (W.f j (β (Z₀.1, r)))) :=
      (((W.localDiffeomorph j).contMDiff.continuous.continuousAt.comp
        (hβc r hrK)).tendsto).mono_left hl
    have hc2 : Tendsto (fun s => W''.f ⟨j.val, hj''⟩ (γ'' s)) l
        (𝓝 (W''.f ⟨j.val, hj''⟩ (γ'' r))) :=
      (((W''.localDiffeomorph _).contMDiff.continuous.continuousAt.comp
        (hγ'' r hrW'').2.1.continuousAt).tendsto).mono_left hl
    have hev : (fun s => W''.f ⟨j.val, hj''⟩ (γ'' s)) =ᶠ[l] fun s => W.f j (β (Z₀.1, s)) := by
      filter_upwards [hl (isOpen_Ioo.mem_nhds hrW''), hl (isOpen_Ioo.mem_nhds hrW),
        hl (hK.mem_nhds hrK), hstage] with s h1 h2 h3 h4
      rw [← hQ s h1 ⟨h4.1.le, h4.2.le⟩]
      exact hrep j s ⟨h3, mem_regularizedStage_Ioo W.nonneg h2 h4⟩
    rw [hQ r hrW'' ht]
    exact tendsto_nhds_unique (hc2.congr' hev) hc1
  have hcont : Continuous fun s : ℝ => T - s ^ 2 := by fun_prop
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · refine key (𝓝[<] r) nhdsWithin_le_nhds ?_
    filter_upwards [nhdsWithin_le_nhds (hcont.continuousAt.eventually_lt continuousAt_const hlt),
      Ioo_mem_nhdsLT hr0] with s h1 h2
    refine ⟨?_, h1⟩
    have : s ^ 2 < r ^ 2 := pow_lt_pow_left₀ h2.2 h2.1.le two_ne_zero
    linarith [ht.1]
  · have hlt : H.time j.val < T - r ^ 2 := by
      rw [heq]
      rcases j with ⟨j, h1, h2⟩
      cases j using Fin.lastCases with
      | last =>
        exfalso
        have hup := (H.le_stageEndTime_of_mem_stageDomain W.upper).trans
          (H.stageEndTime_le_horizon hi)
        have h2' : W.a ^ 2 < r ^ 2 := pow_lt_pow_left₀ hrW.1 W.nonneg two_ne_zero
        simp only [stageEndTime_last] at heq
        linarith
      | cast i =>
        simp only [stageEndTime_castSucc]
        exact H.time_strictMono i.castSucc_lt_succ
    refine key (𝓝[>] r) nhdsWithin_le_nhds ?_
    filter_upwards [nhdsWithin_le_nhds (continuousAt_const.eventually_lt hcont.continuousAt hlt),
      Ioo_mem_nhdsGT (show r < r + 1 by linarith)] with s h1 h2
    refine ⟨?_, ?_⟩
    · linarith
    · have : r ^ 2 < s ^ 2 := pow_lt_pow_left₀ h2.1 hr0.le two_ne_zero
      linarith

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end LCurveFamilyAgreementSource

