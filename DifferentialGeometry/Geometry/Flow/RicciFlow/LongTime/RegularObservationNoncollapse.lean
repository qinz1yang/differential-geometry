import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HistoryNoncollapsePrefix
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.SlabCompatibility
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.GeneralCanonicalProduction
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.CanonicalNeighborhood.UniformEstimates

set_option autoImplicit false

noncomputable section

open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem regularCanonical_of_leaves
    (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (hpinch : PinchingThroughSurgery P₀ g₀) (hnon : NoncollapsingThroughSurgery P₀ g₀)
    (hcont : CanonicalNeighborhoodContinuation P₀ g₀)
    (hspat : SpatialCanonicalContinuation P₀ g₀) :
  ∃ εbar : ℝ, 0 < εbar ∧
  ∀ (B ε Λ : ℝ), 0 < B → 0 < ε → ε < 1 / 11 → ε ≤ εbar → 0 < Λ →
  ∃ (C1 C2 C1s C2s qcan τmin δmax ρmax εcap Dcap : ℝ) (mcap : ℕ) (Ctime Cgrad : ℝ≥0)
    (κ a₀ : ℝ),
    1 ≤ C1 ∧ 1 ≤ C2 ∧ 1 ≤ C1s ∧ 1 ≤ C2s ∧ 0 < qcan ∧ 0 < τmin ∧ 0 < δmax ∧ 0 < ρmax ∧
    0 < εcap ∧ 0 < Dcap ∧ 0 < κ ∧ 0 < a₀ ∧
    ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
      p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
      δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant ≤ Λ →
    ∀ (H : RetainedCoreHistory.{u}), InitialIdentification P₀ g₀ H.toHistory →
      ∀ hend : H.time (Fin.last H.eventCount) = H.horizon, H.horizon < B →
      H.hasCanonicalCutoffRecords p₀ δbound ρbound →
      (∀ (j : Fin H.eventCount) (y : (H.stage j.castSucc).Carrier) (t : ℝ),
        t ∈ Ioo (H.time j.castSucc) (H.time j.succ) →
        qcan < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) ∧
      (∀ j : Fin H.eventCount,
        (H.toHistory.event j).incoming.GradientBoundBefore Cgrad qcan (H.time j.succ)) ∧
      (∀ j : Fin H.eventCount,
        (H.toHistory.event j).incoming.CanonicalBefore ε C1 C2 qcan τmin (H.time j.succ)) ∧
      (∀ j : Fin H.eventCount,
        (H.toHistory.event j).incoming.SpatiallyCanonicalBefore ε C1s C2s qcan
          (H.time j.succ)) ∧
      (∀ y, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) ∧
      H.NoncollapsedBefore κ ε (H.time (Fin.last H.eventCount)) ∧
      ∀ (s : ℝ)
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s),
        s ≤ B →
        ∀ hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount),
        (∀ (y : (H.stage (Fin.last H.eventCount)).Carrier) (t : ℝ),
          t ∈ Ioo (H.time (Fin.last H.eventCount)) s → qcan < G.flow.scalar t y →
          |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤
            Ctime * G.flow.scalar t y ^ 2) ∧
        G.GradientBoundBefore Cgrad qcan s ∧
        (∀ (x : (H.stage (Fin.last H.eventCount)).Carrier) (t : ℝ),
          t ∈ Ioo (H.time (Fin.last H.eventCount)) s → qcan < G.flow.scalar t x →
          τmin ≤ G.flow.scalar t x * (t - H.time (Fin.last H.eventCount)) →
          ∃ W : CanonicalWitness G.flow ε C1 C2 x t, W.capTubeHasNeckChart ε) ∧
        G.SpatiallyCanonicalBefore ε C1s C2s qcan s ∧
        ∀ t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s,
          H.TerminalNoncollapsedBefore hend G hG κ ε t₀ := by
  exact canonicalNeighborhoodsThroughSurgeryStrong_of_leaves_regular P₀ g₀ hpinch hnon hcont hspat

theorem exists_regular_observation_noncollapsed_C11RO
    (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    ∃ εbar : ℝ, 0 < εbar ∧
    ∀ B ε Λ : ℝ, 0 < B → 0 < ε → ε < 1 / 11 → ε ≤ εbar → 0 < Λ →
    ∃ (δmax ρmax εcap Dcap : ℝ) (mcap : ℕ) (κ : ℝ),
      0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧ 0 < κ ∧
      ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant ≤ Λ →
      ∀ (H : RetainedCoreHistory.{u}), InitialIdentification P₀ g₀ H.toHistory →
      ∀ (p : CutoffParameters)
        (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p),
        H.horizon < B → H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        H.NoncollapsedBefore κ ε H.horizon := by
  obtain ⟨εbar, hεbar, hcan⟩ :=
    canonicalNeighborhoodsThroughSurgeryStrong_of_leaves_regular P₀ g₀
      (pinchingThroughSurgery P₀ g₀)
      (general_noncollapsing_of_small_scale P₀ g₀ (general_small_scale_noncollapsing P₀ g₀))
      (canonical_neighborhood_continuation P₀ g₀) (spatial_canonical_continuation P₀ g₀)
  refine ⟨εbar, hεbar, ?_⟩
  intro B ε Λ hB hε hε' hεbar' hΛ
  obtain ⟨C1, C2, C1s, C2s, qcan, τmin, δmax, ρmax, εcap, Dcap, mcap,
    Ctime, Cgrad, κ, a₀, _, _, _, _, _, _, hδ, hρ, hεcap, hDcap, hκ, _, hcl⟩ :=
    hcan B ε Λ hB hε hε' hεbar' hΛ
  refine ⟨δmax, ρmax, εcap, Dcap, mcap, κ, hδ, hρ, hεcap, hDcap, hκ, ?_⟩
  intro p₀ δbound ρbound hacc hD hm hδb hρb hΛp H A p records hhor hfamily
  have hclass : H.hasCanonicalCutoffRecords p₀ δbound ρbound :=
    (H.hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily p₀ δbound ρbound).mpr
      ⟨p, records, hfamily⟩
  rcases H.time_le_horizon.lt_or_eq with hlast | hlast
  · let J := H.prefixAt (Fin.last H.eventCount)
    let initial : InitialIdentification P₀ g₀ J.toHistory := A.ofStageZero rfl HEq.rfl
    have hJclass : J.hasCanonicalCutoffRecords p₀ δbound ρbound :=
      (J.hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily p₀ δbound ρbound).mpr
        ⟨p, H.prefixRecords (Fin.last H.eventCount) records,
          H.isCanonicalCutoffRecordFamily_prefixAt (Fin.last H.eventCount) hfamily⟩
    obtain ⟨_, _, _, _, _, _, hterminal⟩ :=
      hcl p₀ δbound ρbound hacc hD hm hδb hρb hΛp J initial rfl
        (H.time_le_horizon.trans_lt hhor) hJclass
    have useIncoming (s : ℝ)
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
        (hs : s ≤ B)
        (hinit : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount))
        (hHs : H.horizon < s) : H.NoncollapsedBefore κ ε H.horizon := by
      obtain ⟨t₀, ht₀, ht₀s⟩ := exists_between hHs
      have hn := (hterminal s G hs hinit).2.2.2.2 t₀ ⟨hlast.trans ht₀, ht₀s⟩
      let S := G.closedPrefix H.horizon hlast hHs
      let L := H.extendHorizon H.horizon le_rfl S hinit
      have hncL : L.NoncollapsedBefore κ ε H.horizon := by
        exact hn H.horizon hlast hHs ht₀.le
      have hp : H.toHistory.IsPrefixOf L.toHistory :=
        closed_extension_preserves_prefix H le_rfl S hinit
      have hsame : L.toHistory.SamePresentation H.toHistory :=
        L.toHistory.restrict_self.symm.trans hp.presentation
      exact (RetainedCoreHistory.noncollapsedBefore_iff_of_samePresentation_C11RO hsame).mp hncL
    obtain ⟨S, hS⟩ | ⟨s, G, hs, hG, hsing⟩ :=
      (H.stage (Fin.last H.eventCount)).exists_closedSlab_or_singular_incomingSlab_from_time
        (H.initialMetric (Fin.last H.eventCount)) (H.time_le_horizon.trans_lt hhor)
    · exact useIncoming B (S.restrictIncoming le_rfl S.lt le_rfl) le_rfl hS hhor
    · exact useIncoming s G hs hG (singular_time_gt_closed_end (H.finalSlab hlast) G
        (hG.trans (H.final_initial hlast).symm) hsing)
  · obtain ⟨_, _, _, _, _, hnc, _⟩ :=
      hcl p₀ δbound ρbound hacc hD hm hδb hρb hΛp H A hlast hhor hclass
    simpa only [hlast] using hnc

end DifferentialGeometry.RicciFlow.Surgery

end
