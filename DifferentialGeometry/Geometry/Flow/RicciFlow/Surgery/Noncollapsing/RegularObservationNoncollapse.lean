module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.SlabCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.GeneralCanonicalProduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapsingPresentation.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.FiniteObservationContinuation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.MarkedContinuation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.SurgeryEventControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordSplicingPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry

public section

set_option autoImplicit false

noncomputable section

open Set Manifold
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem regularCanonical_of_leaves
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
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
        ∀ hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount),
        (∀ (y : (H.stage (Fin.last H.eventCount)).Carrier) (t : ℝ),
          t ∈ Ioo (H.time (Fin.last H.eventCount)) s → qcan < G.flow.scalar t y →
          |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤
            Ctime * G.flow.scalar t y ^ 2) ∧
        G.GradientBoundBefore Cgrad qcan s ∧
        (∀ (x : (H.stage (Fin.last H.eventCount)).Carrier) (t : ℝ),
          t ∈ Ioo (H.time (Fin.last H.eventCount)) s → qcan < G.flow.scalar t x →
          τmin ≤ G.flow.scalar t x * (t - H.time (Fin.last H.eventCount)) →
          ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 x t, W.capTubeHasNeckChart ε) ∧
        G.SpatiallyCanonicalBefore ε C1s C2s qcan s ∧
        ∀ t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s,
          H.TerminalNoncollapsedBefore hend G hG κ ε t₀ := by
  obtain ⟨εbar, hεbar, hcont⟩ := hcont
  obtain ⟨εs, hεs, hspat⟩ := hspat
  refine ⟨min εbar εs, lt_min hεbar hεs, ?_⟩
  intro B ε Λ hB hε hε' hεbar' hΛ
  obtain ⟨phi, δP, ρP, εP, hphi, hδP, hρP, hεP, hP⟩ := hpinch B hB
  obtain ⟨C1, C2, τmin, Ctime, Cgrad, hC1, hC2, hτ, hF⟩ :=
    hcont B ε hB hε hε' (hεbar'.trans (min_le_left _ _))
  obtain ⟨C1s, C2s, Cs, hC1s, hC2s, hCs, hS⟩ :=
    hspat B ε hB hε hε' (hεbar'.trans (min_le_right _ _)) C1 C2 τmin Ctime Cgrad hC1 hC2 hτ
  obtain ⟨κ, hκ, hN⟩ :=
    hnon B ε C1 C2 C1s C2s τmin Ctime Cgrad phi hB hε hε' hC1 hC2 hC1s hC2s hτ hphi
  obtain ⟨q₄, -, hS₄⟩ := hS κ phi hκ hphi
  obtain ⟨qcan, δF, ρF, εF, DF, mF, hq₄c, hqcan, hδF, hρF, hεF, hDF, hstep⟩ :=
    hF C1s C2s Cs hC1s hC2s hCs κ phi hκ hphi q₄
  obtain ⟨qs, δS, ρS, εS, DS, mS, hqs, hqsC, hδS, hρS, hεS, -, hsp⟩ := hS₄ qcan hq₄c
  obtain ⟨δN, ρN, εN, DN, mN, hδN, hρN, hεN, -, hball⟩ := hN qcan qs hqcan hqs
  obtain ⟨a₀, ha₀, hfix⟩ := exists_pos_fixedHamiltonIveyRegion_for_identified_histories P₀ g₀
  have hΛinv : 0 < (2 * Λ)⁻¹ := inv_pos.mpr (by positivity)
  refine ⟨C1, C2, C1s, C2s, qs, τmin, min δP (min δF (min δS (min δN (2 * Λ)⁻¹))),
    min ρP (min ρF (min ρS ρN)), min εP (min εF (min εS εN)), max DF (max DS DN),
    max mF (max mS mN), Ctime, Cgrad, κ, a₀, hC1, hC2, hC1s, hC2s, hqcan.trans_le hqs, hτ,
    lt_min hδP (lt_min hδF (lt_min hδS (lt_min hδN hΛinv))),
    lt_min hρP (lt_min hρF (lt_min hρS hρN)), lt_min hεP (lt_min hεF (lt_min hεS hεN)),
    lt_max_of_lt_left hDF, hκ, ha₀, ?_⟩
  intro p₀ δbound ρbound hacc hD hm hδ hρ hΛp H hinit htime hhor hclass
  simp only [le_min_iff, max_le_iff] at hacc hD hm hδ hρ
  have hH : H.InCutoffClass (P₀ := P₀) g₀ B p₀ δbound ρbound := ⟨⟨hinit⟩, htime, hhor, hclass,
    CutoffParameters.recenterConstant_mul_le_half hΛ hΛp hδ.2.2.2.2⟩
  have hP' := hP p₀ δbound ρbound hacc.1 hδ.1 hρ.1 H hH
  have hpinched : H.EventSlabsPinched phi :=
    fun j => hP' j.castSucc (H.time j.succ) (H.toHistory.event j).incoming
      (H.isContinuationSlab_event hhor j)
  have hF' := hstep qs hqs hqsC p₀ δbound ρbound hacc.2.1 hD.1 hm.1 hδ.2.1 hρ.2.1 H hH hpinched
  have hS' := hsp p₀ δbound ρbound hacc.2.2.1 hD.2.1 hm.2.1 hδ.2.2.1 hρ.2.2.1 H hH hpinched
  have hN' := hball p₀ δbound ρbound hacc.2.2.2 hD.2.2 hm.2.2 hδ.2.2.2.1 hρ.2.2.2 H hH hpinched
  have hstage : ∀ k : Fin (H.eventCount + 1),
      H.EventSlabsCanonical ε C1 C2 qcan τmin k ∧ H.EventSlabsDerivative Ctime qcan k ∧
        H.EventSlabsGradient Cgrad qcan k ∧ H.EventSlabsSpatiallyCanonical ε C1s C2s qs k ∧
        H.NoncollapsedBefore κ ε (H.time k) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      refine ⟨fun j hj => (Fin.not_lt_zero _ hj).elim, fun j hj => (Fin.not_lt_zero _ hj).elim,
        fun j hj => (Fin.not_lt_zero _ hj).elim, fun j hj => (Fin.not_lt_zero _ hj).elim, ?_⟩
      rw [H.time_zero]
      exact H.noncollapsedBefore_zero κ ε
    | succ j ih =>
      obtain ⟨hcanP, hderP, hgradP, hspatP, hncP⟩ := ih
      have hcl := (H.toHistory.event j).incoming.canonicalBefore_end_of_continuation_spatial
        (fun t₀ => H.NoncollapsedBefore κ ε t₀)
        (fun t₀ ht₀ hc hd hg hs =>
          hN'.1 j hcanP hderP hgradP hspatP t₀ ⟨ht₀.1, ht₀.2.le⟩ hc hd hg hs)
        hncP
        (fun t₀ ht₀ hc hd hg hs hn =>
          have hF₀ := hF'.1 j hcanP hderP hgradP hspatP t₀ ht₀ hc hd hg hs hn
          (H.toHistory.event j).incoming.exists_boundsOn_spatiallyCanonicalOn hF₀
            (hS'.1 j hcanP hderP hgradP hspatP t₀ ht₀ hc hd hg hs hn hF₀))
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j' hj'
        rcases (Fin.castSucc_lt_succ_iff.mp hj').lt_or_eq with h | rfl
        · exact hcanP j' (Fin.castSucc_lt_castSucc_iff.mpr h)
        · exact hcl.1
      · intro j' hj'
        rcases (Fin.castSucc_lt_succ_iff.mp hj').lt_or_eq with h | rfl
        · exact hderP j' (Fin.castSucc_lt_castSucc_iff.mpr h)
        · exact hcl.2.1
      · intro j' hj'
        rcases (Fin.castSucc_lt_succ_iff.mp hj').lt_or_eq with h | rfl
        · exact hgradP j' (Fin.castSucc_lt_castSucc_iff.mpr h)
        · exact hcl.2.2.1
      · intro j' hj'
        rcases (Fin.castSucc_lt_succ_iff.mp hj').lt_or_eq with h | rfl
        · exact hspatP j' (Fin.castSucc_lt_castSucc_iff.mpr h)
        · exact hcl.2.2.2
      · exact hN'.1 j hcanP hderP hgradP hspatP (H.time j.succ)
          ⟨H.time_strictMono j.castSucc_lt_succ, le_rfl⟩ hcl.1 hcl.2.1 hcl.2.2.1 hcl.2.2.2
  obtain ⟨hcanL, hderL, hgradL, hspatL, hncL⟩ := hstage (Fin.last H.eventCount)
  refine ⟨fun j y t ht hR => hderL j (Fin.castSucc_lt_last j) y t ht (hqs.trans_lt hR),
    fun j => (H.toHistory.event j).incoming.gradientBoundBefore_of_threshold_le hqs
      (hgradL j (Fin.castSucc_lt_last j)),
    fun j => (H.toHistory.event j).incoming.canonicalBefore_of_threshold_le hqs
      (hcanL j (Fin.castSucc_lt_last j)),
    fun j => hspatL j (Fin.castSucc_lt_last j), (hfix H.toHistory hinit).1, hncL, ?_⟩
  intro s G hs hinitG
  have hG : H.IsContinuationSlab B (Fin.last H.eventCount) G := ⟨hs, hinitG⟩
  have hpinchG := hP' (Fin.last H.eventCount) s G hG
  have hcl := G.canonicalBefore_end_of_continuation_spatial
    (fun t₀ => H.TerminalNoncollapsedBefore htime G hinitG κ ε t₀)
    (fun t₀ ht₀ hc hd hg hsp =>
      hN'.2 s G hG hpinchG hcanL hderL hgradL hspatL t₀ ht₀ hc hd hg hsp)
    (H.terminalNoncollapsedBefore_start htime G hinitG κ ε)
    (fun t₀ ht₀ hc hd hg hsp hn =>
      have hF₀ := hF'.2 s G hG hpinchG hcanL hderL hgradL hspatL hncL t₀ ht₀ hc hd hg hsp hn
      G.exists_boundsOn_spatiallyCanonicalOn hF₀
        (hS'.2 s G hG hpinchG hcanL hderL hgradL hspatL hncL t₀ ht₀ hc hd hg hsp hn hF₀))
  refine ⟨fun y t ht hR => hcl.2.1 y t ht (hqs.trans_lt hR),
    G.gradientBoundBefore_of_threshold_le hqs hcl.2.2.1,
    fun y t ht hR hτ => hcl.1 y t ht (hqs.trans_lt hR) hτ, hcl.2.2.2, ?_⟩
  intro t₀ ht₀
  exact hN'.2 s G hG hpinchG hcanL hderL hgradL hspatL t₀ ht₀
    (G.canonicalBefore_mono ht₀.2.le hcl.1) (G.derivativeBoundBefore_mono ht₀.2.le hcl.2.1)
    (G.gradientBoundBefore_mono ht₀.2.le hcl.2.2.1)
    (G.spatiallyCanonicalBefore_mono ht₀.2.le hcl.2.2.2)

theorem exists_regular_observation_noncollapsed
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    ∃ εbar : ℝ, 0 < εbar ∧
    ∀ B ε Λ : ℝ, 0 < B → 0 < ε → ε < 1 / 11 → ε ≤ εbar → 0 < Λ →
    ∃ (δmax ρmax εcap Dcap : ℝ) (mcap : ℕ) (κ : ℝ),
      0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧ 0 < κ ∧
      ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant ≤ Λ →
      ∀ (H : RetainedCoreHistory.{u})
        (_ : InitialIdentification P₀ g₀ H.toHistory)
        (p : CutoffParameters)
        (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p),
        H.horizon < B → H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        H.NoncollapsedBefore κ ε H.horizon := by
  obtain ⟨εbar, hεbar, hcan⟩ := regularCanonical_of_leaves P₀ g₀
    (Pinching.pinchingThroughSurgery P₀ g₀)
    (general_noncollapsing_of_small_scale P₀ g₀ (general_small_scale_noncollapsing P₀ g₀))
    (CanonicalNeighborhood.canonical_neighborhood_continuation P₀ g₀) (CanonicalNeighborhood.spatial_canonical_continuation P₀ g₀)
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
        (hinit : G.flow.metric (H.time (Fin.last H.eventCount)) =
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
      exact (RetainedCoreHistory.noncollapsedBefore_iff_of_samePresentation
        hsame κ ε H.horizon).mp hncL
    obtain ⟨S, hS⟩ | ⟨s, G, hs, hG, hsing⟩ :=
      (H.stage (Fin.last H.eventCount)).exists_closedSlab_or_singular_incomingSlab_from_time
        (H.initialMetric (Fin.last H.eventCount)) (H.time_le_horizon.trans_lt hhor)
    · exact useIncoming B (S.restrictIncoming le_rfl S.lt le_rfl) le_rfl hS hhor
    · exact useIncoming s G hs hG (singular_time_gt_closed_end (H.finalSlab hlast) G
        (hG.trans (H.horizon_slab_initial_metric hlast).symm) hsing)
  · obtain ⟨_, _, _, _, _, hnc, _⟩ :=
      hcl p₀ δbound ρbound hacc hD hm hδb hρb hΛp H A hlast hhor hclass
    simpa only [hlast] using hnc

end DifferentialGeometry.RicciFlow.Surgery

end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set _root_.MeasureTheory
open scoped _root_.Manifold ContDiff ENNReal NNReal

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem joint_observation_step
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ) (hB : 0 < B)
    (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ)
    (hδcut : 0 < δcut) (hρcut : 0 < ρcut) (hεcut : 0 < εcut) (hDcut : 0 < Dcut) :
    ∃ (p₀ : CutoffParameters) (δbound ρbound v ε κR : ℝ),
      p₀.modelAccuracy ≤ εcut ∧ Dcut ≤ p₀.modelRadius ∧ mcut ≤ p₀.modelOrder ∧
      δbound ≤ δcut ∧ ρbound ≤ ρcut ∧ p₀.recenterConstant * δbound ≤ 1 / 2 ∧
      0 < δbound ∧ 0 < ρbound ∧ 0 < v ∧ 0 < ε ∧ ε < 1 / 11 ∧ 0 < κR ∧
      (∀ (H : RetainedCoreHistory.{u}) (_A : InitialIdentification P g H.toHistory)
        (p : CutoffParameters)
        (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p),
        H.horizon ≤ B → H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        H.NoncollapsedBefore κR ε H.horizon) ∧
      ∀ (H : RetainedCoreHistory.{u})
        (A : InitialIdentification P g H.toHistory) (p : CutoffParameters)
        (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p),
        H.horizon < B → H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound old →
        ∀ (s : ℝ) (G : (H.stage (Fin.last H.eventCount)).IncomingSlab
          (H.time (Fin.last H.eventCount)) s), s ≤ B →
          G.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount) → G.SingularEndpoint →
          ∃ (Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
            (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
              (H.time (Fin.last H.eventCount)) s)
            (hinit : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
              H.initialMetric (Fin.last H.eventCount))
            (A' : InitialIdentification P g (H.appendEvent E.incoming.lt E hinit).toHistory)
            (q : CutoffParameters)
            (new : GeometricCutoffRecord (H.appendEvent E.incoming.lt E hinit).toHistory
              (Fin.last H.eventCount) q)
            (records : ∀ i : Fin (H.appendEvent E.incoming.lt E hinit).eventCount,
              GeometricCutoffRecord (H.appendEvent E.incoming.lt E hinit).toHistory i
                (p.spliceAfter q H.horizon)),
            E.incoming = G ∧ H.horizon < s ∧ A.IsPrefixOf A' ∧
            (q.fixed = p₀.fixed ∧ q.modelRadius = p₀.modelRadius ∧
              q.modelOrder = p₀.modelOrder ∧ q.modelAccuracy = p₀.modelAccuracy ∧
              q.recenterConstant = p₀.recenterConstant) ∧
            q.delta s ≤ δbound ∧ q.neckRadius s ≤ ρbound ∧
            (∀ b, (new.static b).hasCanonicalWindow) ∧
            (H.appendEvent E.incoming.lt E hinit).IsCanonicalCutoffRecordFamily
              p₀ δbound ρbound records ∧
            (∀ i : Fin H.eventCount,
              HEq (records i.castSucc).nominalRadius (old i).nominalRadius ∧
              HEq (records i.castSucc).delta (old i).delta ∧
              HEq (records i.castSucc).order (old i).order ∧
              HEq (records i.castSucc).neck (old i).neck ∧
              HEq (records i.castSucc).static (old i).static) ∧
            HEq (records (Fin.last H.eventCount)).nominalRadius new.nominalRadius ∧
            HEq (records (Fin.last H.eventCount)).delta new.delta ∧
            HEq (records (Fin.last H.eventCount)).order new.order ∧
            HEq (records (Fin.last H.eventCount)).neck new.neck ∧
            HEq (records (Fin.last H.eventCount)).static new.static ∧
            E.transition.boundaryFrameReversing ∧
            E.toMetricCutCapEvent.poincareStandardDiscarded ∧
            ∃ F : Set E.incoming.terminalRegularOpen, IsCompact F ∧
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric univ +
                ENNReal.ofReal ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen
                E.terminal.metric F := by
  obtain ⟨εcanbar, hεcanbar, hcn⟩ := general_strong_canonical P g
  obtain ⟨εregbar, hεregbar, hregular⟩ := DifferentialGeometry.RicciFlow.Surgery.exists_regular_observation_noncollapsed P g
  let εbar : ℝ := min εcanbar εregbar
  have hεbar : 0 < εbar := lt_min hεcanbar hεregbar
  obtain ⟨Λ, hΛ, hstepB⟩ := Contract.uniform_debit_surgery_step P g B εbar hB hεbar
  obtain ⟨_, _, _, _, q₀, _, δ₀, ρ₀, ε₀, D₀, m₀, Ctime, _, _, _, -, -, -, -, hq₀, -, hδ₀, hρ₀,
    hε₀, _, -, -, hcl₀⟩ := hcn B (min (1 / 22) εbar) Λ hB (lt_min (by norm_num) hεbar)
      ((min_le_left _ _).trans_lt (by norm_num))
      ((min_le_right _ _).trans (min_le_left _ _)) hΛ
  obtain ⟨ε, hε, hε', hεbarε, hstepε⟩ := hstepB Ctime
  obtain ⟨C1, C2, C1s, C2s, q₁, τmin, δ₁, ρ₁, ε₁, D₁, m₁, _, Cgrad, κ, a₀, hC1, hC2, hC1s, hC2s,
    -, hτ, hδ₁, hρ₁, hε₁, -, hκ, ha₀, hcl₁⟩ := hcn B ε Λ hB hε hε'
      (hεbarε.trans (min_le_left _ _)) hΛ
  obtain ⟨δR, ρR, εR, DR, mR, κR, hδR, hρR, hεR, _, hκR, hNCR⟩ :=
    hregular (B + 1) ε Λ (by linarith only [hB]) hε hε'
      (hεbarε.trans (min_le_right _ _)) hΛ
  obtain ⟨p₀, δbound, ρbound, v, hacc, hD, hm, hδbound, hδle, hρbound, hρle, hΛle, hv, hnext⟩ :=
    hstepε C1 C2 C1s C2s (max q₀ q₁) τmin
      (min (min (min δ₀ δ₁) δR) (min δcut (2 * Λ)⁻¹))
      (min (min (min ρ₀ ρ₁) ρR) ρcut) (min (min (min ε₀ ε₁) εR) εcut)
      (max (max (max D₀ D₁) DR) Dcut) (max (max (max m₀ m₁) mR) mcut) Cgrad κ a₀
      hC1 hC2 hC1s hC2s (lt_max_of_lt_left hq₀) hτ
      (lt_min (lt_min (lt_min hδ₀ hδ₁) hδR) (lt_min hδcut (by positivity)))
      (lt_min (lt_min (lt_min hρ₀ hρ₁) hρR) hρcut)
      (lt_min (lt_min (lt_min hε₀ hε₁) hεR) hεcut) (lt_max_of_lt_right hDcut) hκ ha₀
  obtain ⟨hacc, haccRequest⟩ := le_min_iff.mp hacc
  obtain ⟨hD, hDRequest⟩ := max_le_iff.mp hD
  obtain ⟨hm, hmRequest⟩ := max_le_iff.mp hm
  obtain ⟨hδle, hδRequest⟩ := le_min_iff.mp hδle
  obtain ⟨hρle, hρRequest⟩ := le_min_iff.mp hρle
  obtain ⟨hδRequest, hδΛ⟩ := le_min_iff.mp hδRequest
  have hrec : p₀.recenterConstant * δbound ≤ 1 / 2 := by
    have hprod : δbound * (2 * Λ) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 2 * Λ)).mp (by simpa only [one_div] using hδΛ)
    have hle := mul_le_mul_of_nonneg_right hΛle hδbound.le
    nlinarith only [hprod, hle]
  obtain ⟨hacc, haccR⟩ := le_min_iff.mp hacc
  obtain ⟨hD, hDR⟩ := max_le_iff.mp hD
  obtain ⟨hm, hmR⟩ := max_le_iff.mp hm
  obtain ⟨hδle, hδRle⟩ := le_min_iff.mp hδle
  obtain ⟨hρle, hρRle⟩ := le_min_iff.mp hρle
  rw [le_min_iff] at hacc hδle hρle
  rw [max_le_iff] at hD hm
  have hnoncollapse : ∀ (H : RetainedCoreHistory.{u})
      (A : InitialIdentification P g H.toHistory) (p : CutoffParameters)
      (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p),
      H.horizon ≤ B → H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      H.NoncollapsedBefore κR ε H.horizon := by
    intro H A p records hHB hfamily
    exact hNCR p₀ δbound ρbound haccR hDR hmR hδRle hρRle hΛle
      H A p records (by linarith only [hHB]) hfamily
  refine ⟨p₀, δbound, ρbound, v, ε, κR, haccRequest, hDRequest, hmRequest,
    hδRequest, hρRequest, hrec, hδbound, hρbound, hv, hε, hε', hκR,
    hnoncollapse, ?_⟩
  intro H A p old hhor hold s G hs hinit hsing
  let J := H.prefixAt (Fin.last H.eventCount)
  let initial : InitialIdentification P g J.toHistory := A.ofStageZero rfl HEq.rfl
  have hJhor : J.horizon < B := H.time_le_horizon.trans_lt hhor
  have hInv : J.hasCanonicalCutoffRecords p₀ δbound ρbound :=
    (J.hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily p₀ δbound ρbound).mpr
      ⟨p, H.prefixRecords (Fin.last H.eventCount) old,
        H.isCanonicalCutoffRecordFamily_prefixAt (Fin.last H.eventCount) hold⟩
  obtain ⟨hderiv, -, -, -, -, -, hslab₀⟩ :=
    hcl₀ p₀ δbound ρbound hacc.1 hD.1 hm.1 hδle.1 hρle.1 hΛle J initial rfl hJhor hInv
  obtain ⟨-, hgrad, hcan, hspat, hpinch, hnc, hslab₁⟩ :=
    hcl₁ p₀ δbound ρbound hacc.2 hD.2 hm.2 hδle.2 hρle.2 hΛle J initial rfl hJhor hInv
  obtain ⟨hderivG, -⟩ := hslab₀ s G hs hinit hsing
  obtain ⟨-, hgradG, hcanG, hspatG, hncG⟩ := hslab₁ s G hs hinit hsing
  obtain ⟨Q, E, hinitE, _, hEG, hInvK, -, -, -, -, -, -, hbfr, hctrl, hdebit⟩ :=
    hnext J initial rfl hJhor hInv
      (fun j y t ht hR => hderiv j y t ht ((le_max_left _ _).trans_lt hR))
      (fun j => (J.toHistory.event j).incoming.gradientBoundBefore_of_threshold_le
        (le_max_right _ _) (hgrad j))
      (fun j => (J.toHistory.event j).incoming.canonicalBefore_of_threshold_le
        (le_max_right _ _) (hcan j))
      (fun j => (J.toHistory.event j).incoming.spatiallyCanonicalBefore_of_threshold_le
        (le_max_right _ _) (hspat j))
      hpinch hnc s G hs hinit hsing
      (fun y t ht hR => hderivG y t ht ((le_max_left _ _).trans_lt hR))
      (G.gradientBoundBefore_of_threshold_le (le_max_right _ _) hgradG)
      (fun y t ht hR hτ => hcanG y t ht ((le_max_right _ _).trans_lt hR) hτ)
      (G.spatiallyCanonicalBefore_of_threshold_le (le_max_right _ _) hspatG) hncG
  change (H.appendEvent E.incoming.lt E hinitE).hasCanonicalCutoffRecords
    p₀ δbound ρbound at hInvK
  obtain ⟨q, hqf, hqD, hqm, hqε, hqc, fine, hwin, hδ, hρ⟩ := hInvK
  let new : GeometricCutoffRecord (H.appendEvent E.incoming.lt E hinitE).toHistory
      (Fin.last H.eventCount) q := fine (Fin.last H.eventCount)
  have hwinNew : ∀ b, (new.static b).hasCanonicalWindow := hwin (Fin.last H.eventCount)
  have htime : (H.appendEvent E.incoming.lt E hinitE).time
      (Fin.last H.eventCount).succ = s := H.appendEvent_time_last E.incoming.lt E hinitE
  have hδnew : q.delta s ≤ δbound := by
    have h : q.delta ((H.appendEvent E.incoming.lt E hinitE).time
        (Fin.last H.eventCount).succ) ≤ δbound := hδ (Fin.last H.eventCount)
    rw [htime] at h
    exact h
  have hρnew : q.neckRadius s ≤ ρbound := by
    have h : q.neckRadius ((H.appendEvent E.incoming.lt E hinitE).time
        (Fin.last H.eventCount).succ) ≤ ρbound := hρ (Fin.last H.eventCount)
    rw [htime] at h
    exact h
  have hsingE : E.incoming.SingularEndpoint := hEG.symm ▸ hsing
  have hfuture : H.horizon < s := singular_event_after_horizon H E hinitE hsingE
  obtain ⟨A', hA⟩ := marked_singular_event_extension H A E hinitE hsingE
  obtain ⟨records, hfamily, hOld, hNewNominal, hNewDelta, hNewOrder, hNewNeck, hNewStatic⟩ :=
    H.exists_isCanonicalCutoffRecordFamily_appendEvent_spliceAfter E.incoming.lt E hinitE
      hfuture old hold new ⟨hqf, hqD, hqm, hqε, hqc⟩ hwinNew hδnew hρnew
  exact ⟨Q, E, hinitE, A', q, new, records, hEG, hfuture, hA, ⟨hqf, hqD, hqm, hqε, hqc⟩,
    hδnew, hρnew, hwinNew, hfamily, hOld, hNewNominal, hNewDelta, hNewOrder, hNewNeck,
    hNewStatic, hbfr, hctrl, hdebit⟩

theorem exists_noncollapsed_geometric_observation_with_quality
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ) (hB : 0 < B)
    (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ)
    (hδcut : 0 < δcut) (hρcut : 0 < ρcut) (hεcut : 0 < εcut) (hDcut : 0 < Dcut) :
    ∃ (p₀ : CutoffParameters) (δbound ρbound ε κ v : ℝ),
      p₀.modelAccuracy ≤ εcut ∧ Dcut ≤ p₀.modelRadius ∧ mcut ≤ p₀.modelOrder ∧
      δbound ≤ δcut ∧ ρbound ≤ ρcut ∧ p₀.recenterConstant * δbound ≤ 1 / 2 ∧
      0 < δbound ∧ 0 < ρbound ∧ 0 < ε ∧ ε < 1 / 11 ∧ 0 < κ ∧ 0 < v ∧
      ∃ (K : RetainedCoreHistory.{u}) (A : InitialIdentification P g K.toHistory)
        (p : CutoffParameters)
        (records : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i p),
        K.horizon = B ∧ (InitialIdentification.atZero P g).IsPrefixOf A ∧
        HistoryEventControl K ∧ K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records ∧
        K.NoncollapsedBefore κ ε B ∧
        ∀ i : Fin K.eventCount,
          ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
                (K.coreEvent i).outputMetric univ +
              ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
              (K.coreEvent i).terminal.metric F := by
  classical
  obtain ⟨p₀, δbound, ρbound, v, ε, κ, hacc, hD, hm, hδRequest, hρRequest, hrec,
    hδ, hρ, hv, hε, hε', hκ, hnc, step⟩ :=
    joint_observation_step P g B hB δcut ρcut εcut Dcut mcut hδcut hρcut hεcut hDcut
  obtain ⟨a, ha, hfixed, hlower⟩ :=
    exists_pos_inFixedHamiltonIveyRegion_and_scalar_lower_bound g
  refine ⟨p₀, δbound, ρbound, ε, κ, v, hacc, hD, hm, hδRequest, hρRequest, hrec,
    hδ, hρ, hε, hε', hκ, hv, ?_⟩
  let H₀ := RetainedCoreHistory.atZero P g
  let A₀ := InitialIdentification.atZero P g
  let S : Set (RetainedCoreHistory.{u}) := {K | K.horizon ≤ B ∧
    ∃ (A : InitialIdentification P g K.toHistory), A₀.IsPrefixOf A ∧
    ∃ (p : CutoffParameters)
      (records : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i p),
      HistoryEventControl K ∧ K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records ∧
      ∀ i : Fin K.eventCount,
        ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
              (K.coreEvent i).outputMetric univ +
            ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
            (K.coreEvent i).terminal.metric F}
  have hzero : H₀ ∈ S := by
    refine ⟨hB.le, A₀, InitialIdentification.IsPrefixOf.refl A₀, p₀,
      (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), ?_, (fun i => Fin.elim0 i)⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hprefix : ∀ K ∈ S, H₀.toHistory.IsPrefixOf K.toHistory := by
    rintro K ⟨_, A, hA, _⟩
    exact hA.1
  let budget : ℝ := Nat.card (ConnectedComponents (H₀.stage 0).Carrier) +
    2 * (Real.exp ((3 / a) * B) *
      (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H₀.stage 0).Carrier
        (H₀.initialMetric 0) univ).toReal / v)
  have hcount : ∀ K ∈ S, K.eventCount ≤ ⌈budget⌉₊ := by
    intro K hK
    obtain ⟨hKB, A, hA, p, records, _, _, hdebit⟩ := hK
    obtain ⟨hfixedK, hlowerK⟩ := A.fixedHamiltonIveyRegion_and_scalar_lower_bound hfixed hlower
    have hb := K.toHistory.eventCount_le_card_initial_add_volume_bound_of_fixedHamiltonIveyRegion
      records ha hfixedK hlowerK hv hKB hdebit
    rw [DifferentialGeometry.RicciFlow.Surgery.Topology.initial_card_add_volume_eq_of_isPrefixOf hA.1 v (3 / a) B] at hb
    exact_mod_cast hb.trans (Nat.le_ceil budget)
  have hproduce : ∀ K ∈ S, K.horizon < B →
      ∀ (s : ℝ) (G : (K.stage (Fin.last K.eventCount)).IncomingSlab
        (K.time (Fin.last K.eventCount)) s), s ≤ B →
        G.flow.metric (K.time (Fin.last K.eventCount)) =
          K.initialMetric (Fin.last K.eventCount) → G.SingularEndpoint →
        ∃ (Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
          (E : RetainedCoreEvent (K.stage (Fin.last K.eventCount)) Q
            (K.time (Fin.last K.eventCount)) s)
          (hi : E.incoming.flow.metric (K.time (Fin.last K.eventCount)) =
            K.initialMetric (Fin.last K.eventCount)),
          E.incoming = G ∧ K.appendEvent E.incoming.lt E hi ∈ S := by
    intro K hK hKB s G hs hG hsing
    obtain ⟨_, A, hA, p, records, hcontrol, hclass, hdebit⟩ := hK
    obtain ⟨Q, E, hi, A', q, _, records', hEG, _, hAA', _, _, _, _, hclass',
      _, _, _, _, _, _, hbfr, hdiscard, hdebitE⟩ :=
      step K A p records hKB hclass s G hs hG hsing
    have hcontrolE : SurgeryEventControl E := ⟨hEG.symm ▸ hsing, hbfr, hdiscard⟩
    refine ⟨Q, E, hi, hEG, hs, A', hA.trans hAA', p.spliceAfter q K.horizon, records',
      history_control_append K hcontrol E hi hcontrolE, hclass', ?_⟩
    exact K.appendEvent_compact_volume_debit E.incoming.lt E hi v hdebit hdebitE
  obtain ⟨J, hJ, heq | hclosed⟩ :=
    H₀.exists_closedSlab_extension_of_eventCount_bounded S hzero hprefix
      (fun K hK => hK.1) hcount hproduce
  · obtain ⟨hJB, A, hA, p, records, hcontrol, hclass, hdebit⟩ := hJ
    have hncJ := hnc J A p records hJB hclass
    rw [heq] at hncJ
    exact ⟨J, A, p, records, heq, hA, hcontrol, hclass, hncJ, hdebit⟩
  · obtain ⟨hJB, G, hG, _⟩ := hclosed
    obtain ⟨_, A, hA, p, records, hcontrol, hclass, hdebit⟩ := hJ
    obtain ⟨A', hAA'⟩ := marked_closed_extension J A hJB G hG
    let K := J.extendHorizon B hJB G hG
    let records' : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i p :=
      fun i => GeometricCutoffRecord.extendHorizon B hJB G hG (records i)
    have hclass' : K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records' := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hclass
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨K, A', p, records', rfl, hA.trans hAA',
      history_control_extend J hcontrol hJB G hG, hclass',
      hnc K A' p records' le_rfl hclass', hdebit⟩

theorem exists_noncollapsed_geometric_observation
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ) (hB : 0 < B) :
    ∃ (p₀ : CutoffParameters) (δbound ρbound ε κ v : ℝ),
      0 < δbound ∧ 0 < ρbound ∧ 0 < ε ∧ ε < 1 / 11 ∧ 0 < κ ∧ 0 < v ∧
      ∃ (K : RetainedCoreHistory.{u}) (A : InitialIdentification P g K.toHistory)
        (p : CutoffParameters)
        (records : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i p),
        K.horizon = B ∧ (InitialIdentification.atZero P g).IsPrefixOf A ∧
        HistoryEventControl K ∧ K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records ∧
        K.NoncollapsedBefore κ ε B ∧
        ∀ i : Fin K.eventCount,
          ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
                (K.coreEvent i).outputMetric univ +
              ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
              (K.coreEvent i).terminal.metric F := by
  obtain ⟨p₀, δbound, ρbound, ε, κ, v, _, _, _, _, _, _,
    hδ, hρ, hε, hε', hκ, hv, hK⟩ :=
    exists_noncollapsed_geometric_observation_with_quality P g B hB
      1 1 1 1 0 one_pos one_pos one_pos one_pos
  exact ⟨p₀, δbound, ρbound, ε, κ, v, hδ, hρ, hε, hε', hκ, hv, hK⟩

end DifferentialGeometry.RicciFlow.Surgery

end
