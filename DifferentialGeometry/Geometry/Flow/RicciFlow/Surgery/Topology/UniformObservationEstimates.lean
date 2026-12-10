module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.UniformCapWindowSpatialCanonicalWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.UniformSpatialCrossingContinuation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Pinching.ThroughSurgery
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabNoncollapsePort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.UniversalCanonicalContinuation

public section

set_option autoImplicit false

noncomputable section

section UniversalSpatialCanonicalContinuation




open Set
open scoped Manifold NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_universal_spatialCanonicalContinuation :
  ∃ εbar : ℝ, 0 < εbar ∧
  ∀ ε : ℝ, 0 < ε → ε < 1 / 11 → ε ≤ εbar →
  ∀ (C1 C2 τmin : ℝ) (Ctime Cgrad : ℝ≥0), 1 ≤ C1 → 1 ≤ C2 → 0 < τmin →
  ∃ C1s C2s Cs : ℝ, 1 ≤ C1s ∧ 1 ≤ C2s ∧ 1 ≤ Cs ∧
  ∀ (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric),
  ∀ B : ℝ, 0 < B →
  ∀ (κ : ℝ) (phi : ℝ → ℝ), 0 < κ → DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi →
  ∃ q₄ : ℝ, 0 < q₄ ∧
  ∀ qcan : ℝ, q₄ ≤ qcan →
  ∃ (qs δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
    qcan ≤ qs ∧ qs ≤ Cs * qcan ∧ 0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
    ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
      p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
      δbound ≤ δmax → ρbound ≤ ρmax →
    ∀ (H : RetainedCoreHistory.{u}) (hH : H.InCutoffClass (P₀ := P₀) g₀ B p₀ δbound ρbound),
      H.EventSlabsPinched phi →
      (∀ j : Fin H.eventCount,
        H.EventSlabsCanonical ε C1 C2 qcan τmin j.castSucc →
        H.EventSlabsDerivative Ctime qcan j.castSucc →
        H.EventSlabsGradient Cgrad qcan j.castSucc →
        H.EventSlabsSpatiallyCanonical ε C1s C2s qs j.castSucc →
        ∀ t₀ : ℝ, t₀ ∈ Ico (H.time j.castSucc) (H.time j.succ) →
          (H.toHistory.event j).incoming.CanonicalBefore ε C1 C2 qcan τmin t₀ →
          (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t₀ →
          (H.toHistory.event j).incoming.GradientBoundBefore Cgrad qcan t₀ →
          (H.toHistory.event j).incoming.SpatiallyCanonicalBefore ε C1s C2s qs t₀ →
          H.NoncollapsedBefore κ ε t₀ →
          (∃ η : ℝ, 0 < η ∧
            (H.toHistory.event j).incoming.DerivativeBoundOn Ctime qcan t₀ η ∧
            (H.toHistory.event j).incoming.GradientBoundOn Cgrad qcan t₀ η ∧
            (H.toHistory.event j).incoming.CanonicalOn ε C1 C2 qcan τmin t₀ η) →
          ∃ η : ℝ, 0 < η ∧
            (H.toHistory.event j).incoming.SpatiallyCanonicalOn ε C1s C2s qs t₀ η) ∧
      ∀ (s : ℝ)
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
        (hG : H.IsContinuationSlab B (Fin.last H.eventCount) G),
        Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) phi →
        H.EventSlabsCanonical ε C1 C2 qcan τmin (Fin.last H.eventCount) →
        H.EventSlabsDerivative Ctime qcan (Fin.last H.eventCount) →
        H.EventSlabsGradient Cgrad qcan (Fin.last H.eventCount) →
        H.EventSlabsSpatiallyCanonical ε C1s C2s qs (Fin.last H.eventCount) →
        H.NoncollapsedBefore κ ε (H.time (Fin.last H.eventCount)) →
        ∀ t₀ : ℝ, t₀ ∈ Ico (H.time (Fin.last H.eventCount)) s →
          G.CanonicalBefore ε C1 C2 qcan τmin t₀ → G.DerivativeBoundBefore Ctime qcan t₀ →
          G.GradientBoundBefore Cgrad qcan t₀ →
          G.SpatiallyCanonicalBefore ε C1s C2s qs t₀ →
          H.TerminalNoncollapsedBefore hH.2.1 G hG.2 κ ε t₀ →
          (∃ η : ℝ, 0 < η ∧ G.DerivativeBoundOn Ctime qcan t₀ η ∧
            G.GradientBoundOn Cgrad qcan t₀ η ∧ G.CanonicalOn ε C1 C2 qcan τmin t₀ η) →
          ∃ η : ℝ, 0 < η ∧ G.SpatiallyCanonicalOn ε C1s C2s qs t₀ η := by
  obtain ⟨εbar, hεbar, -, hX⟩ := exists_uniform_spatialCrossingContinuation.{u}
  refine ⟨εbar, hεbar, ?_⟩
  intro ε hε hε' hεb C1 C2 τmin Ctime Cgrad hC1 hC2 hτ
  obtain ⟨Cx, -, hX⟩ := hX ε hε hε' hεb
  obtain ⟨Cw, -, hM5⟩ :=
    RetainedCoreHistory.exists_uniform_capWindowPoint_spatialCanonicalWitness.{u} hε hε'
  have hA1 : C1 ≤ max C1 (max Cw Cx) := le_max_left _ _
  have hA2 : C2 ≤ max C2 (max (max Cw (Cgrad : ℝ)) Cx) := le_max_left _ _
  have hB1 : Cw ≤ max C1 (max Cw Cx) := (le_max_left _ _).trans (le_max_right _ _)
  have hB2 : max Cw (Cgrad : ℝ) ≤ max C2 (max (max Cw (Cgrad : ℝ)) Cx) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hX1 : Cx ≤ max C1 (max Cw Cx) := (le_max_right _ _).trans (le_max_right _ _)
  have hX2 : Cx ≤ max C2 (max (max Cw (Cgrad : ℝ)) Cx) :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max C1 (max Cw Cx), max C2 (max (max Cw (Cgrad : ℝ)) Cx), 1, hC1.trans hA1,
    hC2.trans hA2, le_rfl, ?_⟩
  intro P₀ g₀ B hB κ phi hκ hphi
  have hX := hX P₀ g₀
  have hM5 := hM5 P₀ g₀
  obtain ⟨Dx, θcap, qx, mx, hDx, hθcap, hqx, hXq⟩ :=
    hX B hB C1 C2 τmin Ctime Cgrad hC1 hC2 hτ _ _ 1 (hC1.trans hA1) (hC2.trans hA2) le_rfl
      κ phi τmin hκ hphi hτ
  obtain ⟨Rcap, mw, hRcap, hM5q⟩ := hM5 Ctime Cgrad Dx θcap hDx hθcap
  refine ⟨qx, hqx, fun qcan hqcan => ?_⟩
  obtain ⟨δx, ρx, εx, hδx, hρx, hεx, hXs⟩ := hXq qcan hqcan
  obtain ⟨δw, ρw, εw, hδw, hρw, hεw, hM5s⟩ := hM5q qcan (hqx.trans_le hqcan)
  refine ⟨qcan, min δx δw, min ρx ρw, min εx εw, max Dx Rcap, max mx mw, le_rfl,
    (one_mul qcan).ge, lt_min hδx hδw, lt_min hρx hρw, lt_min hεx hεw, lt_max_of_lt_left hDx, ?_⟩
  intro p₀ δbound ρbound hacc hD hm hδ hρ H hH hpinch
  obtain ⟨p, records, hrec⟩ :=
    (H.hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily p₀ δbound ρbound).mp
      hH.2.2.2.1
  have hXH := hXs qcan le_rfl (one_mul qcan).ge p₀ δbound ρbound (hacc.trans (min_le_left _ _))
    ((le_max_left _ _).trans hD) ((le_max_left _ _).trans hm) (hδ.trans (min_le_left _ _))
    (hρ.trans (min_le_left _ _)) H hH p records hrec hpinch
  have hW := hM5s p₀ δbound ρbound (hacc.trans (min_le_right _ _)) ((le_max_right _ _).trans hD)
    ((le_max_right _ _).trans hm) (hδ.trans (min_le_right _ _)) (hρ.trans (min_le_right _ _))
    H hH.1 hH.2.2.2.2 p records hrec
  refine ⟨fun j hcanP hderP hgradP hspatP t₀ ht₀ hc hd hg hs hn hC3 => ?_,
    fun s G hG hpinchG hcanL hderL hgradL hspatL hncL t₀ ht₀ hc hd hg hsp hn hC3 => ?_⟩
  · obtain ⟨η₃, hη₃, hdOn, hgOn, hcOn⟩ := hC3
    obtain ⟨η, hη, hηη₃, -, hYoung⟩ :=
      hXH.1 j hcanP hderP hgradP hspatP t₀ ht₀ hc hd hg hs hn η₃ hη₃ hdOn hgOn hcOn
    refine ⟨η, hη, fun y t hat ht₀' htη hts hR => ?_⟩
    have htη₃ : t < t₀ + η₃ := htη.trans_le (by linarith)
    rcases le_or_gt τmin
        ((H.toHistory.event j).incoming.flow.scalar t y * (t - H.time j.castSucc)) with
      hold | hyoung
    · exact (H.toHistory.event j).incoming.exists_spatialCanonicalWitness_of_canonicalOn hA1 hA2
        le_rfl hcOn hat ht₀' htη₃ hts hR hold
    by_cases hcw : H.CapWindowPoint records j.castSucc y t Dx θcap
    · obtain ⟨W, hW'⟩ := hW j.castSucc (H.time j.succ) (H.toHistory.event j).incoming
        (H.event_initial j) hderP t hat hts
        ((H.toHistory.event j).incoming.derivativeBoundBefore_of_derivativeBoundOn hd hdOn
          htη₃.le hts.le) y hcw hR (hgOn y t hat ht₀' htη₃ hts hR)
      exact ⟨W.enlargeConstants hB1 hB2, hW'.enlarge_constants hB1 hB2⟩
    · obtain ⟨W, hW'⟩ := hYoung y t hat ht₀' htη hts hR hyoung hcw
      exact ⟨W.enlargeConstants hX1 hX2, hW'.enlarge_constants hX1 hX2⟩
  · obtain ⟨η₃, hη₃, hdOn, hgOn, hcOn⟩ := hC3
    obtain ⟨η, hη, hηη₃, -, hYoung⟩ :=
      hXH.2 s G hG hpinchG hcanL hderL hgradL hspatL hncL t₀ ht₀ hc hd hg hsp hn η₃ hη₃ hdOn hgOn
        hcOn
    refine ⟨η, hη, fun y t hat ht₀' htη hts hR => ?_⟩
    have htη₃ : t < t₀ + η₃ := htη.trans_le (by linarith)
    rcases le_or_gt τmin (G.flow.scalar t y * (t - H.time (Fin.last H.eventCount))) with
      hold | hyoung
    · exact G.exists_spatialCanonicalWitness_of_canonicalOn hA1 hA2 le_rfl hcOn hat ht₀' htη₃ hts
        hR hold
    by_cases hcw : H.CapWindowPoint records (Fin.last H.eventCount) y t Dx θcap
    · obtain ⟨W, hW'⟩ := hW (Fin.last H.eventCount) s G hG.2 hderL t hat hts
        (G.derivativeBoundBefore_of_derivativeBoundOn hd hdOn htη₃.le hts.le) y hcw hR
        (hgOn y t hat ht₀' htη₃ hts hR)
      exact ⟨W.enlargeConstants hB1 hB2, hW'.enlarge_constants hB1 hB2⟩
    · obtain ⟨W, hW'⟩ := hYoung y t hat ht₀' htη hts hR hyoung hcw
      exact ⟨W.enlargeConstants hX1 hX2, hW'.enlarge_constants hX1 hX2⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
end UniversalSpatialCanonicalContinuation

section UniformObservationEstimates


open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open scoped Manifold NNReal

namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem exists_uniform_observation_estimates :
    ∃ εbar : ℝ, 0 < εbar ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 / 11 → ε ≤ εbar →
    ∃ (C1 C2 C1s C2s Cs τmin : ℝ) (Ctime Cgrad : ℝ≥0),
      1 ≤ C1 ∧ 1 ≤ C2 ∧ 1 ≤ C1s ∧ 1 ≤ C2s ∧ 1 ≤ Cs ∧ 0 < τmin ∧
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B κ : ℝ), 0 < B → 0 < κ →
    ∃ (qcan qs δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
      0 < qcan ∧ qcan ≤ qs ∧ qs ≤ Cs * qcan ∧
      0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
    ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
      p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
      δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant * δbound ≤ 1 / 2 →
    ∀ (K : RetainedCoreHistory.{u}) (_ : InitialIdentification P g K.toHistory)
      (p : CutoffParameters)
      (records : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i p),
      K.horizon ≤ B → K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      K.NoncollapsedBefore κ ε K.horizon →
      (∀ j : Fin K.eventCount,
        (K.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan (K.time j.succ) ∧
        (K.toHistory.event j).incoming.GradientBoundBefore Cgrad qcan (K.time j.succ) ∧
        (K.toHistory.event j).incoming.CanonicalBefore ε C1 C2 qcan τmin (K.time j.succ) ∧
        (K.toHistory.event j).incoming.SpatiallyCanonicalBefore ε C1s C2s qs (K.time j.succ)) ∧
      ∀ hfinal : K.time (Fin.last K.eventCount) < K.horizon,
        let G := (K.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl
        G.DerivativeBoundBefore Ctime qcan K.horizon ∧
        G.GradientBoundBefore Cgrad qcan K.horizon ∧
        G.CanonicalBefore ε C1 C2 qcan τmin K.horizon ∧
        G.SpatiallyCanonicalBefore ε C1s C2s qs K.horizon := by
  obtain ⟨εt, hεt, hT⟩ := exists_universal_canonicalNeighborhoodContinuation.{u}
  obtain ⟨εs, hεs, hS⟩ := exists_universal_spatialCanonicalContinuation.{u}
  refine ⟨min εt εs, lt_min hεt hεs, ?_⟩
  intro ε hε hε11 hεbar
  obtain ⟨C1, C2, τmin, Ctime, Cgrad, hC1, hC2, hτ, hT⟩ :=
    hT ε hε hε11 (hεbar.trans (min_le_left _ _))
  obtain ⟨C1s, C2s, Cs, hC1s, hC2s, hCs, hS⟩ :=
    hS ε hε hε11 (hεbar.trans (min_le_right _ _)) C1 C2 τmin Ctime Cgrad hC1 hC2 hτ
  refine ⟨C1, C2, C1s, C2s, Cs, τmin, Ctime, Cgrad,
    hC1, hC2, hC1s, hC2s, hCs, hτ, ?_⟩
  intro P g B κ hB hκ
  have hB1 : 0 < B + 1 := by linarith
  obtain ⟨phi, δP, ρP, εP, hphi, hδP, hρP, hεP, hP⟩ :=
    Pinching.pinchingThroughSurgery P g (B + 1) hB1
  obtain ⟨q₄, _, hS⟩ := hS P g (B + 1) hB1 κ phi hκ hphi
  obtain ⟨qcan, δt, ρt, εt, Dt, mt, hq₄, hqcan, hδt, hρt, hεt, hDt, hT⟩ :=
    hT P g (B + 1) hB1 C1s C2s Cs hC1s hC2s hCs κ phi hκ hphi q₄
  obtain ⟨qs, δs, ρs, εs, Ds, ms, hqs, hqsC, hδs, hρs, hεs, _, hS⟩ := hS qcan hq₄
  refine ⟨qcan, qs, min δP (min δt δs), min ρP (min ρt ρs),
    min εP (min εt εs), max Dt Ds, max mt ms,
    hqcan, hqs, hqsC, lt_min hδP (lt_min hδt hδs),
    lt_min hρP (lt_min hρt hρs), lt_min hεP (lt_min hεt hεs),
    lt_max_of_lt_left hDt, ?_⟩
  intro p₀ δbound ρbound hacc hrad hord hδ hρ hrec K I p records hKB hfamily hnc
  simp only [le_min_iff, max_le_iff] at hacc hrad hord hδ hρ
  let J := K.prefixAt (Fin.last K.eventCount)
  have hfamilyJ : J.IsCanonicalCutoffRecordFamily p₀ δbound ρbound
      (K.prefixRecords (Fin.last K.eventCount) records) :=
    K.isCanonicalCutoffRecordFamily_prefixAt (Fin.last K.eventCount) hfamily
  have hInv : J.hasCanonicalCutoffRecords p₀ δbound ρbound :=
    (J.hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily
      p₀ δbound ρbound).mpr ⟨p, K.prefixRecords (Fin.last K.eventCount) records, hfamilyJ⟩
  have hJhor : J.horizon < B + 1 :=
    lt_of_le_of_lt (K.time_le_horizon.trans hKB) (by linarith)
  have hJ : J.InCutoffClass (P₀ := P) g (B + 1) p₀ δbound ρbound :=
    ⟨⟨I.ofStageZero rfl HEq.rfl⟩, rfl, hJhor, hInv, hrec⟩
  have hncJ : J.NoncollapsedBefore κ ε J.horizon :=
    K.noncollapsedBefore_prefixAt (Fin.last K.eventCount) hnc K.time_le_horizon
  have hncBefore (t : ℝ) (ht : t ≤ J.horizon) : J.NoncollapsedBefore κ ε t :=
    J.noncollapsedBefore_mono ht hncJ
  have hP' := hP p₀ δbound ρbound hacc.1 hδ.1 hρ.1 J hJ
  have hpinched : J.EventSlabsPinched phi :=
    fun j => hP' j.castSucc (J.time j.succ) (J.toHistory.event j).incoming
      (J.isContinuationSlab_event hJhor j)
  have hF := hT qs hqs hqsC p₀ δbound ρbound hacc.2.1 hrad.1 hord.1
    hδ.2.1 hρ.2.1 J hJ hpinched
  have hSp := hS p₀ δbound ρbound hacc.2.2 hrad.2 hord.2
    hδ.2.2 hρ.2.2 J hJ hpinched
  have hstage : ∀ k : Fin (J.eventCount + 1),
      J.EventSlabsCanonical ε C1 C2 qcan τmin k ∧ J.EventSlabsDerivative Ctime qcan k ∧
        J.EventSlabsGradient Cgrad qcan k ∧ J.EventSlabsSpatiallyCanonical ε C1s C2s qs k := by
    intro k
    induction k using Fin.induction with
    | zero =>
      exact ⟨fun j hj => (Fin.not_lt_zero _ hj).elim,
        fun j hj => (Fin.not_lt_zero _ hj).elim,
        fun j hj => (Fin.not_lt_zero _ hj).elim,
        fun j hj => (Fin.not_lt_zero _ hj).elim⟩
    | succ j ih =>
      obtain ⟨hcanP, hderP, hgradP, hspatP⟩ := ih
      have hcl := (J.toHistory.event j).incoming.canonicalBefore_end_of_continuation_spatial
        (fun t₀ => J.NoncollapsedBefore κ ε t₀)
        (fun t₀ ht₀ _ _ _ _ =>
          hncBefore t₀ (ht₀.2.le.trans (J.toHistory.time_le_horizon_at j.succ)))
        (hncBefore (J.time j.castSucc) (J.toHistory.time_le_horizon_at j.castSucc))
        (fun t₀ ht₀ hc hd hg hs hn =>
          have hF₀ := hF.1 j hcanP hderP hgradP hspatP t₀ ht₀ hc hd hg hs hn
          (J.toHistory.event j).incoming.exists_boundsOn_spatiallyCanonicalOn hF₀
            (hSp.1 j hcanP hderP hgradP hspatP t₀ ht₀ hc hd hg hs hn hF₀))
      refine ⟨?_, ?_, ?_, ?_⟩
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
  obtain ⟨hcanL, hderL, hgradL, hspatL⟩ := hstage (Fin.last J.eventCount)
  refine ⟨?_, ?_⟩
  · intro j
    exact ⟨hderL j (Fin.castSucc_lt_last j), hgradL j (Fin.castSucc_lt_last j),
      hcanL j (Fin.castSucc_lt_last j), hspatL j (Fin.castSucc_lt_last j)⟩
  · intro hfinal
    let G := (K.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl
    change G.DerivativeBoundBefore Ctime qcan K.horizon ∧
      G.GradientBoundBefore Cgrad qcan K.horizon ∧
      G.CanonicalBefore ε C1 C2 qcan τmin K.horizon ∧
      G.SpatiallyCanonicalBefore ε C1s C2s qs K.horizon
    have hG : J.IsContinuationSlab (B + 1) (Fin.last J.eventCount) G :=
      ⟨by linarith, K.horizon_slab_initial_metric hfinal⟩
    have hpinchedG := hP' (Fin.last J.eventCount) K.horizon G hG
    have hncFinal : J.TerminalNoncollapsedBefore rfl G hG.2 κ ε K.horizon :=
      K.terminalNoncollapsedBefore_finalSlab hfinal hnc
    have hncTerminal (t : ℝ) (ht : t ≤ K.horizon) :
        J.TerminalNoncollapsedBefore rfl G hG.2 κ ε t :=
      fun T hT hTs hTt => hncFinal T hT hTs (hTt.trans ht)
    have hcl := G.canonicalBefore_end_of_continuation_spatial
      (fun t₀ => J.TerminalNoncollapsedBefore rfl G hG.2 κ ε t₀)
      (fun t₀ ht₀ _ _ _ _ => hncTerminal t₀ ht₀.2.le)
      (hncTerminal (J.time (Fin.last J.eventCount)) K.time_le_horizon)
      (fun t₀ ht₀ hc hd hg hs hn =>
        have hF₀ := hF.2 K.horizon G hG hpinchedG hcanL hderL hgradL hspatL
          hncJ t₀ ht₀ hc hd hg hs hn
        G.exists_boundsOn_spatiallyCanonicalOn hF₀
          (hSp.2 K.horizon G hG hpinchedG hcanL hderL hgradL hspatL
            hncJ t₀ ht₀ hc hd hg hs hn hF₀))
    exact ⟨hcl.2.1, hcl.2.2.1, hcl.1, hcl.2.2.2⟩

end DifferentialGeometry.RicciFlow.Surgery
end UniformObservationEstimates

