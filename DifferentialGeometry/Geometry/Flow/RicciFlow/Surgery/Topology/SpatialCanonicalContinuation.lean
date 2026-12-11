module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Topology.Connected.IntervalContinuation

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace OrientedThreeStage.IncomingSlab

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.canonicalBefore_of_threshold_le {ε C1 C2 q q' τmin t₀ : ℝ} (hq : q ≤ q')
    (hG : G.CanonicalBefore ε C1 C2 q τmin t₀) : G.CanonicalBefore ε C1 C2 q' τmin t₀ :=
  fun y t ht hR hτ => hG y t ht (hq.trans_lt hR) hτ

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.derivativeBoundBefore_of_threshold_le {Ctime : ℝ≥0} {q q' t₀ : ℝ} (hq : q ≤ q')
    (hG : G.DerivativeBoundBefore Ctime q t₀) : G.DerivativeBoundBefore Ctime q' t₀ :=
  fun y t ht hR => hG y t ht (hq.trans_lt hR)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.gradientBoundBefore_of_threshold_le {Cgrad : ℝ≥0} {q q' t₀ : ℝ} (hq : q ≤ q')
    (hG : G.GradientBoundBefore Cgrad q t₀) : G.GradientBoundBefore Cgrad q' t₀ :=
  fun y t ht hR => hG y t ht (hq.trans_lt hR)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.spatiallyCanonicalBefore_of_threshold_le {ε C1 C2 q q' t₀ : ℝ} (hq : q ≤ q')
    (hG : G.SpatiallyCanonicalBefore ε C1 C2 q t₀) : G.SpatiallyCanonicalBefore ε C1 C2 q' t₀ :=
  fun y t ht hR => hG y t ht (hq.trans_lt hR)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.derivativeBoundOn_mono {Ctime : ℝ≥0} {qcan t₀ η₁ η₂ : ℝ} (h : η₁ ≤ η₂)
    (hG : G.DerivativeBoundOn Ctime qcan t₀ η₂) : G.DerivativeBoundOn Ctime qcan t₀ η₁ :=
  fun y t hat ht₀ htη hts hR => hG y t hat ht₀ (htη.trans_le (by linarith)) hts hR

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.gradientBoundOn_mono {Cgrad : ℝ≥0} {qcan t₀ η₁ η₂ : ℝ} (h : η₁ ≤ η₂)
    (hG : G.GradientBoundOn Cgrad qcan t₀ η₂) : G.GradientBoundOn Cgrad qcan t₀ η₁ :=
  fun y t hat ht₀ htη hts hR => hG y t hat ht₀ (htη.trans_le (by linarith)) hts hR

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.canonicalOn_mono {ε C1 C2 qcan τmin t₀ η₁ η₂ : ℝ} (h : η₁ ≤ η₂)
    (hG : G.CanonicalOn ε C1 C2 qcan τmin t₀ η₂) : G.CanonicalOn ε C1 C2 qcan τmin t₀ η₁ :=
  fun y t hat ht₀ htη hts hR hτ => hG y t hat ht₀ (htη.trans_le (by linarith)) hts hR hτ

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.spatiallyCanonicalOn_mono {ε C1 C2 qcan t₀ η₁ η₂ : ℝ} (h : η₁ ≤ η₂)
    (hG : G.SpatiallyCanonicalOn ε C1 C2 qcan t₀ η₂) :
    G.SpatiallyCanonicalOn ε C1 C2 qcan t₀ η₁ :=
  fun y t hat ht₀ htη hts hR => hG y t hat ht₀ (htη.trans_le (by linarith)) hts hR

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.exists_boundsOn_spatiallyCanonicalOn {ε C1 C2 C1s C2s qcan qs τmin t₀ : ℝ}
    {Ctime Cgrad : ℝ≥0}
    (h₁ : ∃ η : ℝ, 0 < η ∧ G.DerivativeBoundOn Ctime qcan t₀ η ∧
      G.GradientBoundOn Cgrad qcan t₀ η ∧ G.CanonicalOn ε C1 C2 qcan τmin t₀ η)
    (h₂ : ∃ η : ℝ, 0 < η ∧ G.SpatiallyCanonicalOn ε C1s C2s qs t₀ η) :
    ∃ η : ℝ, 0 < η ∧ G.DerivativeBoundOn Ctime qcan t₀ η ∧ G.GradientBoundOn Cgrad qcan t₀ η ∧
      G.CanonicalOn ε C1 C2 qcan τmin t₀ η ∧ G.SpatiallyCanonicalOn ε C1s C2s qs t₀ η := by
  obtain ⟨η₁, hη₁, hd, hg, hc⟩ := h₁
  obtain ⟨η₂, hη₂, hs⟩ := h₂
  exact ⟨min η₁ η₂, lt_min hη₁ hη₂, G.derivativeBoundOn_mono (min_le_left _ _) hd,
    G.gradientBoundOn_mono (min_le_left _ _) hg, G.canonicalOn_mono (min_le_left _ _) hc,
    G.spatiallyCanonicalOn_mono (min_le_right _ _) hs⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.canonicalBefore_end_of_continuation_spatial {ε C1 C2 C1s C2s qcan qs τmin : ℝ}
    {Ctime Cgrad : ℝ≥0} (N : ℝ → Prop)
    (hN : ∀ t₀ ∈ Ioo a s, G.CanonicalBefore ε C1 C2 qcan τmin t₀ →
      G.DerivativeBoundBefore Ctime qcan t₀ → G.GradientBoundBefore Cgrad qcan t₀ →
      G.SpatiallyCanonicalBefore ε C1s C2s qs t₀ → N t₀)
    (hNa : N a)
    (hcont : ∀ t₀ ∈ Ico a s, G.CanonicalBefore ε C1 C2 qcan τmin t₀ →
      G.DerivativeBoundBefore Ctime qcan t₀ → G.GradientBoundBefore Cgrad qcan t₀ →
      G.SpatiallyCanonicalBefore ε C1s C2s qs t₀ → N t₀ →
      ∃ η : ℝ, 0 < η ∧ G.DerivativeBoundOn Ctime qcan t₀ η ∧ G.GradientBoundOn Cgrad qcan t₀ η ∧
        G.CanonicalOn ε C1 C2 qcan τmin t₀ η ∧ G.SpatiallyCanonicalOn ε C1s C2s qs t₀ η) :
    G.CanonicalBefore ε C1 C2 qcan τmin s ∧ G.DerivativeBoundBefore Ctime qcan s ∧
      G.GradientBoundBefore Cgrad qcan s ∧ G.SpatiallyCanonicalBefore ε C1s C2s qs s := by
  let P : ℝ → Prop := fun t =>
    G.CanonicalBefore ε C1 C2 qcan τmin t ∧ G.DerivativeBoundBefore Ctime qcan t ∧
      G.GradientBoundBefore Cgrad qcan t ∧ G.SpatiallyCanonicalBefore ε C1s C2s qs t
  have hclosed : ∀ t ∈ Icc a s, (∀ u ∈ Ico a t, P u) → P t := by
    intro t _ hprev
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y v hv hR hτ
      obtain ⟨u, hvu, hut⟩ := exists_between hv.2
      exact (hprev u ⟨(hv.1.trans hvu).le, hut⟩).1 y v ⟨hv.1, hvu⟩ hR hτ
    · intro y v hv hR
      obtain ⟨u, hvu, hut⟩ := exists_between hv.2
      exact (hprev u ⟨(hv.1.trans hvu).le, hut⟩).2.1 y v ⟨hv.1, hvu⟩ hR
    · intro y v hv hR w
      obtain ⟨u, hvu, hut⟩ := exists_between hv.2
      exact (hprev u ⟨(hv.1.trans hvu).le, hut⟩).2.2.1 y v ⟨hv.1, hvu⟩ hR w
    · intro y v hv hR
      obtain ⟨u, hvu, hut⟩ := exists_between hv.2
      exact (hprev u ⟨(hv.1.trans hvu).le, hut⟩).2.2.2 y v ⟨hv.1, hvu⟩ hR
  have hlocal : ∀ t ∈ Ico a s, P t →
      ∃ ε > 0, ∀ u ∈ Icc t (min s (t + ε)), P u := by
    intro t ht hPt
    have hNt : N t := by
      rcases lt_or_eq_of_le ht.1 with hat | heq
      · exact hN t ⟨hat, ht.2⟩ hPt.1 hPt.2.1 hPt.2.2.1 hPt.2.2.2
      · rw [← heq]
        exact hNa
    obtain ⟨η, hη, hder, hgrad, hcan, hspat⟩ :=
      hcont t ht hPt.1 hPt.2.1 hPt.2.2.1 hPt.2.2.2 hNt
    refine ⟨η, hη, ?_⟩
    intro u hu
    have hltη : u ≤ t + η := hu.2.trans (min_le_right _ _)
    have hlts : u ≤ s := hu.2.trans (min_le_left _ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y v hv hR hτ
      rcases lt_or_ge v t with hvt | htv
      · exact hPt.1 y v ⟨hv.1, hvt⟩ hR hτ
      · exact hcan y v hv.1 htv (lt_of_lt_of_le hv.2 hltη)
          (lt_of_lt_of_le hv.2 hlts) hR hτ
    · intro y v hv hR
      rcases lt_or_ge v t with hvt | htv
      · exact hPt.2.1 y v ⟨hv.1, hvt⟩ hR
      · exact hder y v hv.1 htv (lt_of_lt_of_le hv.2 hltη)
          (lt_of_lt_of_le hv.2 hlts) hR
    · intro y v hv hR w
      rcases lt_or_ge v t with hvt | htv
      · exact hPt.2.2.1 y v ⟨hv.1, hvt⟩ hR w
      · exact hgrad y v hv.1 htv (lt_of_lt_of_le hv.2 hltη)
          (lt_of_lt_of_le hv.2 hlts) hR w
    · intro y v hv hR
      rcases lt_or_ge v t with hvt | htv
      · exact hPt.2.2.2 y v ⟨hv.1, hvt⟩ hR
      · exact hspat y v hv.1 htv (lt_of_lt_of_le hv.2 hltη)
          (lt_of_lt_of_le hv.2 hlts) hR
  exact DifferentialGeometry.Topology.continuation_on_Icc (P := P) G.lt.le hclosed hlocal

end OrientedThreeStage.IncomingSlab

def SpatialCanonicalContinuation (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) : Prop :=
  ∃ εbar : ℝ, 0 < εbar ∧
  ∀ (B ε : ℝ), 0 < B → 0 < ε → ε < 1 / 11 → ε ≤ εbar →
  ∀ (C1 C2 τmin : ℝ) (Ctime Cgrad : ℝ≥0), 1 ≤ C1 → 1 ≤ C2 → 0 < τmin →
  ∃ C1s C2s Cs : ℝ, 1 ≤ C1s ∧ 1 ≤ C2s ∧ 1 ≤ Cs ∧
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
          ∃ η : ℝ, 0 < η ∧ G.SpatiallyCanonicalOn ε C1s C2s qs t₀ η

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
