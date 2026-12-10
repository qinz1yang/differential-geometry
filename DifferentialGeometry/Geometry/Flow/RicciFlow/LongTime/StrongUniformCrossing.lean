module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongNeckFullLeafDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongNeckFullCrossing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongUniformCore
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StrongSpatialCrossingContinuationLeaf

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory (exists_spatial_crossing_bad_point le_static_scale_of_neckRadius_le metricScalarAt_extendAt_eq slab_metric_of_extendAt)

universe u

def StrongSpatialCrossingFullAt (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (ε Cx : ℝ) : Prop :=
  ∀ B : ℝ, 0 < B →
  ∀ (C1 C2 τmin : ℝ) (Ctime Cgrad : ℝ≥0), 1 ≤ C1 → 1 ≤ C2 → 0 < τmin →
  ∀ (C1s C2s Cs : ℝ), 1 ≤ C1s → 1 ≤ C2s → 1 ≤ Cs →
  ∀ (κ : ℝ) (phi : ℝ → ℝ) (θ : ℝ), 0 < κ → DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi → 0 < θ →
  ∃ (Dcap θcap q₀ : ℝ) (mcap : ℕ), 0 < Dcap ∧ θcap < 1 ∧ 0 < q₀ ∧
  ∀ qcan : ℝ, q₀ ≤ qcan →
  ∃ (δmax ρmax εcap : ℝ), 0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧
  ∀ qs : ℝ, qcan ≤ qs → qs ≤ Cs * qcan →
    ∀ (p₀ : Surgery.Topology.CutoffParameters) (δbound ρbound : ℝ),
      p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
      δbound ≤ δmax → ρbound ≤ ρmax →
    ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}) (hH : H.InCutoffClass (P₀ := P₀) g₀ B p₀ δbound ρbound)
      (p : Surgery.Topology.CutoffParameters) (records : ∀ i, Surgery.Topology.GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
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
          ∀ η₃ : ℝ, 0 < η₃ →
            (H.toHistory.event j).incoming.DerivativeBoundOn Ctime qcan t₀ η₃ →
            (H.toHistory.event j).incoming.GradientBoundOn Cgrad qcan t₀ η₃ →
            (H.toHistory.event j).incoming.CanonicalOn ε C1 C2 qcan τmin t₀ η₃ →
          ∃ η : ℝ, 0 < η ∧ η ≤ η₃ ∧ t₀ + η ≤ H.time j.succ ∧
            ∀ (y : (H.stage j.castSucc).Carrier) (t : ℝ),
            H.time j.castSucc < t → t₀ ≤ t → t < t₀ + η → t < H.time j.succ →
            qs < (H.toHistory.event j).incoming.flow.scalar t y →
            (H.toHistory.event j).incoming.flow.scalar t y * (t - H.time j.castSucc) < θ →
            ¬ H.CapWindowPoint records j.castSucc y t Dcap θcap →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
                ((H.toHistory.event j).incoming.flow.metric t) ε Cx Cx y,
              W.capTubeHasNeckChart ε ∧
                ((∃ n, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n) →
                  H.toHistory.HistoryStrongNeckFull j.castSucc
                    (H.toHistory.event j).incoming ε y t)) ∧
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
          ∀ η₃ : ℝ, 0 < η₃ → G.DerivativeBoundOn Ctime qcan t₀ η₃ →
            G.GradientBoundOn Cgrad qcan t₀ η₃ → G.CanonicalOn ε C1 C2 qcan τmin t₀ η₃ →
          ∃ η : ℝ, 0 < η ∧ η ≤ η₃ ∧ t₀ + η ≤ s ∧
            ∀ (y : (H.stage (Fin.last H.eventCount)).Carrier) (t : ℝ),
            H.time (Fin.last H.eventCount) < t → t₀ ≤ t → t < t₀ + η → t < s →
            qs < G.flow.scalar t y →
            G.flow.scalar t y * (t - H.time (Fin.last H.eventCount)) < θ →
            ¬ H.CapWindowPoint records (Fin.last H.eventCount) y t Dcap θcap →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (G.flow.metric t) ε Cx Cx y,
              W.capTubeHasNeckChart ε ∧
                ((∃ n, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n) →
                  H.toHistory.HistoryStrongNeckFull (Fin.last H.eventCount) G ε y t)

theorem exists_uniform_crossingFull :
    ∀ ε : ℝ, 0 < ε → ε ≤ εStrong.{u} →
    ∃ Cx : ℝ, 1 ≤ Cx ∧ ∀ (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric),
      StrongSpatialCrossingFullAt P₀ g₀ ε Cx := by
  intro ε hε hεbar
  have hε11 : ε < 1 / 11 := (hεbar.trans_lt fullNeckAccuracy_lt_one_hundredth).trans (by norm_num)
  have hX5 :=
    EventData.ObservedHistory.exists_eventually_strong_spatialCanonicalWitnessFull_of_isTracedRegion.{u}
  have hεcone : ε ≤ Surgery.Topology.coneAccuracy := hεbar.trans (min_le_left _ _)
  have hεW : ε ≤ EventData.ObservedHistory.crossingStrongEpsW.{u} :=
    hεbar.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεN : ε ≤ Surgery.Topology.crossingNeckAccuracy.{u} :=
    hεbar.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεWN : ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u} :=
    hεbar.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨C, hC1, hX5⟩ := hX5 ε hε hε11 hεW
  refine ⟨C, hC1, ?_⟩
  intro P₀ g₀ B hB C1 C2 τmin Ctime Cgrad hC1le hC2le hτle C1s C2s Cs hC1s hC2s hCs κ phi θ hκ hphi
    hθ
  by_contra hneg
  push Not at hneg
  choose qcan hqcan hneg using fun n : ℕ =>
    hneg ((n : ℝ) + 1) (1 - 1 / ((n : ℝ) + 2)) ((n : ℝ) + 1) (n + 2) (by positivity) (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith) (by positivity)
  have hq0 : ∀ n : ℕ, 0 < qcan n := fun n =>
    (by positivity : (0 : ℝ) < (n : ℝ) + 1).trans_le (hqcan n)
  have hpack : ∀ n : ℕ, ∃ (H : Surgery.Topology.RetainedCoreHistory.{u}) (s : ℝ)
      (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
      (p p₀ : Surgery.Topology.CutoffParameters) (records : ∀ i, Surgery.Topology.GeometricCutoffRecord H.toHistory i p)
      (δb ρb qs t₀ η t : ℝ) (y : (H.stage (Fin.last H.eventCount)).Carrier)
      (hH : H.InCutoffClass (P₀ := P₀) g₀ B p₀ δb ρb)
      (hG : H.IsContinuationSlab B (Fin.last H.eventCount) G),
      H.IsCanonicalCutoffRecordFamily p₀ δb ρb records ∧
      ((n : ℝ) + 1 ≤ qcan n ∧ qcan n ≤ qs ∧ qs ≤ Cs * qcan n) ∧
      (p₀.modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ (n : ℝ) + 1 ∧
        (n : ℝ) + 1 ≤ p₀.modelRadius ∧ n + 2 ≤ p₀.modelOrder ∧ δb ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ i b, ((n : ℝ) + 1) * qcan n ≤ ((records i).static b).neck.scale) ∧
      (H.EventSlabsPinched phi ∧
        Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) phi) ∧
      (H.EventSlabsCanonical ε C1 C2 (qcan n) τmin (Fin.last H.eventCount) ∧
        H.EventSlabsDerivative Ctime (qcan n) (Fin.last H.eventCount) ∧
        H.EventSlabsGradient Cgrad (qcan n) (Fin.last H.eventCount) ∧
        H.EventSlabsSpatiallyCanonical ε C1s C2s qs (Fin.last H.eventCount) ∧
        H.NoncollapsedBefore κ ε (H.time (Fin.last H.eventCount))) ∧
      (t₀ ∈ Ico (H.time (Fin.last H.eventCount)) s ∧
        G.CanonicalBefore ε C1 C2 (qcan n) τmin t₀ ∧
        G.DerivativeBoundBefore Ctime (qcan n) t₀ ∧
        G.GradientBoundBefore Cgrad (qcan n) t₀ ∧
        G.SpatiallyCanonicalBefore ε C1s C2s qs t₀ ∧
        H.TerminalNoncollapsedBefore hH.2.1 G hG.2 κ ε t₀) ∧
      (0 < η ∧ t₀ + η < s ∧ G.DerivativeBoundBefore (2 * Ctime) (2 * qcan n) (t₀ + η) ∧
        (∀ t' ∈ Icc t₀ (t₀ + η), ∀ x, G.flow.scalar t' x * η ≤ 1 / ((n : ℝ) + 1) ∧
          |G.flow.scalar t' x - G.flow.scalar t₀ x| ≤ qcan n / 4 ∧
          ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
            (G.flow.metric t').inner x v v ≤
              Real.exp 1 * (G.flow.metric t₀).inner x v v ∧
            (G.flow.metric t₀).inner x v v ≤
              Real.exp 1 * (G.flow.metric t').inner x v v) ∧
        ∀ i b, ((records i).static b).neck.scale * η ≤ 1 / ((n : ℝ) + 2)) ∧
      (H.time (Fin.last H.eventCount) < t ∧ t₀ ≤ t ∧ t < t₀ + η ∧ qcan n < G.flow.scalar t y ∧
        G.flow.scalar t y * (t - H.time (Fin.last H.eventCount)) < θ ∧
        ¬ H.CapWindowPoint records (Fin.last H.eventCount) y t ((n : ℝ) + 1)
          (1 - 1 / ((n : ℝ) + 2))) ∧
      ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (G.flow.metric t) ε C C y,
        W.capTubeHasNeckChart ε ∧ ((∃ n, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n) →
          H.toHistory.HistoryStrongNeckFull (Fin.last H.eventCount) G ε y t) := by
    intro n
    have hsq : (0 : ℝ) < 1 / (2 * (((n : ℝ) + 1) * qcan n)) :=
      div_pos one_pos (mul_pos two_pos (mul_pos (by positivity) (hq0 n)))
    obtain ⟨qs, hqs1, hqs2, p₀, δb, ρb, hacc, hrad, hord, hδb, hρb, H, hH, p, records, hrec,
        hpinch, hfail⟩ :=
      hneg n (1 / ((n : ℝ) + 1)) (Real.sqrt (1 / (2 * (((n : ℝ) + 1) * qcan n))))
        (1 / ((n : ℝ) + 1)) (by positivity) (Real.sqrt_pos.mpr hsq) (by positivity)
    have hqn : (n : ℝ) + 1 ≤ qcan n ∧ qcan n ≤ qs ∧ qs ≤ Cs * qcan n := ⟨hqcan n, hqs1, hqs2⟩
    have hparn : p₀.modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ (n : ℝ) + 1 ∧
        (n : ℝ) + 1 ≤ p₀.modelRadius ∧ n + 2 ≤ p₀.modelOrder ∧ δb ≤ 1 / ((n : ℝ) + 1) :=
      ⟨hacc, le_rfl, hrad, hord, hδb⟩
    rcases imp_iff_not_or.mp hfail with hev | hterm
    · push Not at hev
      obtain ⟨j, hcan, hder, hgrad, hspat, t₀, ht₀, hcb, hdb, hgb, hsb, hnc, η₃, hη₃, hdOn, hgOn,
        hcOn, hfail⟩ := hev
      obtain ⟨η, hη, hηs, hder2, hsl, ⟨S, -, hSle, hSη⟩, y, t, hat, ht₀t, htη, hts, hqR, hθ',
          hcwp, hcl⟩ :=
        Surgery.Topology.RetainedCoreHistory.exists_spatial_crossing_bad_point (H.prefixAt j.castSucc)
          (H.toHistory.event j).incoming (H.prefixRecords j.castSucc records)
          (fun y t => (H.toHistory.event j).incoming.flow.scalar t y * (t - H.time j.castSucc) < θ ∧
            ¬ H.CapWindowPoint records j.castSucc y t ((n : ℝ) + 1) (1 - 1 / ((n : ℝ) + 2)) ∧
            ∀ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((H.toHistory.event j).incoming.flow.metric t)
              ε C C y, W.capTubeHasNeckChart ε → (∃ n, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n) ∧
                ¬ H.toHistory.HistoryStrongNeckFull j.castSucc
                  (H.toHistory.event j).incoming ε y t)
          (ζ := 1 / ((n : ℝ) + 1)) (ζ' := qcan n / 4) (ς := 1 / ((n : ℝ) + 2)) (by positivity)
          (div_pos (hq0 n) (by norm_num)) (by positivity) hη₃ (hq0 n).le ht₀ hdb hdOn
          (fun η hη hηη₃ hηs => (hfail η hη hηη₃ hηs).imp fun y hy => hy.imp fun t ht =>
            ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1,
              ht.2.2.2.2.2.2.2⟩)
      exact ⟨H.prefixAt j.castSucc, H.time j.succ, (H.toHistory.event j).incoming, p, p₀,
        H.prefixRecords j.castSucc records, δb, ρb, qs, t₀, η, t, y,
        H.inCutoffClass_prefixAt hH j.castSucc,
        ⟨(H.isContinuationSlab_event hH.2.2.1 j).1, H.event_initial j⟩,
        H.isCanonicalCutoffRecordFamily_prefixAt j.castSucc hrec, hqn, hparn,
        fun i b => Surgery.Topology.RetainedCoreHistory.le_static_scale_of_neckRadius_le
          (H.isCanonicalCutoffRecordFamily_prefixAt j.castSucc hrec) hH.2.2.2.2
          (mul_pos (by positivity) (hq0 n)) hρb i b,
        ⟨H.eventSlabsPinched_prefixAt j.castSucc hpinch, hpinch j⟩,
        ⟨H.eventSlabsCanonical_prefixAt j.castSucc hcan,
          H.eventSlabsDerivative_prefixAt j.castSucc hder,
          H.eventSlabsGradient_prefixAt j.castSucc hgrad,
          H.eventSlabsSpatiallyCanonical_prefixAt j.castSucc hspat,
          H.noncollapsedBefore_prefixAt j.castSucc hnc ht₀.1⟩,
        ⟨ht₀, hcb, hdb, hgb, hsb, H.terminalNoncollapsedBefore_prefixAt j hnc⟩,
        ⟨hη, hηs, hder2, hsl, fun i b =>
          (mul_le_mul_of_nonneg_right (hSle i b) hη.le).trans hSη⟩,
        ⟨hat, ht₀t, htη, hqs1.trans_lt hqR, hθ',
          fun h' => hcwp (H.capWindowPoint_of_prefixAt j records h')⟩,
        fun ⟨W, hW, himp⟩ => (hcl W hW).2
          (H.historyStrongNeckFull_of_prefixAt j.castSucc (H.toHistory.event j).incoming
            (himp (hcl W hW).1))⟩
    · obtain ⟨s, G, hG, hpG, hcan, hder, hgrad, hspat, hncL, t₀, ht₀, hcb, hdb, hgb, hsb, hnc,
        η₃, hη₃, hdOn, hgOn, hcOn, hfail⟩ := hterm
      obtain ⟨η, hη, hηs, hder2, hsl, ⟨S, -, hSle, hSη⟩, y, t, hat, ht₀t, htη, hts, hqR, hθ',
          hcwp, hcl⟩ :=
        Surgery.Topology.RetainedCoreHistory.exists_spatial_crossing_bad_point H G records
          (fun y t => G.flow.scalar t y * (t - H.time (Fin.last H.eventCount)) < θ ∧
            ¬ H.CapWindowPoint records (Fin.last H.eventCount) y t ((n : ℝ) + 1)
              (1 - 1 / ((n : ℝ) + 2)) ∧
            ∀ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (G.flow.metric t) ε C C y,
              W.capTubeHasNeckChart ε → (∃ n, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n) ∧
                ¬ H.toHistory.HistoryStrongNeckFull (Fin.last H.eventCount) G ε y t)
          (ζ := 1 / ((n : ℝ) + 1)) (ζ' := qcan n / 4) (ς := 1 / ((n : ℝ) + 2)) (by positivity)
          (div_pos (hq0 n) (by norm_num)) (by positivity) hη₃ (hq0 n).le ht₀ hdb hdOn
          (fun η hη hηη₃ hηs => (hfail η hη hηη₃ hηs).imp fun y hy => hy.imp fun t ht =>
            ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1,
              ht.2.2.2.2.2.2.2⟩)
      exact ⟨H, s, G, p, p₀, records, δb, ρb, qs, t₀, η, t, y, hH, hG, hrec, hqn, hparn,
        fun i b => Surgery.Topology.RetainedCoreHistory.le_static_scale_of_neckRadius_le hrec hH.2.2.2.2
          (mul_pos (by positivity) (hq0 n)) hρb i b,
        ⟨hpinch, hpG⟩, ⟨hcan, hder, hgrad, hspat, hncL⟩, ⟨ht₀, hcb, hdb, hgb, hsb, hnc⟩,
        ⟨hη, hηs, hder2, hsl, fun i b =>
          (mul_le_mul_of_nonneg_right (hSle i b) hη.le).trans hSη⟩,
        ⟨hat, ht₀t, htη, hqs1.trans_lt hqR, hθ', hcwp⟩,
        fun ⟨W, hW, himp⟩ => (hcl W hW).2 (himp (hcl W hW).1)⟩
  choose H s G p p₀ records δb ρb qs t₀ η t y hH hG hrec hq hpar hscale hpinch hslabs hbefore
    hsliver hbad hclause using hpack
  have hts : ∀ n, t n < s n := fun n => (hbad n).2.2.1.trans (hsliver n).2.1
  have hRpos : ∀ n, 0 < (G n).flow.scalar (t n) (y n) := fun n =>
    (lt_of_lt_of_le (by positivity) (hq n).1).trans (hbad n).2.2.2.1
  have hR := Surgery.Topology.RetainedCoreHistory.tendsto_scalar_at_bad_point_atTop hq hbad
  have hRt := Surgery.Topology.RetainedCoreHistory.tendsto_scalar_mul_time_atTop_of_inCutoffClass (B := fun _ => B)
    hH G (fun n => (hG n).2) y (fun n => ⟨(hbad n).1.le, hts n⟩) hR
  have hgap : Tendsto (fun n => (G n).flow.scalar (t n) (y n) * (t n - t₀ n)) atTop (𝓝 0) := by
    have hup : ∀ n, (G n).flow.scalar (t n) (y n) * (t n - t₀ n) ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      have h1 := ((hsliver n).2.2.2.1 (t n) ⟨(hbad n).2.1, (hbad n).2.2.1.le⟩ (y n)).1
      have hgap : t n - t₀ n ≤ η n := by linarith [(hbad n).2.2.1]
      exact (mul_le_mul_of_nonneg_left hgap (hRpos n).le).trans h1
    have hlow : ∀ n, 0 ≤ (G n).flow.scalar (t n) (y n) * (t n - t₀ n) := fun n =>
      mul_nonneg (hRpos n).le (sub_nonneg.mpr (hbad n).2.1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat hlow hup
  let K : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun n =>
    (H n).extendAt (hH n).2.1 (G n) (hG n).2 (hbad n).1 (hts n)
  let τ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon := fun n =>
    (H n).extendAtTime (hH n).2.1 (G n) (hG n).2 (hbad n).1 (hts n)
  have hlast : ∀ n, (K n).toHistory.activeStage (τ n) = Fin.last (H n).eventCount := fun n =>
    (H n).activeStage_extendHorizon_eq_last ((hH n).2.1 ▸ (hbad n).1.le)
      ((G n).closedPrefix (t n) (hbad n).1 (hts n)) (hG n).2 _ (hbad n).1.le
  let ŷ : ∀ n, ((K n).toHistory.stageAt (τ n)).Carrier := fun n =>
    cast (congrArg (fun k => ((H n).stage k).Carrier) (hlast n).symm) (y n)
  have hŷ : ∀ n, HEq (ŷ n) (y n) := fun n => cast_heq _ _
  have htime : ∀ n, (K n).toHistory.time ((K n).toHistory.activeStage (τ n)) =
      (H n).time (Fin.last (H n).eventCount) := fun n => by rw [hlast n]; rfl
  have hlt : ∀ n, (K n).toHistory.time ((K n).toHistory.activeStage (τ n)) < (τ n : ℝ) :=
    fun n => by rw [htime n]; exact (hbad n).1
  have hscal : ∀ n, metricScalarAt ((K n).toHistory.stageMetric
      ((K n).toHistory.activeStage (τ n)) (τ n)) (ŷ n) = (G n).flow.scalar (t n) (y n) :=
    fun n => Surgery.Topology.RetainedCoreHistory.metricScalarAt_extendAt_eq (H n) (hH n).2.1 (G n) (hG n).2
      (hbad n).1 (hts n) (y n) (ŷ n) (hŷ n)
  have hdin := fun n => (H n).derivativeBound_inputs_extendAt (hH n).2.1 (G n) (hG n).2 (hbad n).1
    (hts n) (hq0 n).le (hslabs n).2.1
    ((G n).derivativeBoundBefore_mono (hbad n).2.2.1.le (hsliver n).2.2.1)
  obtain ⟨ψ, hψ, hdich⟩ := exists_strictMono_maximal_depth
    (fun σ T => EventData.ObservedHistory.DepthExtendable (fun n => (K n).toHistory) τ ŷ
      (fun n => (G n).flow.scalar (t n) (y n)) σ T)
    (fun _ _ _ hT' hle h => EventData.ObservedHistory.DepthExtendable.mono_depth h hRpos hT' hle)
    (fun _ _ _ hψ h => EventData.ObservedHistory.DepthExtendable.comp h hψ)
    (fun _ _ _ hσ h => EventData.ObservedHistory.DepthExtendable.congr h hσ) id
    (Surgery.Topology.RetainedCoreHistory.exists_subseq_depthExtendable_pos hε hεcone hκ hphi hCs hH hG hrec hq
      hpar hscale (fun _ => le_rfl) hpinch hslabs hbefore hsliver hbad hεN id strictMono_id ŷ hŷ)
  rcases hdich with hall | ⟨Tstar, hT, hall, hmax⟩
  · obtain ⟨σ, hσ, hall⟩ : ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ T : ℝ, 0 < T → EventData.ObservedHistory.DepthExtendable (fun n => (K n).toHistory) τ ŷ
          (fun n => (G n).flow.scalar (t n) (y n)) σ T :=
      ⟨ψ, hψ, hall⟩
    let Gs : ∀ m, (((K (σ m)).toHistory.stage
        ((K (σ m)).toHistory.activeStage (τ (σ m)))).IncomingSlab
          ((K (σ m)).toHistory.time ((K (σ m)).toHistory.activeStage (τ (σ m)))) (s (σ m))) :=
      fun m => cast (congrArg (fun k => (((K (σ m)).toHistory.stage k).IncomingSlab
        ((K (σ m)).toHistory.time k) (s (σ m)))) (hlast (σ m)).symm) (G (σ m))
    have hGs : ∀ m, HEq (Gs m) (G (σ m)) := fun m => cast_heq _ _
    obtain ⟨ψ₃, hψ₃, hev⟩ := hX5 (fun m => (K (σ m)).toHistory) (fun m => τ (σ m))
      (fun m => ŷ (σ m)) (fun m => (G (σ m)).flow.scalar (t (σ m)) (y (σ m)))
      (fun m => hRpos (σ m)) (fun m => hscal (σ m)) (hR.comp hσ.tendsto_atTop)
      (fun m => hlt (σ m)) (fun A T hA hT => hall T hT A hA) hκ hε
      (t₀ := fun m => t₀ (σ m)) (hgap.comp hσ.tendsto_atTop)
      (fun m v p r hv hr hb => (H (σ m)).volume_ge_extendAt_of_terminalNoncollapsedBefore
        (hH (σ m)).2.1 (G (σ m)) (hG (σ m)).2 (hbad (σ m)).1 (hts (σ m)) (hslabs (σ m)).2.2.2.2
        (hbefore (σ m)).2.2.2.2.2 v p r hv hr hb)
      hphi
      (fun m v _ x => (H (σ m)).curvatureOperatorLowerBoundAt_extendAt_of_pinched (hH (σ m)).2.1
        (G (σ m)) (hG (σ m)).2 (hbad (σ m)).1 (hts (σ m)) (hpinch (σ m)).1 (hpinch (σ m)).2 v x)
      (C1s := C1s) (C2s := C2s) (Cs := Cs) (Cq := 2) (Ctime := 2 * Ctime)
      (qs := fun m => qs (σ m)) (qcan := fun m => 2 * qcan (σ m))
      (fun m => (hq (σ m)).2.2.trans
        (mul_le_mul_of_nonneg_left (hbad (σ m)).2.2.2.1.le (by linarith)))
      (fun m => mul_le_mul_of_nonneg_left (hbad (σ m)).2.2.2.1.le (by norm_num))
      (fun m v hv hvk p hpq => (H (σ m)).exists_spatialCanonicalWitness_extendAt_of_before
        (hH (σ m)).2.1 (G (σ m)) (hG (σ m)).2 (hbad (σ m)).1 (hts (σ m)) (hslabs (σ m)).2.2.2.1
        (hbefore (σ m)).2.2.2.2.1 v hv hvk p hpq)
      (fun m v hv hvk p hpq =>
        (K (σ m)).abs_derivWithin_stageMetric_scalar_le_of_derivative_bounds_of_lt (t := τ (σ m))
          le_rfl (hdin (σ m)).1 (hdin (σ m)).2.1 (hdin (σ m)).2.2 v
          (hv.trans_le (hbad (σ m)).2.1) hvk p hpq)
      (fun m => s (σ m)) Gs (fun m => hts (σ m))
      (fun m => Surgery.Topology.RetainedCoreHistory.slab_metric_of_extendAt (H (σ m)) (hH (σ m)).2.1 (G (σ m))
        (hG (σ m)).2 (hbad (σ m)).1 (hts (σ m)) (Gs m) (hGs m))
    obtain ⟨i, Wt, hWt, hneck⟩ := hev.exists
    exact hclause (σ (ψ₃ i)) (Surgery.Topology.RetainedCoreHistory.strong_clause_full_of_extendAt
      (H (σ (ψ₃ i))) (hH (σ (ψ₃ i))).2.1 (G (σ (ψ₃ i))) (hG (σ (ψ₃ i))).2 (hbad (σ (ψ₃ i))).1
      (hts (σ (ψ₃ i))) (y (σ (ψ₃ i))) (ŷ (σ (ψ₃ i))) (hŷ (σ (ψ₃ i))) (Gs (ψ₃ i)) (hGs (ψ₃ i))
      Wt hWt hneck)
  · obtain ⟨σ, hσ, hall, hmax⟩ : ∃ σ : ℕ → ℕ, StrictMono σ ∧
        (∀ T : ℝ, 0 < T → T < Tstar → EventData.ObservedHistory.DepthExtendable (fun n => (K n).toHistory)
          τ ŷ (fun n => (G n).flow.scalar (t n) (y n)) σ T) ∧
        ∀ χ : ℕ → ℕ, StrictMono χ → ∀ T : ℝ, Tstar < T →
          ¬ EventData.ObservedHistory.DepthExtendable (fun n => (K n).toHistory) τ ŷ
            (fun n => (G n).flow.scalar (t n) (y n)) (σ ∘ χ) T :=
      ⟨ψ, hψ, hall, hmax⟩
    obtain ⟨ψ₂, hψ₂, M, hM, hanc⟩ :=
      Surgery.Topology.RetainedCoreHistory.exists_subseq_windowAnchorBound_of_depthExtendable hε hεcone hκ hphi hCs
        hH hG hrec hq hpar hscale hpinch hslabs hbefore hsliver hbad hεWN hσ hT ŷ hŷ hall
    refine hmax ψ₂ hψ₂ (Tstar + 1 / (32 * ((Ctime : ℝ) + 1) * (M + 1)))
      (lt_add_of_pos_right _ (by positivity)) ?_
    exact Surgery.Topology.depthExtendable_add_of_windowAnchorBound hphi (fun n => (hH n).1) (fun n => (hH n).2.1)
      (fun n => (hG n).2) hrec (fun n => (hq n).1) hpar hscale (fun _ => le_rfl) hpinch
      (fun n => (hslabs n).2.1) (fun n => (hbad n).1) hts
      (fun n => (G n).derivativeBoundBefore_mono (hbad n).2.2.1.le (hsliver n).2.2.1)
      (fun n => (hbad n).2.2.2.1) (fun n => (hbad n).2.2.2.2.2) hRt (hσ.comp hψ₂) hT hM ŷ hŷ
      (fun T hT0 hTT => EventData.ObservedHistory.DepthExtendable.comp (hall T hT0 hTT) hψ₂) hanc

end DifferentialGeometry.RicciFlow.LongTime

end

section StrongUniformClassSource

set_option autoImplicit false

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem strong_necks_full_uniform_of_window (ε : ℝ) (hε : 0 < ε)
    (hεS : ε ≤ εStrong.{u}) (D₀ θ₀ : ℝ) (hD₀ : 0 < D₀) (hθ₀ : θ₀ < 1) :
    ∃ Ccore : ℝ, 1 ≤ Ccore ∧ ∀ Cu : ℝ,
    (∀ (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) (Ctime Cgrad : ℝ≥0) (Dw θw : ℝ),
      0 < Dw → θw < 1 →
      ∃ (Rw : ℝ) (mw : ℕ), Dw + 1 < Rw ∧
      ∀ qcan : ℝ, 0 < qcan →
      ∃ (δmax ρmax εcap : ℝ), 0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧
      ∀ (p₀ : Surgery.Topology.CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Rw ≤ p₀.modelRadius → mw ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax →
      ∀ H : Surgery.Topology.RetainedCoreHistory.{u}, Nonempty (Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory) →
        p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (p : Surgery.Topology.CutoffParameters) (records : ∀ i, Surgery.Topology.GeometricCutoffRecord H.toHistory i p),
        H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (Gk : (H.stage k).IncomingSlab (H.time k) s),
        Gk.flow.metric (H.time k) = H.initialMetric k →
        H.EventSlabsDerivative Ctime qcan k →
        Gk.DerivativeBoundBefore Ctime qcan s → Gk.GradientBoundBefore Cgrad qcan s →
        H.StronglyCanonicalWhereFull k Gk ε ε Cu (max Cu (Cgrad : ℝ)) qcan
          fun y t => H.CapWindowPoint records k y t Dw θw ∧
            ¬ H.CapWindowPoint records k y t D₀ θ₀) →
    ∀ (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) (B : ℝ), 0 < B →
    ∀ (C1 C2 C1s C2s qcan τmin : ℝ) (Ctime Cgrad : ℝ≥0) (κ : ℝ) (phi : ℝ → ℝ),
      1 ≤ C1 → 1 ≤ C2 → 1 ≤ C1s → 1 ≤ C2s → 0 < qcan → 0 < τmin → 0 < κ →
      DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi →
    ∃ (qh δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
      qcan ≤ qh ∧ 0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
    ∀ (p₀ : Surgery.Topology.CutoffParameters) (δbound ρbound : ℝ),
      p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
      δbound ≤ δmax → ρbound ≤ ρmax →
    ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}) (hH : H.InCutoffClass (P₀ := P₀) g₀ B p₀ δbound ρbound),
      H.EventSlabsPinched phi →
      H.EventSlabsCanonical ε C1 C2 qcan τmin (Fin.last H.eventCount) →
      H.EventSlabsDerivative Ctime qcan (Fin.last H.eventCount) →
      H.EventSlabsGradient Cgrad qcan (Fin.last H.eventCount) →
      H.EventSlabsSpatiallyCanonical ε C1s C2s qcan (Fin.last H.eventCount) →
      H.NoncollapsedBefore κ ε (H.time (Fin.last H.eventCount)) →
      H.EventSlabsStronglyCanonicalFull ε ε (max C1 (max Ccore Cu))
        (max C2 (max (max Ccore Cu) (Cgrad : ℝ))) qh (Fin.last H.eventCount) ∧
      ∀ (s : ℝ)
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
        (hG : H.IsContinuationSlab B (Fin.last H.eventCount) G),
        Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) phi →
        G.CanonicalBefore ε C1 C2 qcan τmin s → G.DerivativeBoundBefore Ctime qcan s →
        G.GradientBoundBefore Cgrad qcan s → G.SpatiallyCanonicalBefore ε C1s C2s qcan s →
        (∀ t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s,
          H.TerminalNoncollapsedBefore hH.2.1 G hG.2 κ ε t₀) →
        H.StronglyCanonicalBeforeFull (Fin.last H.eventCount) G ε ε
          (max C1 (max Ccore Cu)) (max C2 (max (max Ccore Cu) (Cgrad : ℝ))) qh s := by
  have hε' : ε < 1 / 11 := (hεS.trans_lt fullNeckAccuracy_lt_one_hundredth).trans (by norm_num)
  obtain ⟨Cx, hCx, hXU⟩ := exists_uniform_crossingFull.{u} ε hε hεS
  obtain ⟨Cs₀, hCs₀, hcore⟩ :=
    Surgery.Topology.RetainedCoreHistory.exists_capWindowCore_stronglyCanonicalWhereFull_uniform.{u} hε hε'
      D₀ θ₀ hD₀ hθ₀
  refine ⟨max Cs₀ Cx, le_max_of_le_left hCs₀, fun Cu hwin => ?_⟩
  intro P₀ g₀ B hB C1 C2 C1s C2s qcan τmin Ctime Cgrad κ phi hC1 hC2 hC1s hC2s hqcan hτ hκ hphi
  obtain ⟨Dcap, θcap, q₀, mcap, hDcap, hθcap, -, hXq⟩ :=
    hXU P₀ g₀ B hB C1 C2 τmin Ctime Cgrad hC1 hC2 hτ C1s C2s 1 hC1s hC2s le_rfl κ phi τmin hκ
      hphi hτ
  obtain ⟨R0, m0, hR0, hC⟩ := hcore P₀ g₀ Ctime Cgrad
  obtain ⟨Rw, mw, hRw, hWw⟩ := hwin P₀ g₀ Ctime Cgrad Dcap θcap hDcap hθcap
  set qh := max qcan q₀
  have hqh : qcan ≤ qh := le_max_left _ _
  obtain ⟨δX, ρX, εX, hδX, hρX, hεX, hXp⟩ := hXq qh (le_max_right _ _)
  obtain ⟨δ0, ρ0, ε0, hδ0, hρ0, hε0, h0p⟩ := hC qh (hqcan.trans_le hqh)
  obtain ⟨δW, ρW, εW, hδW, hρW, hεW, hWp⟩ := hWw qh (hqcan.trans_le hqh)
  refine ⟨qh, min δX (min δ0 δW), min ρX (min ρ0 ρW), min εX (min ε0 εW), max Rw R0,
    max mcap (max m0 mw), hqh, lt_min hδX (lt_min hδ0 hδW), lt_min hρX (lt_min hρ0 hρW),
    lt_min hεX (lt_min hε0 hεW), lt_max_of_lt_left (by linarith only [hDcap, hRw]), ?_⟩
  intro p₀ δbound ρbound hacc hrad hord hδb hρb H hH hpinch hcan hder hgrad hspat hnon
  have hRw' : Rw ≤ p₀.modelRadius := (le_max_left _ _).trans hrad
  have hR0' : R0 ≤ p₀.modelRadius := (le_max_right _ _).trans hrad
  obtain ⟨p, records, hrec⟩ :=
    (H.hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily p₀ δbound ρbound).mp
      hH.2.2.2.1
  have hcanq : ∀ j : Fin H.eventCount,
      (H.toHistory.event j).incoming.CanonicalBefore ε C1 C2 qh τmin (H.time j.succ) :=
    fun j y t ht hR hτ' => hcan j (Fin.castSucc_lt_last j) y t ht (hqh.trans_lt hR) hτ'
  have hderq : ∀ j : Fin H.eventCount,
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qh (H.time j.succ) :=
    fun j y t ht hR => hder j (Fin.castSucc_lt_last j) y t ht (hqh.trans_lt hR)
  have hgradq : ∀ j : Fin H.eventCount,
      (H.toHistory.event j).incoming.GradientBoundBefore Cgrad qh (H.time j.succ) :=
    fun j y t ht hR => hgrad j (Fin.castSucc_lt_last j) y t ht (hqh.trans_lt hR)
  have hspatq : ∀ j : Fin H.eventCount,
      (H.toHistory.event j).incoming.SpatiallyCanonicalBefore ε C1s C2s qh (H.time j.succ) :=
    fun j y t ht hR => hspat j (Fin.castSucc_lt_last j) y t ht (hqh.trans_lt hR)
  obtain ⟨hXev, hXterm⟩ := hXp qh le_rfl (one_mul qh).ge p₀ δbound ρbound
    (hacc.trans (min_le_left _ _)) ((show Dcap ≤ Rw by linarith only [hRw]).trans hRw')
    ((le_max_left _ _).trans hord) (hδb.trans (min_le_left _ _)) (hρb.trans (min_le_left _ _))
    H hH p records hrec hpinch
  have h0H := h0p p₀ δbound ρbound (hacc.trans ((min_le_right _ _).trans (min_le_left _ _))) hR0'
    (((le_max_left _ _).trans (le_max_right _ _)).trans hord)
    (hδb.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hρb.trans ((min_le_right _ _).trans (min_le_left _ _))) H hH.1 hH.2.2.2.2 p records hrec
  have hWH := hWp p₀ δbound ρbound (hacc.trans ((min_le_right _ _).trans (min_le_right _ _))) hRw'
    (((le_max_right _ _).trans (le_max_right _ _)).trans hord)
    (hδb.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (hρb.trans ((min_le_right _ _).trans (min_le_right _ _))) H hH.1 hH.2.2.2.2 p records hrec
  have hA1 : max Cs₀ Cx ≤ max C1 (max (max Cs₀ Cx) Cu) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hA2 : max (max Cs₀ Cx) Cu ≤ max C2 (max (max (max Cs₀ Cx) Cu) (Cgrad : ℝ)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hG2 : (Cgrad : ℝ) ≤ max C2 (max (max (max Cs₀ Cx) Cu) (Cgrad : ℝ)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have key : ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (G : (H.stage k).IncomingSlab (H.time k) s),
      G.flow.metric (H.time k) = H.initialMetric k →
      G.CanonicalBefore ε C1 C2 qh τmin s → G.DerivativeBoundBefore Ctime qh s →
      G.GradientBoundBefore Cgrad qh s →
      H.StronglyCanonicalWhereFull k G ε ε Cx Cx qh
        (fun y t => G.flow.scalar t y * (t - H.time k) < τmin ∧
          ¬ H.CapWindowPoint records k y t Dcap θcap) →
      H.StronglyCanonicalBeforeFull k G ε ε (max C1 (max (max Cs₀ Cx) Cu))
        (max C2 (max (max (max Cs₀ Cx) Cu) (Cgrad : ℝ))) qh s := by
    intro k s G hinit hcanG hderG hgradG hyoung
    have h₁ := (Surgery.Topology.RetainedCoreHistory.stronglyCanonicalWhereFull_of_canonicalBefore (H := H) k G
      le_rfl hε' hcanG).mono_constants (le_max_left C1 (max (max Cs₀ Cx) Cu))
      (le_max_left C2 (max (max (max Cs₀ Cx) Cu) (Cgrad : ℝ)))
    have h₂ := (h0H k s G hinit (fun j _ => hderq j) hderG hgradG ε).mono_constants
      ((le_max_left Cs₀ Cx).trans hA1)
      (max_le ((le_max_left Cs₀ Cx).trans ((le_max_left _ Cu).trans hA2)) hG2)
    have h₂' := (hWH k s G hinit (fun j _ => hderq j) hderG hgradG).mono_constants
      ((le_max_right (max Cs₀ Cx) Cu).trans (le_max_right C1 _))
      (max_le ((le_max_right (max Cs₀ Cx) Cu).trans hA2) hG2)
    have h₃ := hyoung.mono_constants ((le_max_right Cs₀ Cx).trans hA1)
      ((le_max_right Cs₀ Cx).trans ((le_max_left _ Cu).trans hA2))
    have hwinW : H.StronglyCanonicalWhereFull k G ε ε (max C1 (max (max Cs₀ Cx) Cu))
        (max C2 (max (max (max Cs₀ Cx) Cu) (Cgrad : ℝ))) qh
        (fun y t => H.CapWindowPoint records k y t Dcap θcap) := by
      intro y t ht hR hcw
      by_cases hc : H.CapWindowPoint records k y t D₀ θ₀
      · exact h₂ y t ht hR hc
      · exact h₂' y t ht hR ⟨hcw, hc⟩
    refine Surgery.Topology.RetainedCoreHistory.stronglyCanonicalBeforeFull_of_where_cover h₁ hwinW h₃
      fun y t => ?_
    rcases le_or_gt τmin (G.flow.scalar t y * (t - H.time k)) with hold | hyng
    · exact Or.inl hold
    · by_cases hcw : H.CapWindowPoint records k y t Dcap θcap
      · exact Or.inr (Or.inl hcw)
      · exact Or.inr (Or.inr ⟨hyng, hcw⟩)
  refine ⟨fun j _ => ?_, fun s G hG hphiG hcanG hderG hgradG hspatG hnonG => ?_⟩
  · refine key j.castSucc (H.time j.succ) (H.toHistory.event j).incoming (H.event_initial j)
      (hcanq j) (hderq j) (hgradq j) ?_
    rintro y t ht hR ⟨hyng, hcw⟩
    have hjl : H.time j.succ ≤ H.time (Fin.last H.eventCount) :=
      H.time_strictMono.monotone (Fin.le_last _)
    obtain ⟨η, hη, -, -, hwin'⟩ := hXev j (fun i _ => hcanq i) (fun i _ => hderq i)
      (fun i _ => hgradq i) (fun i _ => hspatq i) t ⟨ht.1.le, ht.2⟩
      ((H.toHistory.event j).incoming.canonicalBefore_mono ht.2.le (hcanq j))
      ((H.toHistory.event j).incoming.derivativeBoundBefore_mono ht.2.le (hderq j))
      ((H.toHistory.event j).incoming.gradientBoundBefore_mono ht.2.le (hgradq j))
      ((H.toHistory.event j).incoming.spatiallyCanonicalBefore_mono ht.2.le (hspatq j))
      (H.noncollapsedBefore_mono (ht.2.le.trans hjl) hnon) (H.time j.succ - t)
      (sub_pos.mpr ht.2)
      (fun y' t' ha _ _ hts hR' => hderq j y' t' ⟨ha, hts⟩ hR')
      (fun y' t' ha _ _ hts hR' => hgradq j y' t' ⟨ha, hts⟩ hR')
      (fun y' t' ha _ _ hts hR' hτ' => hcanq j y' t' ⟨ha, hts⟩ hR' hτ')
    exact hwin' y t ht.1 le_rfl (by linarith only [hη]) ht.2 hR hyng hcw
  · have hcanG' : G.CanonicalBefore ε C1 C2 qh τmin s :=
      fun y t ht hR hτ' => hcanG y t ht (hqh.trans_lt hR) hτ'
    have hderG' : G.DerivativeBoundBefore Ctime qh s :=
      fun y t ht hR => hderG y t ht (hqh.trans_lt hR)
    have hgradG' : G.GradientBoundBefore Cgrad qh s :=
      fun y t ht hR => hgradG y t ht (hqh.trans_lt hR)
    have hspatG' : G.SpatiallyCanonicalBefore ε C1s C2s qh s :=
      fun y t ht hR => hspatG y t ht (hqh.trans_lt hR)
    refine key (Fin.last H.eventCount) s G hG.2 hcanG' hderG' hgradG' ?_
    rintro y t ht hR ⟨hyng, hcw⟩
    obtain ⟨η, hη, -, -, hwin'⟩ := hXterm s G hG hphiG (fun i _ => hcanq i)
      (fun i _ => hderq i) (fun i _ => hgradq i) (fun i _ => hspatq i) hnon t ⟨ht.1.le, ht.2⟩
      (G.canonicalBefore_mono ht.2.le hcanG') (G.derivativeBoundBefore_mono ht.2.le hderG')
      (G.gradientBoundBefore_mono ht.2.le hgradG')
      (G.spatiallyCanonicalBefore_mono ht.2.le hspatG')
      (hnonG t ht) (s - t) (sub_pos.mpr ht.2)
      (fun y' t' ha _ _ hts hR' => hderG' y' t' ⟨ha, hts⟩ hR')
      (fun y' t' ha _ _ hts hR' => hgradG' y' t' ⟨ha, hts⟩ hR')
      (fun y' t' ha _ _ hts hR' hτ' => hcanG' y' t' ⟨ha, hts⟩ hR' hτ')
    exact hwin' y t ht.1 le_rfl (by linarith only [hη]) ht.2 hR hyng hcw

end DifferentialGeometry.RicciFlow.LongTime

end

end StrongUniformClassSource

section StrongUniformClassYoungSource

set_option autoImplicit false

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_uniform_stronglyCanonicalFull_of_young_window (ε : ℝ) (hε : 0 < ε)
    (hεS : ε ≤ εStrong.{u}) (D₀ θ₀ : ℝ) (hD₀ : 0 < D₀) (hθ₀ : θ₀ < 1) :
    ∃ Ccore : ℝ, 1 ≤ Ccore ∧ ∀ Cu : ℝ,
    (∀ (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) (Ctime Cgrad : ℝ≥0) (Dw θw τw : ℝ),
      0 < Dw → θw < 1 →
      ∃ (Rw : ℝ) (mw : ℕ), Dw + 1 < Rw ∧
      ∀ qcan : ℝ, 0 < qcan →
      ∃ (δmax ρmax εcap : ℝ), 0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧
      ∀ (p₀ : Surgery.Topology.CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Rw ≤ p₀.modelRadius → mw ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax →
      ∀ H : Surgery.Topology.RetainedCoreHistory.{u}, Nonempty (Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory) →
        p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (p : Surgery.Topology.CutoffParameters) (records : ∀ i, Surgery.Topology.GeometricCutoffRecord H.toHistory i p),
        H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (Gk : (H.stage k).IncomingSlab (H.time k) s),
        Gk.flow.metric (H.time k) = H.initialMetric k →
        H.EventSlabsDerivative Ctime qcan k →
        Gk.DerivativeBoundBefore Ctime qcan s → Gk.GradientBoundBefore Cgrad qcan s →
        H.StronglyCanonicalWhereFull k Gk ε ε Cu (max Cu (Cgrad : ℝ)) qcan
          fun y t => H.CapWindowPoint records k y t Dw θw ∧
            ¬ H.CapWindowPoint records k y t D₀ θ₀ ∧ Gk.flow.scalar t y * (t - H.time k) < τw) →
    ∀ (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) (B : ℝ), 0 < B →
    ∀ (C1 C2 C1s C2s qcan τmin : ℝ) (Ctime Cgrad : ℝ≥0) (κ : ℝ) (phi : ℝ → ℝ),
      1 ≤ C1 → 1 ≤ C2 → 1 ≤ C1s → 1 ≤ C2s → 0 < qcan → 0 < τmin → 0 < κ →
      DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi →
    ∃ (qh δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
      qcan ≤ qh ∧ 0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
    ∀ (p₀ : Surgery.Topology.CutoffParameters) (δbound ρbound : ℝ),
      p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
      δbound ≤ δmax → ρbound ≤ ρmax →
    ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}) (hH : H.InCutoffClass (P₀ := P₀) g₀ B p₀ δbound ρbound),
      H.EventSlabsPinched phi →
      H.EventSlabsCanonical ε C1 C2 qcan τmin (Fin.last H.eventCount) →
      H.EventSlabsDerivative Ctime qcan (Fin.last H.eventCount) →
      H.EventSlabsGradient Cgrad qcan (Fin.last H.eventCount) →
      H.EventSlabsSpatiallyCanonical ε C1s C2s qcan (Fin.last H.eventCount) →
      H.NoncollapsedBefore κ ε (H.time (Fin.last H.eventCount)) →
      H.EventSlabsStronglyCanonicalFull ε ε (max C1 (max Ccore Cu))
        (max C2 (max (max Ccore Cu) (Cgrad : ℝ))) qh (Fin.last H.eventCount) ∧
      ∀ (s : ℝ)
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
        (hG : H.IsContinuationSlab B (Fin.last H.eventCount) G),
        Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) phi →
        G.CanonicalBefore ε C1 C2 qcan τmin s → G.DerivativeBoundBefore Ctime qcan s →
        G.GradientBoundBefore Cgrad qcan s → G.SpatiallyCanonicalBefore ε C1s C2s qcan s →
        (∀ t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s,
          H.TerminalNoncollapsedBefore hH.2.1 G hG.2 κ ε t₀) →
        H.StronglyCanonicalBeforeFull (Fin.last H.eventCount) G ε ε
          (max C1 (max Ccore Cu)) (max C2 (max (max Ccore Cu) (Cgrad : ℝ))) qh s := by
  have hε' : ε < 1 / 11 := (hεS.trans_lt fullNeckAccuracy_lt_one_hundredth).trans (by norm_num)
  obtain ⟨Cx, hCx, hXU⟩ := exists_uniform_crossingFull.{u} ε hε hεS
  obtain ⟨Cs₀, hCs₀, hcore⟩ :=
    Surgery.Topology.RetainedCoreHistory.exists_capWindowCore_stronglyCanonicalWhereFull_uniform.{u} hε hε'
      D₀ θ₀ hD₀ hθ₀
  refine ⟨max Cs₀ Cx, le_max_of_le_left hCs₀, fun Cu hwin => ?_⟩
  intro P₀ g₀ B hB C1 C2 C1s C2s qcan τmin Ctime Cgrad κ phi hC1 hC2 hC1s hC2s hqcan hτ hκ hphi
  obtain ⟨Dcap, θcap, q₀, mcap, hDcap, hθcap, -, hXq⟩ :=
    hXU P₀ g₀ B hB C1 C2 τmin Ctime Cgrad hC1 hC2 hτ C1s C2s 1 hC1s hC2s le_rfl κ phi τmin hκ
      hphi hτ
  obtain ⟨R0, m0, hR0, hC⟩ := hcore P₀ g₀ Ctime Cgrad
  obtain ⟨Rw, mw, hRw, hWw⟩ := hwin P₀ g₀ Ctime Cgrad Dcap θcap τmin hDcap hθcap
  set qh := max qcan q₀ with hqhdef
  have hqh : qcan ≤ qh := le_max_left _ _
  obtain ⟨δX, ρX, εX, hδX, hρX, hεX, hXp⟩ := hXq qh (le_max_right _ _)
  obtain ⟨δ0, ρ0, ε0, hδ0, hρ0, hε0, h0p⟩ := hC qh (hqcan.trans_le hqh)
  obtain ⟨δW, ρW, εW, hδW, hρW, hεW, hWp⟩ := hWw qh (hqcan.trans_le hqh)
  refine ⟨qh, min δX (min δ0 δW), min ρX (min ρ0 ρW), min εX (min ε0 εW), max Rw R0,
    max mcap (max m0 mw), hqh, lt_min hδX (lt_min hδ0 hδW), lt_min hρX (lt_min hρ0 hρW),
    lt_min hεX (lt_min hε0 hεW), lt_max_of_lt_left (by linarith), ?_⟩
  intro p₀ δbound ρbound hacc hrad hord hδb hρb H hH hpinch hcan hder hgrad hspat hnon
  have hRw' : Rw ≤ p₀.modelRadius := (le_max_left _ _).trans hrad
  have hR0' : R0 ≤ p₀.modelRadius := (le_max_right _ _).trans hrad
  obtain ⟨p, records, hrec⟩ :=
    (H.hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily p₀ δbound ρbound).mp
      hH.2.2.2.1
  have hcanq : ∀ j : Fin H.eventCount,
      (H.toHistory.event j).incoming.CanonicalBefore ε C1 C2 qh τmin (H.time j.succ) :=
    fun j y t ht hR hτ' => hcan j (Fin.castSucc_lt_last j) y t ht (hqh.trans_lt hR) hτ'
  have hderq : ∀ j : Fin H.eventCount,
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qh (H.time j.succ) :=
    fun j y t ht hR => hder j (Fin.castSucc_lt_last j) y t ht (hqh.trans_lt hR)
  have hgradq : ∀ j : Fin H.eventCount,
      (H.toHistory.event j).incoming.GradientBoundBefore Cgrad qh (H.time j.succ) :=
    fun j y t ht hR => hgrad j (Fin.castSucc_lt_last j) y t ht (hqh.trans_lt hR)
  have hspatq : ∀ j : Fin H.eventCount,
      (H.toHistory.event j).incoming.SpatiallyCanonicalBefore ε C1s C2s qh (H.time j.succ) :=
    fun j y t ht hR => hspat j (Fin.castSucc_lt_last j) y t ht (hqh.trans_lt hR)
  obtain ⟨hXev, hXterm⟩ := hXp qh le_rfl (one_mul qh).ge p₀ δbound ρbound
    (hacc.trans (min_le_left _ _)) ((show Dcap ≤ Rw by linarith).trans hRw')
    ((le_max_left _ _).trans hord) (hδb.trans (min_le_left _ _)) (hρb.trans (min_le_left _ _))
    H hH p records hrec hpinch
  have h0H := h0p p₀ δbound ρbound (hacc.trans ((min_le_right _ _).trans (min_le_left _ _))) hR0'
    (((le_max_left _ _).trans (le_max_right _ _)).trans hord)
    (hδb.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hρb.trans ((min_le_right _ _).trans (min_le_left _ _))) H hH.1 hH.2.2.2.2 p records hrec
  have hWH := hWp p₀ δbound ρbound (hacc.trans ((min_le_right _ _).trans (min_le_right _ _))) hRw'
    (((le_max_right _ _).trans (le_max_right _ _)).trans hord)
    (hδb.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (hρb.trans ((min_le_right _ _).trans (min_le_right _ _))) H hH.1 hH.2.2.2.2 p records hrec
  have hA1 : max Cs₀ Cx ≤ max C1 (max (max Cs₀ Cx) Cu) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hA2 : max (max Cs₀ Cx) Cu ≤ max C2 (max (max (max Cs₀ Cx) Cu) (Cgrad : ℝ)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hG2 : (Cgrad : ℝ) ≤ max C2 (max (max (max Cs₀ Cx) Cu) (Cgrad : ℝ)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have key : ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (G : (H.stage k).IncomingSlab (H.time k) s),
      G.flow.metric (H.time k) = H.initialMetric k →
      G.CanonicalBefore ε C1 C2 qh τmin s → G.DerivativeBoundBefore Ctime qh s →
      G.GradientBoundBefore Cgrad qh s →
      H.StronglyCanonicalWhereFull k G ε ε Cx Cx qh
        (fun y t => G.flow.scalar t y * (t - H.time k) < τmin ∧
          ¬ H.CapWindowPoint records k y t Dcap θcap) →
      H.StronglyCanonicalBeforeFull k G ε ε (max C1 (max (max Cs₀ Cx) Cu))
        (max C2 (max (max (max Cs₀ Cx) Cu) (Cgrad : ℝ))) qh s := by
    intro k s G hinit hcanG hderG hgradG hyoung
    have h₁ := (Surgery.Topology.RetainedCoreHistory.stronglyCanonicalWhereFull_of_canonicalBefore (H := H) k G
      le_rfl hε' hcanG).mono_constants (le_max_left C1 (max (max Cs₀ Cx) Cu))
      (le_max_left C2 (max (max (max Cs₀ Cx) Cu) (Cgrad : ℝ)))
    have h₂ := (h0H k s G hinit (fun j _ => hderq j) hderG hgradG ε).mono_constants
      ((le_max_left Cs₀ Cx).trans hA1)
      (max_le ((le_max_left Cs₀ Cx).trans ((le_max_left _ Cu).trans hA2)) hG2)
    have h₂' := (hWH k s G hinit (fun j _ => hderq j) hderG hgradG).mono_constants
      ((le_max_right (max Cs₀ Cx) Cu).trans (le_max_right C1 _))
      (max_le ((le_max_right (max Cs₀ Cx) Cu).trans hA2) hG2)
    have h₃ := hyoung.mono_constants ((le_max_right Cs₀ Cx).trans hA1)
      ((le_max_right Cs₀ Cx).trans ((le_max_left _ Cu).trans hA2))
    have hwinW : H.StronglyCanonicalWhereFull k G ε ε (max C1 (max (max Cs₀ Cx) Cu))
        (max C2 (max (max (max Cs₀ Cx) Cu) (Cgrad : ℝ))) qh
        (fun y t => G.flow.scalar t y * (t - H.time k) < τmin ∧
          H.CapWindowPoint records k y t Dcap θcap) := by
      intro y t ht hR ⟨hyng, hcw⟩
      by_cases hc : H.CapWindowPoint records k y t D₀ θ₀
      · exact h₂ y t ht hR hc
      · exact h₂' y t ht hR ⟨hcw, hc, hyng⟩
    refine Surgery.Topology.RetainedCoreHistory.stronglyCanonicalBeforeFull_of_where_cover h₁ hwinW h₃
      fun y t => ?_
    rcases le_or_gt τmin (G.flow.scalar t y * (t - H.time k)) with hold | hyng
    · exact Or.inl hold
    · by_cases hcw : H.CapWindowPoint records k y t Dcap θcap
      · exact Or.inr (Or.inl ⟨hyng, hcw⟩)
      · exact Or.inr (Or.inr ⟨hyng, hcw⟩)
  refine ⟨fun j _ => ?_, fun s G hG hphiG hcanG hderG hgradG hspatG hnonG => ?_⟩
  · refine key j.castSucc (H.time j.succ) (H.toHistory.event j).incoming (H.event_initial j)
      (hcanq j) (hderq j) (hgradq j) ?_
    rintro y t ht hR ⟨hyng, hcw⟩
    have hjl : H.time j.succ ≤ H.time (Fin.last H.eventCount) :=
      H.time_strictMono.monotone (Fin.le_last _)
    obtain ⟨η, hη, -, -, hwin'⟩ := hXev j (fun i _ => hcanq i) (fun i _ => hderq i)
      (fun i _ => hgradq i) (fun i _ => hspatq i) t ⟨ht.1.le, ht.2⟩
      ((H.toHistory.event j).incoming.canonicalBefore_mono ht.2.le (hcanq j))
      ((H.toHistory.event j).incoming.derivativeBoundBefore_mono ht.2.le (hderq j))
      ((H.toHistory.event j).incoming.gradientBoundBefore_mono ht.2.le (hgradq j))
      ((H.toHistory.event j).incoming.spatiallyCanonicalBefore_mono ht.2.le (hspatq j))
      (H.noncollapsedBefore_mono (ht.2.le.trans hjl) hnon) (H.time j.succ - t)
      (sub_pos.mpr ht.2)
      (fun y' t' ha _ _ hts hR' => hderq j y' t' ⟨ha, hts⟩ hR')
      (fun y' t' ha _ _ hts hR' => hgradq j y' t' ⟨ha, hts⟩ hR')
      (fun y' t' ha _ _ hts hR' hτ' => hcanq j y' t' ⟨ha, hts⟩ hR' hτ')
    exact hwin' y t ht.1 le_rfl (by linarith) ht.2 hR hyng hcw
  · have hcanG' : G.CanonicalBefore ε C1 C2 qh τmin s :=
      fun y t ht hR hτ' => hcanG y t ht (hqh.trans_lt hR) hτ'
    have hderG' : G.DerivativeBoundBefore Ctime qh s :=
      fun y t ht hR => hderG y t ht (hqh.trans_lt hR)
    have hgradG' : G.GradientBoundBefore Cgrad qh s :=
      fun y t ht hR => hgradG y t ht (hqh.trans_lt hR)
    have hspatG' : G.SpatiallyCanonicalBefore ε C1s C2s qh s :=
      fun y t ht hR => hspatG y t ht (hqh.trans_lt hR)
    refine key (Fin.last H.eventCount) s G hG.2 hcanG' hderG' hgradG' ?_
    rintro y t ht hR ⟨hyng, hcw⟩
    obtain ⟨η, hη, -, -, hwin'⟩ := hXterm s G hG hphiG (fun i _ => hcanq i)
      (fun i _ => hderq i) (fun i _ => hgradq i) (fun i _ => hspatq i) hnon t ⟨ht.1.le, ht.2⟩
      (G.canonicalBefore_mono ht.2.le hcanG') (G.derivativeBoundBefore_mono ht.2.le hderG')
      (G.gradientBoundBefore_mono ht.2.le hgradG')
      (G.spatiallyCanonicalBefore_mono ht.2.le hspatG')
      (hnonG t ht) (s - t) (sub_pos.mpr ht.2)
      (fun y' t' ha _ _ hts hR' => hderG' y' t' ⟨ha, hts⟩ hR')
      (fun y' t' ha _ _ hts hR' => hgradG' y' t' ⟨ha, hts⟩ hR')
      (fun y' t' ha _ _ hts hR' hτ' => hcanG' y' t' ⟨ha, hts⟩ hR' hτ')
    exact hwin' y t ht.1 le_rfl (by linarith) ht.2 hR hyng hcw

end DifferentialGeometry.RicciFlow.LongTime

end

end StrongUniformClassYoungSource
