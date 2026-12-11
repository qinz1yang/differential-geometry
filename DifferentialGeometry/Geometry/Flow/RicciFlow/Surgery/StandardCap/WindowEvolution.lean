module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.WindowPersistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncomingTerminal
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

section

noncomputable section
open Set Function Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric.Coordinates
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_common_flow_of_normalized_incoming_window
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hG : ∀ t ∈ Ico (H.time last) s, G.flow.metric t = H.stageMetric last t)
    {D q : ℝ} (hq : 0 < q)
    (J : StaticCap.standardCapWindow D → (H.stage first).Carrier)
    (Ξ : StaticCap.standardCapWindow D → H.backwardSurvivorIncomingDomain first last hle G)
    (hΞs : IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
    (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
    (hbirth : ∀ y, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ y).val = J y)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingDomain first last hle G))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G))
    (hlast : ∀ t ∈ Icc (H.time last) s,
      gflow t = H.backwardSurvivorIncomingMetric first last hle G L t)
    (F : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D))
    (hFmetric : ∀ t, F.metric t =
      localPullMetric (scaleMetric q hq (gflow (H.time first + t / q))) Ξ hΞ) :
    ∃ f : (j : H.StageInterval first last) → StaticCap.standardCapWindow D → (H.stage j.val).Carrier,
      ∃ hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j),
        (∀ j, Function.Injective (f j)) ∧
        f ⟨first, le_rfl, hle⟩ = J ∧
        (∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
          ∀ y : StaticCap.standardCapWindow D,
            (H.event i).RegularCrossing
              (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ y)
              (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ y)) ∧
        ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D),
          IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (H.time first) s
              ((H.time_strictMono.monotone hle).trans G.lt.le)) ∧
          (∀ j : H.StageInterval first last, ∀ t ∈ H.stageDomain j.val,
            t < s → S.metric t = localPullMetric (H.stageMetric j.val t) (f j) (hf j)) ∧
          (∀ t ∈ Icc 0 (q * (s - H.time first)),
            scaleMetric q hq (S.metric (H.time first + t / q)) = F.metric t) ∧
          ∃ (Φ : StaticCap.standardCapWindow D → G.terminalRegularOpen)
            (hΦ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ),
            Subtype.val ∘ Φ = f ⟨last, hle, le_rfl⟩ ∧
            Φ = H.backwardSurvivorIncomingMap first last hle G ∘ Ξ ∧
            S.metric s = localPullMetric L.metric Φ hΦ := by
  have hinit : G.flow.metric (H.time last) = H.initialMetric last :=
    (hG (H.time last) ⟨le_rfl, G.lt⟩).trans (H.stageMetric_initial last)
  obtain ⟨g₀, hslabs₀, hlast₀, _, hsol⟩ :=
    H.exists_backwardSurvivorIncoming_isSolutionOn first last hle G L hinit
  let S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := H.backwardSurvivorIncomingDomain first last hle G) := { metric := g₀ }
  have heq (t : ℝ) (ht : t ∈ Icc (H.time first) s) : g₀ t = gflow t :=
    H.backwardSurvivorIncomingMetric_eq_of_common_piecewise_flow first last hle G L g₀ gflow
      hslabs₀ hslabs hlast₀ hlast ht
  let f (j : H.StageInterval first last) : StaticCap.standardCapWindow D → (H.stage j.val).Carrier :=
    (H.backwardSurvivorMap first last hle j.val j.property.1 j.property.2 ∘ Subtype.val) ∘ Ξ
  have hf (j : H.StageInterval first last) :
      IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j) :=
    isLocalDiffeomorph_comp
      (isLocalDiffeomorph_comp
        (H.backwardSurvivorMap_isLocalDiffeomorph first last hle j.val j.property.1 j.property.2)
        (isLocalDiffeomorph_subtype_val (H.backwardSurvivorIncomingDomain first last hle G))) hΞ
  refine ⟨f, hf, ?_, funext hbirth, ?_, ?_⟩
  · intro j
    exact (H.backwardSurvivorMap_injective first last hle j.val j.property.1 j.property.2).comp
      (Subtype.val_injective.comp hΞs.isEmbedding.injective)
  · intro i hi hl y
    exact H.backwardSurvivorMap_crossing first last hle i hi hl (Ξ y).val
  let : SigmaCompactSpace (H.backwardSurvivorDomain first last hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorDomain first last hle).isOpen)
  let : SigmaCompactSpace (H.backwardSurvivorIncomingDomain first last hle G) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorIncomingDomain first last hle G).isOpen)
  let S := S₀.localPullback Ξ hΞ
  refine ⟨S, hsol.localPullback Ξ hΞ, ?_, ?_, ?_⟩
  · intro j t ht hts
    change localPullMetric (g₀ t) Ξ hΞ = _
    rw [H.metric_eq_stage_pullback_of_backwardSurvivorIncoming first last hle s G L g₀
      (fun i hi hl t ht => hslabs₀ i hi hl t (Ico_subset_Icc_self ht))
      (fun t ht => hlast₀ t (Ico_subset_Icc_self ht)) hG
      j.val j.property.1 j.property.2 ht hts]
    exact localPullMetric_comp (H.stageMetric j.val t)
      (H.backwardSurvivorMap first last hle j.val j.property.1 j.property.2 ∘ Subtype.val) Ξ
      (isLocalDiffeomorph_comp
        (H.backwardSurvivorMap_isLocalDiffeomorph first last hle j.val j.property.1 j.property.2)
        (isLocalDiffeomorph_subtype_val (H.backwardSurvivorIncomingDomain first last hle G))) hΞ (hf j)
  · intro t ht
    have hclock : H.time first + t / q ∈ Icc (H.time first) s := by
      refine ⟨le_add_of_nonneg_right (div_nonneg ht.1 hq.le), ?_⟩
      have hh : t / q ≤ s - H.time first :=
        (div_le_iff₀ hq).mpr (by nlinarith [ht.2])
      linarith
    change scaleMetric q hq (localPullMetric (g₀ _) Ξ hΞ) = _
    rw [← localPullMetric_scaleMetric, heq _ hclock, hFmetric]
  · let Φ := H.backwardSurvivorIncomingMap first last hle G ∘ Ξ
    have hΦ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ :=
      isLocalDiffeomorph_comp (H.backwardSurvivorIncomingMap_isLocalDiffeomorph first last hle G) hΞ
    refine ⟨Φ, hΦ, ?_, rfl, ?_⟩
    · funext y
      exact (H.backwardSurvivorMap_last first last hle (Ξ y).val).symm
    · change localPullMetric (g₀ s) Ξ hΞ = _
      rw [hlast₀ s ⟨G.lt.le, le_rfl⟩, H.backwardSurvivorIncomingMetric_terminal]
      exact localPullMetric_comp L.metric (H.backwardSurvivorIncomingMap first last hle G) Ξ
        (H.backwardSurvivorIncomingMap_isLocalDiffeomorph first last hle G) hΞ hΦ

universe uE uH uM

theorem exists_uniform_prepared_cap_common_flow_of_backward_trace
    (Θ : ℝ) (C : ℝ≥0) (hΘ : 0 < Θ) (hΘ1 : Θ < 1) :
    ∃ P Creset Cbirth : ℝ, 0 < P ∧ 0 < Creset ∧ 0 < Cbirth ∧
      ∀ {E : Type uE} {H₀ : Type uH} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless],
      ∀ (D ε η : ℝ) (hD : 0 < D), 0 < ε → 0 < η → ∀ N : ℕ,
      ∃ R : ℝ, ∃ hDR : D + 1 < R, ∃ m₀ : ℕ, 4 ≤ m₀ ∧
      ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {M : Type uM} [TopologicalSpace M] [ChartedSpace H₀ M]
        [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A}
        {Dbig : ℝ} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA Dbig m ζ)
        (hR : R ≤ Dbig), m₀ ≤ m → ζ ≤ ζ₀ →
      let hDD : D ≤ Dbig := by linarith;
      let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow Dbig :=
        TopologicalSpace.Opens.inclusion (fun _ hx => hx.trans_le (add_le_add hDD (le_refl 1)));
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      (∀ t ∈ Ico (H.time last) s, G.flow.metric t = H.stageMetric last t) →
      ∀ (Jbig : StaticCap.standardCapWindow Dbig → (H.stage first).Carrier),
      IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Jbig →
      ∀ (q q₀ a₀ : ℝ) (hq : 0 < q), 0 < q₀ → q₀ ≤ Cbirth * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (Jbig x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Jbig x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Jbig x z)) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      q * (s - H.time first) ≤ Θ →
      ∀ (z : StaticCap.standardCapWindow D) (x : (H.stage last).Carrier)
        (Atrace : Surgery.Topology.BackwardPointTrace H first last hle x),
        Atrace.point first le_rfl hle = Jbig (inc z) →
    ∃ f : (j : H.StageInterval first last) → StaticCap.standardCapWindow D → (H.stage j.val).Carrier,
      ∃ hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j),
        (∀ j, Function.Injective (f j)) ∧
        f ⟨first, le_rfl, hle⟩ = Jbig ∘ inc ∧
        (∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
          ∀ y : StaticCap.standardCapWindow D,
            (H.event i).RegularCrossing
              (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ y)
              (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ y)) ∧
        ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D),
          IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (H.time first) s
              ((H.time_strictMono.monotone hle).trans G.lt.le)) ∧
          (∀ j : H.StageInterval first last, ∀ t ∈ H.stageDomain j.val,
            t < s → S.metric t = localPullMetric (H.stageMetric j.val t) (f j) (hf j)) ∧
          (∀ t ∈ Icc 0 (q * (s - H.time first)), ∀ y : StaticCap.standardCapWindow D,
            normSq0S (scaleMetric q hq (S.metric (H.time first + t / q))) y 4
              (metricRm04At (scaleMetric q hq (S.metric (H.time first + t / q))) y) ≤ P ^ 2 ∧
            |metricScalarAt (scaleMetric q hq (S.metric (H.time first + t / q))) y| ≤ Creset) ∧
          ∃ (Φ : StaticCap.standardCapWindow D → G.terminalRegularOpen)
            (hΦ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ),
            Subtype.val ∘ Φ = f ⟨last, hle, le_rfl⟩ ∧
            (Φ z).val = x ∧
            S.metric s = localPullMetric L.metric Φ hΦ ∧
          ∃ Q : StandardSolution,
            ENNReal.ofReal (q * (s - H.time first)) < Q.val.lifetime ∧
            ∀ t ∈ Icc 0 (q * (s - H.time first)),
              (∀ j ≤ N, ∀ y : StaticCap.standardCapWindow D,
                metricDerivNorm j (scaleMetric q hq (S.metric (H.time first + t / q)))
                  ((Q.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
                  (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) y < ε) ∧
              ∀ j ≤ 2, ∀ y : StaticCap.standardCapWindow D,
                metricDerivNorm j (scaleMetric q hq (S.metric (H.time first + t / q)))
                  ((Q.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
                  (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) y < η := by
  obtain ⟨P, Creset, Cbirth, hP, hCreset, hCbirth, hwindow⟩ :=
    exists_uniform_prepared_incoming_cap_window_flow_of_backward_trace.{u, uE, uH, uM}
      Θ C hΘ hΘ1
  refine ⟨P, Creset, Cbirth, hP, hCreset, hCbirth, ?_⟩
  intro E H₀ _ _ _ _ _ I _ D ε η hD hε hη N
  obtain ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, hwindow⟩ :=
    hwindow (I := I) D ε η hD hε hη N
  refine ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, ?_⟩
  intro M _ _ _ _ g x₀ δ k d A hA Dbig m ζ w hR hm hζ hDD inc
    H first last hle s G L hG Jbig hJbig q q₀ a₀ hq hq₀ hq₀Q haq hzero
    parameters records hfixed hlower hdelta hderiv hfinal htime z x Atrace hanchor
  have hinit : G.flow.metric (H.time last) = H.initialMetric last :=
    (hG (H.time last) ⟨le_rfl, G.lt⟩).trans (H.stageMetric_initial last)
  obtain ⟨hx, Ξ, hΞs, hbirth, hmarked, hΞ, gflow, F, hslabs, hlast, _, _, hFmetric,
    _, hcurv, Q, hQ, hclose⟩ := hwindow w hR hm hζ H first last hle s G L hinit
      Jbig hJbig q q₀ a₀ hq hq₀ hq₀Q haq hzero parameters records hfixed hlower
      hdelta hderiv hfinal htime z x Atrace hanchor
  obtain ⟨f, hf, hinj, hbirth', hcross, S, hS, hstage, hnormalized, Φ, hΦ, hΦval,
    hΦeq, hterminal⟩ := exists_common_flow_of_normalized_incoming_window
      H first last hle s G L hG hq (Jbig ∘ inc) Ξ hΞs hΞ hbirth gflow hslabs hlast F hFmetric
  refine ⟨f, hf, hinj, hbirth', hcross, S, hS, hstage, ?_, Φ, hΦ, hΦval, ?_,
    hterminal, Q, hQ, ?_⟩
  · intro t ht y
    rw [hnormalized t ht]
    exact hcurv t ht y
  · rw [hΦeq]
    exact congrArg Subtype.val hmarked
  · intro t ht
    rw [hnormalized t ht]
    exact hclose t ht

theorem exists_uniform_prepared_cap_common_flow_until_normalized_time
    (Θ : ℝ) (C : ℝ≥0) (hΘ : 0 < Θ) (hΘ1 : Θ < 1) :
    ∃ P Creset Cbirth : ℝ, 0 < P ∧ 0 < Creset ∧ 0 < Cbirth ∧
      ∀ {E : Type uE} {H₀ : Type uH} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless],
      ∀ (D ε η : ℝ) (hD : 0 < D), 0 < ε → 0 < η → ∀ N : ℕ,
      ∃ R : ℝ, ∃ hDR : D + 1 < R, ∃ m₀ : ℕ, 4 ≤ m₀ ∧
      ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {M : Type uM} [TopologicalSpace M] [ChartedSpace H₀ M]
        [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A}
        {Dbig : ℝ} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA Dbig m ζ)
        (hR : R ≤ Dbig), m₀ ≤ m → ζ ≤ ζ₀ →
      let hDD : D ≤ Dbig := by linarith;
      let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow Dbig :=
        TopologicalSpace.Opens.inclusion (fun _ hx => hx.trans_le (add_le_add hDD (le_refl 1)));
      ∀ (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
        (t : Icc (0 : ℝ) H.horizon) (hbirth : H.time first < t.val),
      ∀ (Jbig : StaticCap.standardCapWindow Dbig → (H.stage first).Carrier),
      IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Jbig →
      ∀ (q q₀ a₀ : ℝ) (hq : 0 < q), 0 < q₀ → q₀ ≤ Cbirth * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (Jbig x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Jbig x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Jbig x z)) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ H.activeStage t → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin (H.eventCount + 1), first ≤ j → j ≤ H.activeStage t →
        ∀ x : (H.stage j).Carrier, ∀ v ∈ Ioo (H.time j) (H.stageEndTime j), v ≤ t.val →
          q₀ < metricScalarAt (H.stageMetric j v) x →
          |derivWithin (fun a => metricScalarAt (H.stageMetric j a) x) (Iic v) v| ≤
            C * metricScalarAt (H.stageMetric j v) x ^ 2) →
      let s := min t.val (H.time first + Θ / q);
      let hs : H.time first < s := by
        exact lt_min hbirth (lt_add_of_pos_right _ (div_pos hΘ hq));
      let stop : Icc (0 : ℝ) H.horizon :=
        ⟨s, (H.time_nonneg first).trans hs.le, (min_le_left _ _).trans t.property.2⟩;
      let hfs : first ≤ H.activeStage stop := H.le_activeStage stop first hs.le;
      ∀ z : StaticCap.standardCapWindow D,
        Jbig (inc z) ∈ range (H.backwardSurvivorMap first (H.activeStage stop) hfs first le_rfl hfs) →
      q * (s - H.time first) ≤ Θ ∧
      (q * (s - H.time first) = Θ ∨ s = t.val) ∧
      ∃ (y : H.backwardSurvivorDomain first (H.activeStage stop) hfs),
        H.backwardSurvivorMap first (H.activeStage stop) hfs first le_rfl hfs y = Jbig (inc z) ∧
      ∃ (last : Fin (H.eventCount + 1)) (hle : first ≤ last) (hla : last ≤ H.activeStage stop)
        (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
        s ≤ H.stageEndTime last ∧
        (∀ v : ℝ, G.flow.metric v = H.stageMetric last v) ∧
    ∃ f : (j : H.StageInterval first last) → StaticCap.standardCapWindow D → (H.stage j.val).Carrier,
      ∃ hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j),
        (∀ j, Function.Injective (f j)) ∧
        f ⟨first, le_rfl, hle⟩ = Jbig ∘ inc ∧
        (∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
          ∀ y : StaticCap.standardCapWindow D,
            (H.event i).RegularCrossing
              (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ y)
              (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ y)) ∧
        ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D),
          IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (H.time first) s
              ((H.time_strictMono.monotone hle).trans G.lt.le)) ∧
          (∀ j : H.StageInterval first last, ∀ t ∈ H.stageDomain j.val,
            t < s → S.metric t = localPullMetric (H.stageMetric j.val t) (f j) (hf j)) ∧
          (∀ t ∈ Icc 0 (q * (s - H.time first)), ∀ y : StaticCap.standardCapWindow D,
            normSq0S (scaleMetric q hq (S.metric (H.time first + t / q))) y 4
              (metricRm04At (scaleMetric q hq (S.metric (H.time first + t / q))) y) ≤ P ^ 2 ∧
            |metricScalarAt (scaleMetric q hq (S.metric (H.time first + t / q))) y| ≤ Creset) ∧
          ∃ (Φ : StaticCap.standardCapWindow D → G.terminalRegularOpen)
            (hΦ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ),
            Subtype.val ∘ Φ = f ⟨last, hle, le_rfl⟩ ∧
            (Φ z).val = H.backwardSurvivorMap first (H.activeStage stop) hfs last hle hla y ∧
            S.metric s = localPullMetric L.metric Φ hΦ ∧
          ∃ Q : StandardSolution,
            ENNReal.ofReal (q * (s - H.time first)) < Q.val.lifetime ∧
            ∀ t ∈ Icc 0 (q * (s - H.time first)),
              (∀ j ≤ N, ∀ y : StaticCap.standardCapWindow D,
                metricDerivNorm j (scaleMetric q hq (S.metric (H.time first + t / q)))
                  ((Q.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
                  (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) y < ε) ∧
              ∀ j ≤ 2, ∀ y : StaticCap.standardCapWindow D,
                metricDerivNorm j (scaleMetric q hq (S.metric (H.time first + t / q)))
                  ((Q.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
                  (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) y < η := by
  obtain ⟨P, Creset, Cbirth, hP, hCreset, hCbirth, hflow⟩ :=
    exists_uniform_prepared_cap_common_flow_of_backward_trace.{u, uE, uH, uM}
      Θ C hΘ hΘ1
  refine ⟨P, Creset, Cbirth, hP, hCreset, hCbirth, ?_⟩
  intro E H₀ _ _ _ _ _ I _ D ε η hD hε hη N
  obtain ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, hflow⟩ :=
    hflow (I := I) D ε η hD hε hη N
  refine ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, ?_⟩
  intro M _ _ _ _ g x₀ δ k d A hA Dbig m ζ w hR hm hζ hDD inc
    H first t hbirth Jbig hJbig q q₀ a₀ hq hq₀ hq₀Q haq hzero
    parameters records hfixed hlower hdelta hderiv s hs stop hfs z hmarker
  have hsTarget : s ≤ t.val := min_le_left _ _
  have hsAge : s ≤ H.time first + Θ / q := min_le_right _ _
  have htime : q * (s - H.time first) ≤ Θ := by
    have hdiv : s - H.time first ≤ Θ / q := by linarith only [hsAge]
    have hh : (s - H.time first) * q ≤ Θ := (le_div_iff₀ hq).mp hdiv
    nlinarith only [hh]
  have hstop : q * (s - H.time first) = Θ ∨ s = t.val := by
    rcases le_total t.val (H.time first + Θ / q) with ht | ht
    · exact Or.inr (min_eq_left ht)
    · left
      have he : s = H.time first + Θ / q := min_eq_right ht
      rw [he]
      field_simp [ne_of_gt hq]; ring
  obtain ⟨y, hy⟩ := hmarker
  obtain ⟨last, hle, hla, G, ⟨L⟩, hsend, hG, hregular⟩ :=
    H.exists_incoming_prefix first stop hs
  have hlt : last ≤ H.activeStage t := hla.trans (H.activeStage_mono hsTarget)
  let Atr : Surgery.Topology.BackwardPointTrace H first (H.activeStage stop) hfs y.val :=
    Classical.choice y.property
  let Atrace : Surgery.Topology.BackwardPointTrace H first last hle (Atr.point last hle hla) :=
    Atr.restrictLast hle hla
  have hanchor : Atrace.point first le_rfl hle = Jbig (inc z) := by
    exact (H.backwardSurvivorMap_eq_point first (H.activeStage stop) hfs
      first le_rfl hfs y Atr).symm.trans hy
  have hfinal : ∀ x : (H.stage last).Carrier, ∀ v ∈ Ioo (H.time last) s,
      q₀ < G.flow.scalar v x →
      |derivWithin (fun a => G.flow.scalar a x) (Iic v) v| ≤ C * G.flow.scalar v x ^ 2 := by
    intro x v hv hhigh
    have hsc : ∀ a, G.flow.scalar a x = metricScalarAt (H.stageMetric last a) x := by
      intro a
      change metricScalarAt (G.flow.metric a) x = _
      rw [hG a]
    simpa only [hsc] using hderiv last hle hlt x v
      ⟨hv.1, hv.2.trans_le hsend⟩ (hv.2.le.trans hsTarget) (by simpa only [hsc] using hhigh)
  have hevents : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ v ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q₀ < (H.event j).incoming.flow.scalar v x →
      |derivWithin (fun a => (H.event j).incoming.flow.scalar a x) (Iic v) v| ≤
        C * (H.event j).incoming.flow.scalar v x ^ 2 := by
    intro j hj hjl x v hv hhigh
    have hvTarget : v ≤ t.val :=
      hv.2.le.trans ((H.time_strictMono.monotone (hjl.trans hlt)).trans (H.activeStage_time_le t))
    have hvEnd : v ∈ Ioo (H.time j.castSucc) (H.stageEndTime j.castSucc) := by
      simpa only [H.stageEndTime_castSucc] using hv
    have hsc : ∀ a, metricScalarAt (H.stageMetric j.castSucc a) x =
        (H.event j).incoming.flow.scalar a x := by
      intro a
      simp only [stageMetric, Fin.lastCases_castSucc]
      rfl
    simpa only [hsc] using
      hderiv j.castSucc hj ((j.castSucc_lt_succ.le.trans hjl).trans hlt) x v hvEnd hvTarget
        (by simpa only [hsc] using hhigh)
  obtain ⟨f, hf, hinj, hfBirth, hcross, S, hS, hstage, hcurv, Φ, hΦ, hΦval,
    hmarked, hterminal, Q, hQ, hclose⟩ :=
    hflow w hR hm hζ H first last hle s G L (fun v _ => hG v)
      Jbig hJbig q q₀ a₀ hq hq₀ hq₀Q haq hzero parameters records hfixed hlower
      (fun j hj hjl => hdelta j hj (hjl.trans hlt)) hevents hfinal htime
      z (Atr.point last hle hla) Atrace hanchor
  refine ⟨htime, hstop, y, hy, last, hle, hla, G, L, hsend, hG, f, hf, hinj,
    hfBirth, hcross, S, hS, hstage, hcurv, Φ, hΦ, hΦval, ?_, hterminal, Q, hQ, hclose⟩
  exact hmarked.trans (H.backwardSurvivorMap_eq_point first (H.activeStage stop) hfs
    last hle hla y Atr).symm

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end

section

set_option autoImplicit false
noncomputable section
open Set Function Filter Bundle Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Coordinates
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u uE uH uM

theorem exists_uniform_first_cap_discarding_event_of_not_surviving
    (Θ : ℝ) (C : ℝ≥0) (hΘ : 0 < Θ) (hΘ1 : Θ < 1) :
    ∃ P Creset Cbirth : ℝ, 0 < P ∧ 0 < Creset ∧ 0 < Cbirth ∧
      ∀ {E : Type uE} {H₀ : Type uH} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless],
      ∀ (a Rtarget ε : ℝ), 0 < a → 0 < ε → ∀ N : ℕ,
      ∃ (D : ℝ) (hD : 0 < D), a + 1 < D ∧ Rtarget < D ∧
      ∃ R : ℝ, ∃ hDR : D + 1 < R, ∃ m₀ : ℕ, 4 ≤ m₀ ∧
      ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {M : Type uM} [TopologicalSpace M] [ChartedSpace H₀ M]
        [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A}
        {Dbig : ℝ} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA Dbig m ζ)
        (hR : R ≤ Dbig), m₀ ≤ m → ζ ≤ ζ₀ →
      let hDD : D ≤ Dbig := by linarith;
      let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow Dbig :=
        TopologicalSpace.Opens.inclusion (fun _ hx => hx.trans_le (add_le_add hDD (le_refl 1)));
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last),
      ∀ (Jbig : StaticCap.standardCapWindow Dbig → (H.stage first).Carrier),
      IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Jbig →
      ∀ (q q₀ a₀ : ℝ) (hq : 0 < q), 0 < q₀ → q₀ ≤ Cbirth * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (Jbig x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Jbig x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Jbig x z)) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      q * (H.time last - H.time first) ≤ Θ →
      (¬ Jbig '' {x : StaticCap.standardCapWindow Dbig | ‖x.val‖ ≤ a} ⊆
        range (H.backwardSurvivorMap first last hle first le_rfl hle)) →
      ∃ (i : Fin H.eventCount) (hf : first ≤ i.castSucc), i.succ ≤ last ∧
        (∀ (j : Fin (H.eventCount + 1)) (hj : first ≤ j), j ≤ i.castSucc →
          Jbig '' {x : StaticCap.standardCapWindow Dbig | ‖x.val‖ ≤ a} ⊆
            range (H.backwardSurvivorMap first j hj first le_rfl hj)) ∧
      ∃ Ξ : StaticCap.standardCapWindow D → H.backwardSurvivorIncomingDomain first i.castSucc hf (H.event i).incoming,
          IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ ∧
          (∀ y, H.backwardSurvivorMap first i.castSucc hf first le_rfl hf (Ξ y).val = (Jbig ∘ inc) y) ∧
          ∃ (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
            (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
              (H.backwardSurvivorIncomingDomain first i.castSucc hf (H.event i).incoming))
            (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D)),
            (∀ (j : Fin H.eventCount) (hj : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
              ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
                gflow t = (H.backwardSurvivorSlabMetric first i.castSucc hf j hj hl t).restrictOpen
                  (H.backwardSurvivorIncomingDomain first i.castSucc hf (H.event i).incoming)) ∧
            (∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
              gflow t = H.backwardSurvivorIncomingMetric first i.castSucc hf (H.event i).incoming (H.event i).terminal t) ∧
            IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 (q * (H.time i.succ - H.time first))
                (by have ht := H.time_strictMono (hf.trans_lt i.castSucc_lt_succ); positivity)) ∧ S.metric 0 = (w.restrictWindow hD hDD).windowMetric ∧
            (∀ t, S.metric t =
              localPullMetric (scaleMetric q hq (gflow (H.time first + t / q))) Ξ hΞ) ∧
            (∀ (y : StaticCap.standardCapWindow D) (j k : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
              ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ) ∞
                (fun z : ℝ × StaticCap.standardCapWindow D => chartGramMatrix (S.metric z.1) y z.2 j k)
                (Icc 0 (q * (H.time i.succ - H.time first)) ×ˢ
                  (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) y).baseSet)) ∧
            (∀ t ∈ Icc 0 (q * (H.time i.succ - H.time first)), ∀ y : StaticCap.standardCapWindow D,
              normSq0S (S.metric t) y 4 (S.rm04 t y) ≤ P ^ 2 ∧ |S.scalar t y| ≤ Creset) ∧
            (∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ a →
              ∃ z : (H.event i).transition.trace.tubes.core,
                z.val = (H.backwardSurvivorIncomingMap first i.castSucc hf (H.event i).incoming (Ξ y)).val ∧
                ∃ d : (H.event i).discarded.Carrier,
                  (H.event i).transition.trace.presentation
                    ((H.event i).transition.trace.capping.coreInclusion z) = Sum.inr d) ∧
            ∃ Q : StandardSolution, ENNReal.ofReal (q * (H.time i.succ - H.time first)) < Q.val.lifetime ∧
              ∀ t ∈ Icc 0 (q * (H.time i.succ - H.time first)),
                (∀ j ≤ N, ∀ y : StaticCap.standardCapWindow D,
                  metricDerivNorm j (S.metric t)
                    ((Q.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
                    (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) y < ε) ∧
                ∀ j ≤ 2, ∀ y : StaticCap.standardCapWindow D,
                  metricDerivNorm j (S.metric t)
                    ((Q.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
                    (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) y < ε := by
  rcases exists_uniform_prepared_incoming_cap_window_flow_of_backward_trace Θ C hΘ hΘ1 with
    ⟨P, Creset, Cbirth, hP, hCreset, hCbirth, hwindow⟩
  rcases Surgery.StandardCap.exists_cutoff_cap_survivor_partialDiffeomorph_or_discarded_of_standard_metric_close Θ hΘ.le hΘ1 with
    ⟨Rtip, εtip, hRtip, hεtip, hcross⟩
  refine ⟨P, Creset, Cbirth, hP, hCreset, hCbirth, ?_⟩
  intro E H₀ _ _ _ _ _ I _ a Rtarget ε ha hε N
  let b := max a Rtip
  let D := max (b + 2) (Rtarget + 1)
  have hb : 0 < b := ha.trans_le (le_max_left _ _)
  have hD : 0 < D := lt_of_lt_of_le (add_pos hb zero_lt_two) (le_max_left _ _)
  have haD : a + 1 < D := by
    have haB : a ≤ b := le_max_left _ _
    have hBD : b + 2 ≤ D := le_max_left _ _
    exact (add_lt_add_of_le_of_lt haB one_lt_two).trans_le hBD
  have htarget : Rtarget < D := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  rcases hcross b (le_max_right _ _) with ⟨ηcut, hηcut, hcross⟩
  rcases hwindow (I := I) D ε (min ε εtip) hD hε (lt_min hε hεtip) N with
    ⟨R, hDR, m₀, hm₀, ζ₀, δwindow, hζ₀, hζhalf, hδwindow, hwindow⟩
  refine ⟨D, hD, haD, htarget, R, hDR, m₀, hm₀, ζ₀, min δwindow ηcut,
    hζ₀, hζhalf, lt_min hδwindow hηcut, ?_⟩
  intro M _ _ _ _ g x₀ δ k d A hA Dbig m ζ w hR hm hζ hDD inc
    H first last hle Jbig hJbig q q₀ a₀ hq hq₀ hq₀Q haq hzero
    parameters records hfixed hlower hdelta hderiv htime hnot
  let X := {x : StaticCap.standardCapWindow Dbig // ‖x.val‖ ≤ a}
  let J : X → (H.stage first).Carrier := fun x => Jbig x.val
  have hrange : range J = Jbig '' {x : StaticCap.standardCapWindow Dbig | ‖x.val‖ ≤ a} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  rcases H.exists_first_event_trace_without_regularCrossing first last hle J (by rwa [hrange]) with
    ⟨i, hf, hil, hpast, zbad, p, Atrace, hbirthTrace, hbad⟩
  let z : StaticCap.standardCapWindow D := ⟨zbad.val.val, by
    change ‖zbad.val.val‖ < D + 1
    have hz := zbad.property
    change ‖zbad.val.val‖ ≤ a at hz
    exact hz.trans_lt ((lt_add_one a).trans (haD.trans (lt_add_one D)))⟩
  have hincz : inc z = zbad.val := Subtype.ext rfl
  have hanchor : Atrace.point first le_rfl hf = Jbig (inc z) := by
    rw [hincz]
    exact hbirthTrace
  have hδprior : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ i.castSucc →
      ∀ c, (records j).delta c ≤ δwindow := by
    intro j hj hji c
    exact (hdelta j hj (hji.trans (i.castSucc_lt_succ.le.trans hil)) c).trans (min_le_left _ _)
  have hderivPrior := fun (j : Fin H.eventCount) (hj : first ≤ j.castSucc)
    (hji : j.succ ≤ i.castSucc) => hderiv j hj (hji.trans (i.castSucc_lt_succ.le.trans hil))
  have htimei : q * (H.time i.succ - H.time first) ≤ Θ :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (H.time_strictMono.monotone hil) _) hq.le).trans htime
  rcases hwindow w hR hm hζ H first i.castSucc hf (H.time i.succ) (H.event i).incoming
      (H.event i).terminal (H.event_initial i) Jbig hJbig q q₀ a₀ hq hq₀ hq₀Q haq hzero
      parameters records hfixed hlower hδprior hderivPrior (hderiv i hf hil) htimei z p Atrace hanchor with
    ⟨hp, Ξ, hΞs, hbirth, hmarked, hΞ, gflow, S, hslabs, hlast, hS, hSzero,
      hmetric, hgram, hcurv, Q, hQ, hclose⟩
  let age := q * (H.time i.succ - H.time first)
  have hage : 0 < age := mul_pos hq (sub_pos.mpr (H.time_strictMono (hf.trans_lt i.castSucc_lt_succ)))
  let Φ := H.backwardSurvivorIncomingMap first i.castSucc hf (H.event i).incoming ∘ Ξ
  have hΦ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ :=
    isLocalDiffeomorph_comp (H.backwardSurvivorIncomingMap_isLocalDiffeomorph _ _ _ _) hΞ
  have hΦinj : Injective Φ :=
    (H.backwardSurvivorIncomingMap_injective _ _ _ _).comp hΞs.isEmbedding.injective
  have hmet : S.metric age = localPullMetric (scaleMetric q hq (H.event i).terminal.metric) Φ hΦ := by
    have hc : H.time first + age / q = H.time i.succ := by
      dsimp only [age]
      rw [mul_div_cancel_left₀ _ hq.ne']
      ring
    rw [hmetric, hc, hlast _ ⟨(H.event i).incoming.lt.le, le_rfl⟩,
      H.backwardSurvivorIncomingMetric_terminal]
    rw [localPullMetric_scaleMetric, localPullMetric_scaleMetric]
    apply congrArg (scaleMetric q hq)
    simp only [localPullMetric, Φ, SmoothRiemannianMetric.pullbackOfImmersion_comp]
  have hcp := fun (x : StaticCap.standardCapWindow D) (_ : ‖x.val‖ < D) (j : ℕ) (hj : j ≤ 2) => by
    have hc := ((hclose age ⟨hage.le, le_rfl⟩).2 j hj x).le.trans (min_le_right _ _)
    rw [hmet] at hc
    exact hc
  have hcut := hcross H i parameters (records i) (records i).old_eq_retained
    (fun c => (hdelta i hf hil c).trans (min_le_right _ _)) Rtip D le_rfl (le_max_right _ _)
    (by have hBD : b + 2 ≤ D := le_max_left _ _; linarith only [hBD])
    Q age ⟨hage.le, htimei⟩ Φ hΦ hΦinj q hq hcp
  have hdiscard : ∀ x ∈ Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ b},
      ∃ z : (H.event i).transition.trace.tubes.core, z.val = x.val ∧
        ∃ d : (H.event i).discarded.Carrier,
          (H.event i).transition.trace.presentation ((H.event i).transition.trace.capping.coreInclusion z) = Sum.inr d := by
    rcases hcut with ⟨F, hFsource, hFcross, _, _⟩ | hdiscard
    · have hz : ‖z.val‖ ≤ b := zbad.property.trans (le_max_left _ _)
      have hc := hFcross (Φ z) (hFsource (mem_image_of_mem Φ hz))
      have hpz : (Φ z).val = p := congrArg Subtype.val hmarked
      rw [hpz] at hc
      exact (hbad (F (Φ z)) hc).elim
    · exact hdiscard
  refine ⟨i, hf, hil, ?_, Ξ, hΞs, hbirth, hΞ, gflow, S, hslabs, hlast, hS, hSzero,
    hmetric, hgram, hcurv, ?_, Q, hQ, ?_⟩
  · intro j hj hji
    rw [← hrange]
    exact hpast j hj hji
  · intro y hy
    exact hdiscard (Φ y) (mem_image_of_mem Φ (hy.trans (le_max_left _ _)))
  · intro t ht
    exact ⟨(hclose t ht).1, fun j hj y => ((hclose t ht).2 j hj y).trans_le (min_le_left _ _)⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u uE uH uM

theorem exists_uniform_first_cap_discarding_common_flow_of_not_surviving
    (Θ : ℝ) (C : ℝ≥0) (hΘ : 0 < Θ) (hΘ1 : Θ < 1) :
    ∃ P Creset Cbirth : ℝ, 0 < P ∧ 0 < Creset ∧ 0 < Cbirth ∧
      ∀ {E : Type uE} {H₀ : Type uH} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless],
      ∀ (a Rtarget ε : ℝ), 0 < a → 0 < ε → ∀ N : ℕ,
      ∃ (D : ℝ) (hD : 0 < D), a + 1 < D ∧ Rtarget < D ∧
      ∃ R : ℝ, ∃ hDR : D + 1 < R, ∃ m₀ : ℕ, 4 ≤ m₀ ∧
      ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {M : Type uM} [TopologicalSpace M] [ChartedSpace H₀ M]
        [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A}
        {Dbig : ℝ} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA Dbig m ζ)
        (hR : R ≤ Dbig), m₀ ≤ m → ζ ≤ ζ₀ →
      let hDD : D ≤ Dbig := by linarith;
      let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow Dbig :=
        TopologicalSpace.Opens.inclusion (fun _ hx => hx.trans_le (add_le_add hDD (le_refl 1)));
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last),
      ∀ (Jbig : StaticCap.standardCapWindow Dbig → (H.stage first).Carrier),
      IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Jbig →
      ∀ (q q₀ a₀ : ℝ) (hq : 0 < q), 0 < q₀ → q₀ ≤ Cbirth * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (Jbig x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Jbig x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Jbig x z)) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      q * (H.time last - H.time first) ≤ Θ →
      (¬ Jbig '' {x : StaticCap.standardCapWindow Dbig | ‖x.val‖ ≤ a} ⊆
        range (H.backwardSurvivorMap first last hle first le_rfl hle)) →
      ∃ (i : Fin H.eventCount) (hf : first ≤ i.castSucc), i.succ ≤ last ∧
        (∀ (j : Fin (H.eventCount + 1)) (hj : first ≤ j), j ≤ i.castSucc →
          Jbig '' {x : StaticCap.standardCapWindow Dbig | ‖x.val‖ ≤ a} ⊆
            range (H.backwardSurvivorMap first j hj first le_rfl hj)) ∧
      ∃ f : (j : H.StageInterval first i.castSucc) → StaticCap.standardCapWindow D → (H.stage j.val).Carrier,
        ∃ hfmap : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j),
          (∀ j, Function.Injective (f j)) ∧
          f ⟨first, le_rfl, hf⟩ = Jbig ∘ inc ∧
          (∀ (j : Fin H.eventCount) (hj : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
            ∀ y : StaticCap.standardCapWindow D,
              (H.event j).RegularCrossing
                (f ⟨j.castSucc, hj, j.castSucc_lt_succ.le.trans hl⟩ y)
                (f ⟨j.succ, hj.trans j.castSucc_lt_succ.le, hl⟩ y)) ∧
          ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D),
            IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (H.time first) (H.time i.succ)
                (H.time_strictMono.monotone (hf.trans i.castSucc_lt_succ.le))) ∧
            scaleMetric q hq (S.metric (H.time first)) =
              (w.restrictWindow hD hDD).windowMetric ∧
            (∀ j : H.StageInterval first i.castSucc, ∀ t ∈ H.stageDomain j.val,
              t < H.time i.succ →
                S.metric t = localPullMetric (H.stageMetric j.val t) (f j) (hfmap j)) ∧
            (∀ t ∈ Icc 0 (q * (H.time i.succ - H.time first)), ∀ y : StaticCap.standardCapWindow D,
              normSq0S (scaleMetric q hq (S.metric (H.time first + t / q))) y 4
                (metricRm04At (scaleMetric q hq (S.metric (H.time first + t / q))) y) ≤ P ^ 2 ∧
              |metricScalarAt (scaleMetric q hq (S.metric (H.time first + t / q))) y| ≤ Creset) ∧
            ∃ (Φ : StaticCap.standardCapWindow D → (H.event i).incoming.terminalRegularOpen)
              (hΦ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ),
              Subtype.val ∘ Φ = f ⟨i.castSucc, hf, le_rfl⟩ ∧
              S.metric (H.time i.succ) = localPullMetric (H.event i).terminal.metric Φ hΦ ∧
              (∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ a →
                ∃ z : (H.event i).transition.trace.tubes.core,
                  z.val = (Φ y).val ∧ ∃ d : (H.event i).discarded.Carrier,
                    (H.event i).transition.trace.presentation
                      ((H.event i).transition.trace.capping.coreInclusion z) = Sum.inr d) ∧
              ∃ Q : StandardSolution,
                ENNReal.ofReal (q * (H.time i.succ - H.time first)) < Q.val.lifetime ∧
                ∀ t ∈ Icc 0 (q * (H.time i.succ - H.time first)),
                  (∀ j ≤ N, ∀ y : StaticCap.standardCapWindow D,
                    metricDerivNorm j (scaleMetric q hq (S.metric (H.time first + t / q)))
                      ((Q.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
                      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) y < ε) ∧
                  ∀ j ≤ 2, ∀ y : StaticCap.standardCapWindow D,
                    metricDerivNorm j (scaleMetric q hq (S.metric (H.time first + t / q)))
                      ((Q.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
                      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) y < ε := by
  obtain ⟨P, Creset, Cbirth, hP, hCreset, hCbirth, hdiscard⟩ :=
    exists_uniform_first_cap_discarding_event_of_not_surviving.{u, uE, uH, uM} Θ C hΘ hΘ1
  refine ⟨P, Creset, Cbirth, hP, hCreset, hCbirth, ?_⟩
  intro E H₀ _ _ _ _ _ I _ a Rtarget ε ha hε N
  obtain ⟨D, hD, haD, htarget, R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, hdiscard⟩ :=
    hdiscard (I := I) a Rtarget ε ha hε N
  refine ⟨D, hD, haD, htarget, R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, ?_⟩
  intro M _ _ _ _ g x₀ δ k d A hA Dbig m ζ w hR hm hζ hDD inc
    H first last hle Jbig hJbig q q₀ a₀ hq hq₀ hq₀Q haq hzero
    parameters records hfixed hlower hdelta hderiv htime hnot
  obtain ⟨i, hf, hil, hpast, Ξ, hΞs, hbirth, hΞ, gflow, F, hslabs, hlast,
    _, hFzero, hFmetric, _, hcurv, hdiscarded, Q, hQ, hclose⟩ :=
    hdiscard w hR hm hζ H first last hle Jbig hJbig q q₀ a₀ hq hq₀ hq₀Q haq
      hzero parameters records hfixed hlower hdelta hderiv htime hnot
  have hG : ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ),
      (H.event i).incoming.flow.metric t = H.stageMetric i.castSucc t := by
    intro t _
    simp only [stageMetric, Fin.lastCases_castSucc]
  obtain ⟨f, hfmap, hinj, hbirth', hcross, S, hS, hstage, hnormalized, Φ, hΦ,
      hΦval, hΦeq, hterminal⟩ :=
    exists_common_flow_of_normalized_incoming_window H first i.castSucc hf
      (H.time i.succ) (H.event i).incoming (H.event i).terminal hG hq (Jbig ∘ inc)
      Ξ hΞs hΞ hbirth gflow hslabs hlast F hFmetric
  refine ⟨i, hf, hil, hpast, f, hfmap, hinj, hbirth', hcross, S, hS, ?_,
    hstage, ?_, Φ, hΦ, hΦval, hterminal, ?_, Q, hQ, ?_⟩
  · have hzeroage : (0 : ℝ) ∈ Icc 0 (q * (H.time i.succ - H.time first)) :=
      ⟨le_rfl, mul_nonneg hq.le
        (sub_nonneg.mpr (H.time_strictMono.monotone (hf.trans i.castSucc_lt_succ.le)))⟩
    simpa only [zero_div, add_zero] using (hnormalized 0 hzeroage).trans hFzero
  · intro t ht y
    rw [hnormalized t ht]
    exact hcurv t ht y
  · intro y hy
    rw [hΦeq]
    exact hdiscarded y hy
  · intro t ht
    rw [hnormalized t ht]
    exact hclose t ht

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end


set_option autoImplicit false
noncomputable section
open Set Function Filter Bundle Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u uE uH uM

theorem exists_uniform_prepared_cap_evolution
    (Θ : ℝ) (C : ℝ≥0) (hΘ : 0 < Θ) (hΘ1 : Θ < 1) :
    ∃ P Creset Cbirth : ℝ, 0 < P ∧ 0 < Creset ∧ 0 < Cbirth ∧
      ∀ {E : Type uE} {H₀ : Type uH} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [I.Boundaryless],
      ∀ (a Rtarget ε : ℝ), 0 < a → 0 < ε → ∀ N : ℕ,
      ∃ (D : ℝ) (hD : 0 < D), a + 1 < D ∧ Rtarget < D ∧
      ∃ R : ℝ, ∃ hDR : D + 1 < R, ∃ m₀ : ℕ, 4 ≤ m₀ ∧
      ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {M : Type uM} [TopologicalSpace M] [ChartedSpace H₀ M]
        [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A}
        {Dbig : ℝ} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA Dbig m ζ)
        (hR : R ≤ Dbig), m₀ ≤ m → ζ ≤ ζ₀ →
      let hDD : D ≤ Dbig := by linarith;
      let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow Dbig :=
        TopologicalSpace.Opens.inclusion (fun _ hx => hx.trans_le (add_le_add hDD (le_refl 1)));
      ∀ (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
        (t : Icc (0 : ℝ) H.horizon) (hbirth : H.time first < t.val),
      ∀ (Jbig : StaticCap.standardCapWindow Dbig → (H.stage first).Carrier),
      IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Jbig →
      ∀ (q q₀ a₀ : ℝ) (hq : 0 < q), 0 < q₀ → q₀ ≤ Cbirth * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (Jbig x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Jbig x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Jbig x z)) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ H.activeStage t → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin (H.eventCount + 1), first ≤ j → j ≤ H.activeStage t →
        ∀ x : (H.stage j).Carrier, ∀ v ∈ Ioo (H.time j) (H.stageEndTime j), v ≤ t.val →
          q₀ < metricScalarAt (H.stageMetric j v) x →
          |derivWithin (fun a => metricScalarAt (H.stageMetric j a) x) (Iic v) v| ≤
            C * metricScalarAt (H.stageMetric j v) x ^ 2) →
      (∃ (s : ℝ), H.time first < s ∧ s ≤ t.val ∧ q * (s - H.time first) ≤ Θ ∧
        (q * (s - H.time first) = Θ ∨ s = t.val) ∧
        ∃ (last : Fin (H.eventCount + 1)) (hle : first ≤ last), last ≤ H.activeStage t ∧
        ∃ (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
          s ≤ H.stageEndTime last ∧
          (∀ v : ℝ, G.flow.metric v = H.stageMetric last v) ∧
    ∃ f : (j : H.StageInterval first last) → StaticCap.standardCapWindow D → (H.stage j.val).Carrier,
      ∃ hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j),
        (∀ j, Function.Injective (f j)) ∧
        f ⟨first, le_rfl, hle⟩ = Jbig ∘ inc ∧
        (∀ (i : Fin H.eventCount) (hi : first ≤ i.castSucc) (hl : i.succ ≤ last),
          ∀ y : StaticCap.standardCapWindow D,
            (H.event i).RegularCrossing
              (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ y)
              (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ y)) ∧
        ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D),
          IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (H.time first) s
              ((H.time_strictMono.monotone hle).trans G.lt.le)) ∧
          (∀ j : H.StageInterval first last, ∀ t ∈ H.stageDomain j.val,
            t < s → S.metric t = localPullMetric (H.stageMetric j.val t) (f j) (hf j)) ∧
          (∀ t ∈ Icc 0 (q * (s - H.time first)), ∀ y : StaticCap.standardCapWindow D,
            normSq0S (scaleMetric q hq (S.metric (H.time first + t / q))) y 4
              (metricRm04At (scaleMetric q hq (S.metric (H.time first + t / q))) y) ≤ P ^ 2 ∧
            |metricScalarAt (scaleMetric q hq (S.metric (H.time first + t / q))) y| ≤ Creset) ∧
          ∃ (Φ : StaticCap.standardCapWindow D → G.terminalRegularOpen)
            (hΦ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ),
            Subtype.val ∘ Φ = f ⟨last, hle, le_rfl⟩ ∧
            S.metric s = localPullMetric L.metric Φ hΦ ∧
          ∃ Q : StandardSolution,
            ENNReal.ofReal (q * (s - H.time first)) < Q.val.lifetime ∧
            ∀ t ∈ Icc 0 (q * (s - H.time first)),
              (∀ j ≤ N, ∀ y : StaticCap.standardCapWindow D,
                metricDerivNorm j (scaleMetric q hq (S.metric (H.time first + t / q)))
                  ((Q.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
                  (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) y < ε) ∧
              ∀ j ≤ 2, ∀ y : StaticCap.standardCapWindow D,
                metricDerivNorm j (scaleMetric q hq (S.metric (H.time first + t / q)))
                  ((Q.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
                  (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) y < ε) ∨
      (∃ (i : Fin H.eventCount) (hf : first ≤ i.castSucc), i.succ ≤ H.activeStage t ∧
        H.time i.succ ≤ t.val ∧ q * (H.time i.succ - H.time first) ≤ Θ ∧
      ∃ f : (j : H.StageInterval first i.castSucc) → StaticCap.standardCapWindow D → (H.stage j.val).Carrier,
        ∃ hfmap : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j),
          (∀ j, Function.Injective (f j)) ∧
          f ⟨first, le_rfl, hf⟩ = Jbig ∘ inc ∧
          (∀ (j : Fin H.eventCount) (hj : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
            ∀ y : StaticCap.standardCapWindow D,
              (H.event j).RegularCrossing
                (f ⟨j.castSucc, hj, j.castSucc_lt_succ.le.trans hl⟩ y)
                (f ⟨j.succ, hj.trans j.castSucc_lt_succ.le, hl⟩ y)) ∧
          ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D),
            IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (H.time first) (H.time i.succ)
                (H.time_strictMono.monotone (hf.trans i.castSucc_lt_succ.le))) ∧
            scaleMetric q hq (S.metric (H.time first)) =
              (w.restrictWindow hD hDD).windowMetric ∧
            (∀ j : H.StageInterval first i.castSucc, ∀ t ∈ H.stageDomain j.val,
              t < H.time i.succ →
                S.metric t = localPullMetric (H.stageMetric j.val t) (f j) (hfmap j)) ∧
            (∀ t ∈ Icc 0 (q * (H.time i.succ - H.time first)), ∀ y : StaticCap.standardCapWindow D,
              normSq0S (scaleMetric q hq (S.metric (H.time first + t / q))) y 4
                (metricRm04At (scaleMetric q hq (S.metric (H.time first + t / q))) y) ≤ P ^ 2 ∧
              |metricScalarAt (scaleMetric q hq (S.metric (H.time first + t / q))) y| ≤ Creset) ∧
            ∃ (Φ : StaticCap.standardCapWindow D → (H.event i).incoming.terminalRegularOpen)
              (hΦ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ),
              Subtype.val ∘ Φ = f ⟨i.castSucc, hf, le_rfl⟩ ∧
              S.metric (H.time i.succ) = localPullMetric (H.event i).terminal.metric Φ hΦ ∧
              (∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ a →
                ∃ z : (H.event i).transition.trace.tubes.core,
                  z.val = (Φ y).val ∧ ∃ d : (H.event i).discarded.Carrier,
                    (H.event i).transition.trace.presentation
                      ((H.event i).transition.trace.capping.coreInclusion z) = Sum.inr d) ∧
              ∃ Q : StandardSolution,
                ENNReal.ofReal (q * (H.time i.succ - H.time first)) < Q.val.lifetime ∧
                ∀ t ∈ Icc 0 (q * (H.time i.succ - H.time first)),
                  (∀ j ≤ N, ∀ y : StaticCap.standardCapWindow D,
                    metricDerivNorm j (scaleMetric q hq (S.metric (H.time first + t / q)))
                      ((Q.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
                      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) y < ε) ∧
                  ∀ j ≤ 2, ∀ y : StaticCap.standardCapWindow D,
                    metricDerivNorm j (scaleMetric q hq (S.metric (H.time first + t / q)))
                      ((Q.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
                      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) y < ε) := by
  classical
  obtain ⟨Pd, Cd, Cbd, hPd, hCd, hCbd, hdiscard⟩ :=
    exists_uniform_first_cap_discarding_common_flow_of_not_surviving.{u, uE, uH, uM}
      Θ C hΘ hΘ1
  obtain ⟨Ps, Cs, Cbs, hPs, hCs, hCbs, hsurvive⟩ :=
    exists_uniform_prepared_cap_common_flow_until_normalized_time.{u, uE, uH, uM}
      Θ C hΘ hΘ1
  refine ⟨max Pd Ps, max Cd Cs, min Cbd Cbs,
    hPd.trans_le (le_max_left _ _), hCd.trans_le (le_max_left _ _), lt_min hCbd hCbs, ?_⟩
  intro E H₀ _ _ _ _ _ I _ a Rtarget ε ha hε N
  obtain ⟨D, hD, haD, htarget, Rd, hDRd, md, hmd, ζd, δd, hζd, hζdh, hδd, hdiscard⟩ :=
    hdiscard (I := I) a Rtarget ε ha hε N
  obtain ⟨Rs, hDRs, ms, hms, ζs, δs, hζs, hζsh, hδs, hsurvive⟩ :=
    hsurvive (I := I) D ε ε hD hε hε N
  refine ⟨D, hD, haD, htarget, max Rd Rs, hDRd.trans_le (le_max_left _ _),
    max md ms, hmd.trans (le_max_left _ _), min ζd ζs, min δd δs,
    lt_min hζd hζs, (min_le_left _ _).trans hζdh, lt_min hδd hδs, ?_⟩
  intro M _ _ _ _ g x₀ δ k d A hA Dbig m ζ w hR hm hζ hDD inc
    H first t hbirth Jbig hJbig q q₀ a₀ hq hq₀ hq₀Q haq hzero
    parameters records hfixed hlower hdelta hderiv
  have hRd : Rd ≤ Dbig := (le_max_left _ _).trans hR
  have hRs : Rs ≤ Dbig := (le_max_right _ _).trans hR
  have hmdm : md ≤ m := (le_max_left _ _).trans hm
  have hmsm : ms ≤ m := (le_max_right _ _).trans hm
  have hζd' : ζ ≤ ζd := hζ.trans (min_le_left _ _)
  have hζs' : ζ ≤ ζs := hζ.trans (min_le_right _ _)
  have hq₀d : q₀ ≤ Cbd * q := hq₀Q.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hq.le)
  have hq₀s : q₀ ≤ Cbs * q := hq₀Q.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hq.le)
  let s := min t.val (H.time first + Θ / q)
  have hs : H.time first < s := lt_min hbirth (lt_add_of_pos_right _ (div_pos hΘ hq))
  have hsTarget : s ≤ t.val := min_le_left _ _
  let stop : Icc (0 : ℝ) H.horizon :=
    ⟨s, (H.time_nonneg first).trans hs.le, hsTarget.trans t.property.2⟩
  have hfs : first ≤ H.activeStage stop := H.le_activeStage stop first hs.le
  have hstopTarget : H.activeStage stop ≤ H.activeStage t := H.activeStage_mono hsTarget
  let z : StaticCap.standardCapWindow D := ⟨0, by
    change ‖(0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ < D + 1
    simpa only [norm_zero] using hD.trans (lt_add_of_pos_right D zero_lt_one)⟩
  have htime : q * (s - H.time first) ≤ Θ := by
    have hh := (le_div_iff₀ hq).mp
      (show s - H.time first ≤ Θ / q from by
        have hupper := sub_le_sub_right
          (min_le_right t.val (H.time first + Θ / q)) (H.time first)
        simpa only [add_sub_cancel_left] using hupper)
    exact (mul_comm q (s - H.time first)).trans_le hh
  by_cases hmarker : Jbig (inc z) ∈
      range (H.backwardSurvivorMap first (H.activeStage stop) hfs first le_rfl hfs)
  · have survival :=
      hsurvive w hRs hmsm hζs' H first t hbirth Jbig hJbig q q₀ a₀ hq hq₀ hq₀s haq
        hzero parameters records hfixed hlower
        (fun j hj hjt b => (hdelta j hj hjt b).trans (min_le_right _ _)) hderiv z hmarker
    have hage := survival.1
    have hstop := survival.2.1
    obtain ⟨y, hy⟩ := survival.2.2
    obtain ⟨last, hle, hla, G, L, hslab⟩ := hy.2
    have hsend := hslab.1
    have hG := hslab.2.1
    obtain ⟨f, hfmap, hmaps⟩ := hslab.2.2
    have hinj := hmaps.1
    have hfbirth := hmaps.2.1
    have hcross := hmaps.2.2.1
    obtain ⟨S, hflow⟩ := hmaps.2.2.2
    have hS := hflow.1
    have hstage := hflow.2.1
    have hcurv := hflow.2.2.1
    obtain ⟨Φ, hΦ, hlimit⟩ := hflow.2.2.2
    have hΦval := hlimit.1
    have hterminal := hlimit.2.2.1
    obtain ⟨Q, hstandard⟩ := hlimit.2.2.2
    have hQ := hstandard.1
    have hclose := hstandard.2
    left
    refine ⟨s, hs, hsTarget, hage, hstop, last, hle, hla.trans hstopTarget, G, L, hsend, hG,
      f, hfmap, hinj, hfbirth, hcross, S, hS, hstage, ?_, Φ, hΦ, hΦval,
      hterminal, Q, hQ, hclose⟩
    intro v hv x
    have hc := hcurv v hv x
    exact ⟨hc.1.trans (pow_le_pow_left₀ hPs.le (le_max_right Pd Ps) 2),
      hc.2.trans (le_max_right _ _)⟩
  · have hnot : ¬ Jbig '' {x : StaticCap.standardCapWindow Dbig | ‖x.val‖ ≤ a} ⊆
        range (H.backwardSurvivorMap first (H.activeStage stop) hfs first le_rfl hfs) := by
      intro hall
      apply hmarker
      exact hall ⟨inc z, by change ‖(0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ ≤ a; simpa only [norm_zero] using ha.le, rfl⟩
    have htimeStage : q * (H.time (H.activeStage stop) - H.time first) ≤ Θ :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (H.activeStage_time_le stop) _) hq.le).trans htime
    have hevents : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ H.activeStage stop →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ v ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q₀ < (H.event j).incoming.flow.scalar v x →
        |derivWithin (fun a => (H.event j).incoming.flow.scalar a x) (Iic v) v| ≤
          C * (H.event j).incoming.flow.scalar v x ^ 2 := by
      intro j hj hjl x v hv hhigh
      have hvTarget : v ≤ t.val := hv.2.le.trans
        ((H.time_strictMono.monotone (hjl.trans hstopTarget)).trans (H.activeStage_time_le t))
      have hvEnd : v ∈ Ioo (H.time j.castSucc) (H.stageEndTime j.castSucc) := by
        simpa only [H.stageEndTime_castSucc] using hv
      have hsc : ∀ r, metricScalarAt (H.stageMetric j.castSucc r) x =
          (H.event j).incoming.flow.scalar r x := by
        intro r
        simp only [stageMetric, Fin.lastCases_castSucc]
        rfl
      simpa only [hsc] using
        hderiv j.castSucc hj ((j.castSucc_lt_succ.le.trans hjl).trans hstopTarget) x v
          hvEnd hvTarget (by simpa only [hsc] using hhigh)
    have discarded :=
      hdiscard w hRd hmdm hζd' H first (H.activeStage stop) hfs Jbig hJbig q q₀ a₀ hq hq₀ hq₀d haq
        hzero parameters records hfixed hlower
        (fun j hj hjl b => (hdelta j hj (hjl.trans hstopTarget) b).trans (min_le_left _ _))
        hevents htimeStage hnot
    obtain ⟨i, hf, hevent⟩ := discarded
    have hil := hevent.1
    obtain ⟨f, hfmap, hmaps⟩ := hevent.2.2
    have hinj := hmaps.1
    have hfbirth := hmaps.2.1
    have hcross := hmaps.2.2.1
    obtain ⟨S, hflow⟩ := hmaps.2.2.2
    have hS := hflow.1
    have hSzero := hflow.2.1
    have hstage := hflow.2.2.1
    have hcurv := hflow.2.2.2.1
    obtain ⟨Φ, hΦ, hlimit⟩ := hflow.2.2.2.2
    have hΦval := hlimit.1
    have hterminal := hlimit.2.1
    have hdiscarded := hlimit.2.2.1
    obtain ⟨Q, hstandard⟩ := hlimit.2.2.2
    have hQ := hstandard.1
    have hclose := hstandard.2
    have heventStop : H.time i.succ ≤ s :=
      (H.time_strictMono.monotone hil).trans (H.activeStage_time_le stop)
    have hage : q * (H.time i.succ - H.time first) ≤ Θ :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_right heventStop _) hq.le).trans htime
    right
    refine ⟨i, hf, hil.trans hstopTarget, heventStop.trans hsTarget, hage,
      f, hfmap, hinj, hfbirth, hcross, S, hS, hSzero, hstage, ?_, Φ, hΦ,
      hΦval, hterminal, hdiscarded, Q, hQ, hclose⟩
    intro v hv x
    have hc := hcurv v hv x
    exact ⟨hc.1.trans (pow_le_pow_left₀ hPd.le (le_max_left Pd Ps) 2),
      hc.2.trans (le_max_left _ _)⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
