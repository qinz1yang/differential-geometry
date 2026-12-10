module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.PatchVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Estimates.Connector
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyPinching
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalBackwardFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarBall
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

open DifferentialGeometry.Topology.Homotopy.LoopModel

public section

noncomputable section
open DifferentialGeometry.Geometry.Curvature.RicciRestriction

open Set Function DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
universe u

theorem exists_uniform_backward_flow_of_canonicalCutoffRecords
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (Dbig c ρ Qbar : ℝ) (hDbig : DifferentialGeometry.Geometry.Neck.transitionEnd < Dbig)
    (hc : 0 < c) (hρ : 0 < ρ) (hQbar : 0 < Qbar) :
    ∃ (Phi : ℝ → ℝ) (ε₀ δ₀ : ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      0 < ε₀ ∧ 0 < δ₀ ∧
      ∀ p₀ : CutoffParameters, p₀.modelRadius = Dbig → p₀.recenterConstant ≤ c →
        2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ε₀ →
      ∀ H₀ : RetainedCoreHistory.{u}, InitialIdentification P g H₀.toHistory →
      H₀.hasCanonicalCutoffRecords p₀ δ₀ ρ →
      let H := H₀.toHistory;
      ∀ (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (K : Set G.terminalRegularOpen) (q Q θ : ℝ) (C : ℝ≥0),
      0 < q → q ≤ Q → Q ≤ Qbar → 0 < θ → θ ≤ 1 / 4 → 6 * C * θ ≤ 1 →
      H.time first ≤ s - θ / Q →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        s - θ / Q < H.time j.succ) →
      (∀ x ∈ K, metricScalarAt L.metric x ≤ (3 / 2 : ℝ) * Q) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ y : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q < (H.event j).incoming.flow.scalar t y →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v y) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t y ^ 2) →
      (∀ x ∈ K, ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t x.val →
        |derivWithin (fun v => G.flow.scalar v x.val) (Iic t) t| ≤ C * G.flow.scalar t x.val ^ 2) →
      range (H.backwardSurvivorIncomingFootprintMap first last hle G K) = interior K ∧
      ∃ (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.backwardSurvivorIncomingFootprint first last hle G K))
        (hcs : s - θ / Q ≤ s),
        (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
          ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
            gflow t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
              (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
                (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
        (∀ t ∈ Icc (H.time last) s,
          gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
        gflow s = localPullMetric L.metric
          (H.backwardSurvivorIncomingFootprintMap first last hle G K)
          (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last hle G K) ∧
        IsSolutionOn ({ metric := gflow } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorIncomingFootprint first last hle G K)) (Analysis.TimeInterval.RealTimeInterval.closed (s - θ / Q) s hcs) ∧
        ∀ t ∈ Icc (s - θ / Q) s, ∀ z : H.backwardSurvivorIncomingFootprint first last hle G K,
          normSq0S (gflow t) z 4 (metricRm04At (gflow t) z) ≤
            (4 * Real.sqrt 3 * (Q + Phi (4 * Q) + Phi 0)) ^ 2 := by
  obtain ⟨δ₀, hδ₀, hflow⟩ := EventData.ObservedHistory.exists_uniform_backward_flow_of_terminal_scalar_upper_bound
    c ρ Qbar hc hρ hQbar
  obtain ⟨ε₀, hε₀, hcap⟩ := exists_presented_cap_scalar_lower_bound_of_canonical_window Dbig hDbig
  obtain ⟨Phi, hPhi, hpinch⟩ := Surgery.Topology.exists_admissiblePinchingFunction_for_identified_incomingSlabs P g
  refine ⟨Phi, ε₀, δ₀, hPhi, hε₀, hδ₀, ?_⟩
  intro p₀ hpD hpc hpm hpε H₀ hident hInv
  obtain ⟨p, _, hpmodel, hporder, hpaccuracy, hprecenter, records, hcanonical, hδ, hrad⟩ := hInv
  intro H first last hle s G L hinit K q Q θ C hq hqQ hQQbar hθpos hθ hbudget hroom
    hcrossTime hscalar hderiv hfinal
  apply hflow H first last hle s G L hinit K q Q θ C hq hqQ hQQbar hθ hbudget
    hcrossTime hscalar hderiv hfinal p records (hprecenter.trans_le hpc)
    (fun j _ _ => hδ j) (fun j _ _ => hrad j)
  · intro j _ _ b z
    have hh := hcap (H.event j) (fixed := p.fixed) (m := p.modelOrder) (ε := p.modelAccuracy)
    rw [← hpD, ← hpmodel] at hh
    exact hh (hpaccuracy.trans_le hpε) (by omega) ((records j).static b) (hcanonical j b) z
  · exact hroom
  · exact hθpos
  · exact hPhi
  · intro j _ _
    exact hpinch H hident p records j.castSucc (H.time j.succ) (H.event j).incoming (H.event_initial j)
  · exact hpinch H hident p records last s G hinit

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

end

noncomputable section
open Set Function DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
open DifferentialGeometry.Geometry.Curvature.RicciRestriction
universe u

theorem exists_uniform_backward_ball_flow_of_canonicalCutoffRecords
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (Dbig c ρ Qbar : ℝ) (hDbig : DifferentialGeometry.Geometry.Neck.transitionEnd < Dbig)
    (hc : 0 < c) (hρ : 0 < ρ) (hQbar : 0 < Qbar) :
    ∃ (Phi : ℝ → ℝ) (ε₀ δ₀ : ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      0 < ε₀ ∧ 0 < δ₀ ∧
      ∀ p₀ : CutoffParameters, p₀.modelRadius = Dbig → p₀.recenterConstant ≤ c →
        2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ε₀ →
      ∀ H₀ : RetainedCoreHistory.{u}, InitialIdentification P g H₀.toHistory →
      H₀.hasCanonicalCutoffRecords p₀ δ₀ ρ →
      let H := H₀.toHistory;
      ∀ (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (x : G.terminalRegularOpen) (q Q θ : ℝ) (C Cgrad : ℝ≥0),
      0 < q → q ≤ Q → Q ≤ Qbar → 0 < θ → θ ≤ 1 / 4 → 6 * C * θ ≤ 1 →
      H.time first ≤ s - θ / (4 * Q) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        s - θ / (4 * Q) < H.time j.succ) →
      metricScalarAt L.metric x ≤ Q →
      (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t y →
        ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          |Evolution.Curvature.scalarDifferential G.flow t y v| ≤ Cgrad * G.flow.scalar t y *
            Real.sqrt (G.flow.scalar t y) * Real.sqrt ((G.flow.metric t).inner y v v)) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ y : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q < (H.event j).incoming.flow.scalar t y →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v y) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t y ^ 2) →
      (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t y →
        |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2) →
      let K := riemannianClosedBallOf L.metric x
        (Perelman.CanonicalNeighborhood.localPropagationRadius Cgrad / (2 * Real.sqrt (2 * Q)));
      IsCompact K ∧
      range (H.backwardSurvivorIncomingFootprintMap first last hle G K) = interior K ∧
      ∃ (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.backwardSurvivorIncomingFootprint first last hle G K))
        (hcs : s - θ / (4 * Q) ≤ s),
        (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
          ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
            gflow t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
              (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
                (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
        (∀ t ∈ Icc (H.time last) s,
          gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
        gflow s = localPullMetric L.metric
          (H.backwardSurvivorIncomingFootprintMap first last hle G K)
          (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last hle G K) ∧
        IsSolutionOn ({ metric := gflow } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorIncomingFootprint first last hle G K)) (Analysis.TimeInterval.RealTimeInterval.closed (s - θ / (4 * Q)) s hcs) ∧
        ∀ t ∈ Icc (s - θ / (4 * Q)) s, ∀ z : H.backwardSurvivorIncomingFootprint first last hle G K,
          normSq0S (gflow t) z 4 (metricRm04At (gflow t) z) ≤
            (4 * Real.sqrt 3 * (4 * Q + Phi (16 * Q) + Phi 0)) ^ 2 := by
  obtain ⟨Phi, ε₀, δ₀, hPhi, hε₀, hδ₀, hflow⟩ :=
    exists_uniform_backward_flow_of_canonicalCutoffRecords P g Dbig c ρ (4 * Qbar)
      hDbig hc hρ (by positivity)
  refine ⟨Phi, ε₀, δ₀, hPhi, hε₀, hδ₀, ?_⟩
  intro p₀ hpD hpc hpm hpε H₀ hident hInv H first last hle s G L hinit
    x q Q θ C Cgrad hq hqQ hQQbar hθpos hθ hbudget hroom hcrossTime hx hgradient hderiv hfinal K
  have hQ : 0 < Q := hq.trans_le hqQ
  have hcompact : IsCompact K :=
    L.isCompact_small_ball_of_scalar_derivative_bounds Cgrad C hQ hqQ hgradient hfinal x hx
  refine ⟨hcompact, ?_⟩
  have hscalar : ∀ y ∈ K, metricScalarAt L.metric y ≤ (3 / 2 : ℝ) * (4 * Q) := by
    intro y hy
    have hh := L.scalar_le_on_small_ball_of_gradient_bound Cgrad hQ hqQ hgradient x hx y hy
    linarith
  have hh := hflow p₀ hpD hpc hpm hpε H₀ hident hInv first last hle s G L hinit K
    q (4 * Q) θ C hq (by linarith) (by linarith) hθpos hθ hbudget hroom hcrossTime
    hscalar hderiv (fun y _ => hfinal y.val)
  simpa only [show (4 : ℝ) * (4 * Q) = 16 * Q by ring] using hh

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

end

noncomputable section
open Set Function DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
open DifferentialGeometry.Geometry.Curvature.RicciRestriction
universe u

private theorem exists_stage_covering_time_before
    (H : EventData.ObservedHistory.{u}) (last : Fin (H.eventCount + 1)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ first : Fin (H.eventCount + 1), first ≤ last ∧ H.time first ≤ t ∧
      ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → t < H.time j.succ := by
  by_cases hlast : H.time last ≤ t
  · refine ⟨last,le_rfl,hlast,?_⟩
    intro j hj hnext
    exact False.elim ((not_le_of_gt j.castSucc_lt_succ) (hnext.trans hj))
  · let tH : Icc (0 : ℝ) H.horizon := ⟨t,ht,(not_le.mp hlast).le.trans (H.time_le_horizon_at last)⟩
    have hle : H.activeStage tH ≤ last := by
      apply H.time_strictMono.le_iff_le.mp
      exact (H.activeStage_time_le tH).trans (not_le.mp hlast).le
    refine ⟨H.activeStage tH,hle,H.activeStage_time_le tH,?_⟩
    intro j hj hnext
    have hn : (H.activeStage tH).val < H.eventCount := lt_of_le_of_lt hj j.isLt
    exact (H.activeStage_before_next tH hn).trans_le
      (H.time_strictMono.monotone (show (⟨(H.activeStage tH).val + 1,by omega⟩ : Fin (H.eventCount+1)) ≤ j.succ from
        Nat.succ_le_succ hj))

theorem exists_uniform_backward_ball_flow_of_bounded_terminal_scalar
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (Dbig c ρ q Qbar tau : ℝ) (C Cgrad : ℝ≥0)
    (hDbig : DifferentialGeometry.Geometry.Neck.transitionEnd < Dbig)
    (hc : 0 < c) (hρ : 0 < ρ) (hq : 0 < q) (hqQ : q ≤ Qbar) (htau : 0 < tau) :
    ∃ (Phi : ℝ → ℝ) (ε₀ δ₀ Δ r : ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      0 < ε₀ ∧ 0 < δ₀ ∧ 0 < Δ ∧ Δ ≤ tau ∧ 0 < r ∧
      ∀ p₀ : CutoffParameters, p₀.modelRadius = Dbig → p₀.recenterConstant ≤ c →
        2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ε₀ →
      ∀ H₀ : RetainedCoreHistory.{u}, InitialIdentification P g H₀.toHistory →
      H₀.hasCanonicalCutoffRecords p₀ δ₀ ρ →
      let H := H₀.toHistory;
      ∀ (last : Fin (H.eventCount + 1))
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last → tau ≤ s →
      ∀ x : G.terminalRegularOpen, metricScalarAt L.metric x ≤ Qbar →
      (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t y →
        ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          |Evolution.Curvature.scalarDifferential G.flow t y v| ≤ Cgrad * G.flow.scalar t y *
            Real.sqrt (G.flow.scalar t y) * Real.sqrt ((G.flow.metric t).inner y v v)) →
      (∀ j : Fin H.eventCount, j.succ ≤ last →
        ∀ y : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q < (H.event j).incoming.flow.scalar t y →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v y) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t y ^ 2) →
      (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t y →
        |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2) →
      ∃ (first : Fin (H.eventCount + 1)) (hle : first ≤ last),
      let K := riemannianClosedBallOf L.metric x r;
      IsCompact K ∧
      range (H.backwardSurvivorIncomingFootprintMap first last hle G K) = interior K ∧
      ∃ (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.backwardSurvivorIncomingFootprint first last hle G K))
        (hcs : s - Δ ≤ s),
        (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
          ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
            gflow t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
              (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
                (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
        (∀ t ∈ Icc (H.time last) s,
          gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
        gflow s = localPullMetric L.metric
          (H.backwardSurvivorIncomingFootprintMap first last hle G K)
          (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last hle G K) ∧
        IsSolutionOn ({ metric := gflow } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorIncomingFootprint first last hle G K)) (Analysis.TimeInterval.RealTimeInterval.closed (s - Δ) s hcs) ∧
        ∀ t ∈ Icc (s - Δ) s, ∀ z : H.backwardSurvivorIncomingFootprint first last hle G K,
          normSq0S (gflow t) z 4 (metricRm04At (gflow t) z) ≤
            (4 * Real.sqrt 3 * (4 * Qbar + Phi (16 * Qbar) + Phi 0)) ^ 2 := by
  have hQbar : 0 < Qbar := hq.trans_le hqQ
  obtain ⟨Phi, ε₀, δ₀, hPhi, hε₀, hδ₀, hflow⟩ :=
    exists_uniform_backward_ball_flow_of_canonicalCutoffRecords P g Dbig c ρ Qbar
      hDbig hc hρ hQbar
  let θ := min (1 / 4 : ℝ) (min (1 / (6 * ((C : ℝ) + 1))) (4 * Qbar * tau))
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθquarter : θ ≤ 1 / 4 := min_le_left _ _
  have hθC : θ ≤ 1 / (6 * ((C : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hθtau : θ ≤ 4 * Qbar * tau := (min_le_right _ _).trans (min_le_right _ _)
  have hbudget : 6 * (C : ℝ) * θ ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 6 * ((C : ℝ) + 1))).mp hθC
    nlinarith [C.coe_nonneg]
  let Δ := θ / (4 * Qbar)
  have hΔ : 0 < Δ := div_pos hθ (by positivity)
  have hΔtau : Δ ≤ tau := (div_le_iff₀ (by positivity : 0 < 4 * Qbar)).mpr (by nlinarith)
  let r := localPropagationRadius Cgrad / (2 * Real.sqrt (2 * Qbar))
  have hr : 0 < r := div_pos (localPropagationRadius_pos Cgrad.coe_nonneg) (by positivity)
  refine ⟨Phi, ε₀, δ₀, Δ, r, hPhi, hε₀, hδ₀, hΔ, hΔtau, hr, ?_⟩
  intro p₀ hpD hpc hpm hpε H₀ hident hInv H last s G L hinit hs x hx hgradient hderiv hfinal
  obtain ⟨first, hle, hroom, hcross⟩ := exists_stage_covering_time_before H last
    (show 0 ≤ s - Δ by linarith)
  refine ⟨first, hle, ?_⟩
  exact hflow p₀ hpD hpc hpm hpε H₀ hident hInv first last hle s G L hinit x
    q Qbar θ C Cgrad hq hqQ le_rfl hθ hθquarter hbudget hroom hcross hx hgradient
    (fun j _ hl => hderiv j hl) hfinal

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

end

noncomputable section
open Set Function DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
open DifferentialGeometry.Geometry.Curvature.RicciRestriction
universe u

theorem exists_uniform_backward_flow_of_canonicalCutoffRecords_on_time_window
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (Dbig c ρ Qbar : ℝ) (hDbig : DifferentialGeometry.Geometry.Neck.transitionEnd < Dbig)
    (hc : 0 < c) (hρ : 0 < ρ) (hQbar : 0 < Qbar) :
    ∃ (Phi : ℝ → ℝ) (ε₀ δ₀ : ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      0 < ε₀ ∧ 0 < δ₀ ∧
      ∀ p₀ : CutoffParameters, p₀.modelRadius = Dbig → p₀.recenterConstant ≤ c →
        2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ε₀ →
      ∀ H₀ : RetainedCoreHistory.{u}, InitialIdentification P g H₀.toHistory →
      H₀.hasCanonicalCutoffRecords p₀ δ₀ ρ →
      let H := H₀.toHistory;
      ∀ (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (K : Set G.terminalRegularOpen) (q Q θ : ℝ) (C : ℝ≥0),
      0 < q → q ≤ Q → Q ≤ Qbar → 0 < θ → θ ≤ 1 / 4 → 6 * C * θ ≤ 1 →
      H.time first ≤ s - θ / Q →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        s - θ / Q < H.time j.succ) →
      (∀ x ∈ K, metricScalarAt L.metric x ≤ (3 / 2 : ℝ) * Q) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ y : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          s - θ / Q ≤ t → q < (H.event j).incoming.flow.scalar t y →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v y) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t y ^ 2) →
      (∀ x ∈ K, ∀ t ∈ Ioo (H.time last) s, s - θ / Q ≤ t → q < G.flow.scalar t x.val →
        |derivWithin (fun v => G.flow.scalar v x.val) (Iic t) t| ≤ C * G.flow.scalar t x.val ^ 2) →
      range (H.backwardSurvivorIncomingFootprintMap first last hle G K) = interior K ∧
      ∃ (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.backwardSurvivorIncomingFootprint first last hle G K))
        (hcs : s - θ / Q ≤ s),
        (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
          ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
            gflow t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
              (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
                (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
        (∀ t ∈ Icc (H.time last) s,
          gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
        gflow s = localPullMetric L.metric
          (H.backwardSurvivorIncomingFootprintMap first last hle G K)
          (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last hle G K) ∧
        IsSolutionOn ({ metric := gflow } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorIncomingFootprint first last hle G K)) (Analysis.TimeInterval.RealTimeInterval.closed (s - θ / Q) s hcs) ∧
        ∀ t ∈ Icc (s - θ / Q) s, ∀ z : H.backwardSurvivorIncomingFootprint first last hle G K,
          normSq0S (gflow t) z 4 (metricRm04At (gflow t) z) ≤
            (4 * Real.sqrt 3 * (Q + Phi (4 * Q) + Phi 0)) ^ 2 := by
  obtain ⟨δ₀, hδ₀, hflow⟩ := EventData.ObservedHistory.exists_uniform_backward_flow_of_terminal_scalar_upper_bound_on_time_window
    c ρ Qbar hc hρ hQbar
  obtain ⟨ε₀, hε₀, hcap⟩ := exists_presented_cap_scalar_lower_bound_of_canonical_window Dbig hDbig
  obtain ⟨Phi, hPhi, hpinch⟩ := Surgery.Topology.exists_admissiblePinchingFunction_for_identified_incomingSlabs P g
  refine ⟨Phi, ε₀, δ₀, hPhi, hε₀, hδ₀, ?_⟩
  intro p₀ hpD hpc hpm hpε H₀ hident hInv
  obtain ⟨p, _, hpmodel, hporder, hpaccuracy, hprecenter, records, hcanonical, hδ, hrad⟩ := hInv
  intro H first last hle s G L hinit K q Q θ C hq hqQ hQQbar hθpos hθ hbudget hroom
    hcrossTime hscalar hderiv hfinal
  apply hflow H first last hle s G L hinit K q Q θ C hq hqQ hQQbar hθ hbudget
    hcrossTime hscalar hderiv hfinal p records (hprecenter.trans_le hpc)
    (fun j _ _ => hδ j) (fun j _ _ => hrad j)
  · intro j _ _ b z
    have hh := hcap (H.event j) (fixed := p.fixed) (m := p.modelOrder) (ε := p.modelAccuracy)
    rw [← hpD, ← hpmodel] at hh
    exact hh (hpaccuracy.trans_le hpε) (by omega) ((records j).static b) (hcanonical j b) z
  · exact hroom
  · exact hθpos
  · exact hPhi
  · intro j _ _
    exact hpinch H hident p records j.castSucc (H.time j.succ) (H.event j).incoming (H.event_initial j)
  · exact hpinch H hident p records last s G hinit

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

end

noncomputable section
open Set Function DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
open DifferentialGeometry.Geometry.Curvature.RicciRestriction
universe u

theorem exists_uniform_backward_ball_flow_of_canonicalCutoffRecords_on_time_window
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (Dbig c ρ Qbar : ℝ) (hDbig : DifferentialGeometry.Geometry.Neck.transitionEnd < Dbig)
    (hc : 0 < c) (hρ : 0 < ρ) (hQbar : 0 < Qbar) :
    ∃ (Phi : ℝ → ℝ) (ε₀ δ₀ : ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      0 < ε₀ ∧ 0 < δ₀ ∧
      ∀ p₀ : CutoffParameters, p₀.modelRadius = Dbig → p₀.recenterConstant ≤ c →
        2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ε₀ →
      ∀ H₀ : RetainedCoreHistory.{u}, InitialIdentification P g H₀.toHistory →
      H₀.hasCanonicalCutoffRecords p₀ δ₀ ρ →
      let H := H₀.toHistory;
      ∀ (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (x : G.terminalRegularOpen) (q Q θ : ℝ) (C Cgrad : ℝ≥0),
      0 < q → q ≤ Q → Q ≤ Qbar → 0 < θ → θ ≤ 1 / 4 → 6 * C * θ ≤ 1 →
      H.time first ≤ s - θ / (4 * Q) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        s - θ / (4 * Q) < H.time j.succ) →
      metricScalarAt L.metric x ≤ Q →
      (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, s - θ / (4 * Q) ≤ t → q < G.flow.scalar t y →
        ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          |Evolution.Curvature.scalarDifferential G.flow t y v| ≤ Cgrad * G.flow.scalar t y *
            Real.sqrt (G.flow.scalar t y) * Real.sqrt ((G.flow.metric t).inner y v v)) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ y : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          s - θ / (4 * Q) ≤ t → q < (H.event j).incoming.flow.scalar t y →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v y) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t y ^ 2) →
      (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, s - θ / (4 * Q) ≤ t → q < G.flow.scalar t y →
        |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2) →
      let K := riemannianClosedBallOf L.metric x
        (Perelman.CanonicalNeighborhood.localPropagationRadius Cgrad / (2 * Real.sqrt (2 * Q)));
      IsCompact K ∧
      range (H.backwardSurvivorIncomingFootprintMap first last hle G K) = interior K ∧
      ∃ (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.backwardSurvivorIncomingFootprint first last hle G K))
        (hcs : s - θ / (4 * Q) ≤ s),
        (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
          ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
            gflow t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
              (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
                (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
        (∀ t ∈ Icc (H.time last) s,
          gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
        gflow s = localPullMetric L.metric
          (H.backwardSurvivorIncomingFootprintMap first last hle G K)
          (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last hle G K) ∧
        IsSolutionOn ({ metric := gflow } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorIncomingFootprint first last hle G K)) (Analysis.TimeInterval.RealTimeInterval.closed (s - θ / (4 * Q)) s hcs) ∧
        ∀ t ∈ Icc (s - θ / (4 * Q)) s, ∀ z : H.backwardSurvivorIncomingFootprint first last hle G K,
          normSq0S (gflow t) z 4 (metricRm04At (gflow t) z) ≤
            (4 * Real.sqrt 3 * (4 * Q + Phi (16 * Q) + Phi 0)) ^ 2 := by
  obtain ⟨Phi, ε₀, δ₀, hPhi, hε₀, hδ₀, hflow⟩ :=
    exists_uniform_backward_flow_of_canonicalCutoffRecords_on_time_window P g Dbig c ρ (4 * Qbar)
      hDbig hc hρ (by positivity)
  refine ⟨Phi, ε₀, δ₀, hPhi, hε₀, hδ₀, ?_⟩
  intro p₀ hpD hpc hpm hpε H₀ hident hInv H first last hle s G L hinit
    x q Q θ C Cgrad hq hqQ hQQbar hθpos hθ hbudget hroom hcrossTime hx hgradient hderiv hfinal K
  have hQ : 0 < Q := hq.trans_le hqQ
  have hcompact : IsCompact K :=
    L.isCompact_small_ball_of_gradient_bound_on_time_window Cgrad hQ hqQ
      (by linarith [div_pos hθpos (show 0 < 4 * Q by positivity)]) hgradient x hx
  refine ⟨hcompact, ?_⟩
  have hscalar : ∀ y ∈ K, metricScalarAt L.metric y ≤ (3 / 2 : ℝ) * (4 * Q) := by
    intro y hy
    have hh := L.scalar_le_on_small_ball_of_gradient_bound_on_time_window Cgrad hQ hqQ
      (by linarith [div_pos hθpos (show 0 < 4 * Q by positivity)]) hgradient x hx y hy
    linarith
  have hh := hflow p₀ hpD hpc hpm hpε H₀ hident hInv first last hle s G L hinit K
    q (4 * Q) θ C hq (by linarith) (by linarith) hθpos hθ hbudget hroom hcrossTime
    hscalar hderiv (fun y _ => hfinal y.val)
  simpa only [show (4 : ℝ) * (4 * Q) = 16 * Q by ring] using hh

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

end

noncomputable section
open Set Function DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
open DifferentialGeometry.Geometry.Curvature.RicciRestriction
universe u

theorem exists_uniform_backward_ball_flow_with_stage_bounds
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (Dbig c ρ q Qbar tau : ℝ) (C Cgrad : ℝ≥0)
    (hDbig : DifferentialGeometry.Geometry.Neck.transitionEnd < Dbig)
    (hc : 0 < c) (hρ : 0 < ρ) (hq : 0 < q) (hqQ : q ≤ Qbar) (htau : 0 < tau) :
    ∃ (Phi : ℝ → ℝ) (ε₀ δ₀ Δ r : ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      0 < ε₀ ∧ 0 < δ₀ ∧ 0 < Δ ∧ Δ ≤ tau ∧ 0 < r ∧
      ∀ p₀ : CutoffParameters, p₀.modelRadius = Dbig → p₀.recenterConstant ≤ c →
        2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ε₀ →
      ∀ H₀ : RetainedCoreHistory.{u}, InitialIdentification P g H₀.toHistory →
      H₀.hasCanonicalCutoffRecords p₀ δ₀ ρ →
      let H := H₀.toHistory;
      ∀ (last : Fin (H.eventCount + 1))
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last → tau ≤ s →
      ∀ x : G.terminalRegularOpen, metricScalarAt L.metric x ≤ Qbar →
      (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, s - Δ ≤ t → q < G.flow.scalar t y →
        ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          |Evolution.Curvature.scalarDifferential G.flow t y v| ≤ Cgrad * G.flow.scalar t y *
            Real.sqrt (G.flow.scalar t y) * Real.sqrt ((G.flow.metric t).inner y v v)) →
      (∀ j : Fin H.eventCount, j.succ ≤ last →
        ∀ y : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          s - Δ ≤ t → q < (H.event j).incoming.flow.scalar t y →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v y) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t y ^ 2) →
      (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, s - Δ ≤ t → q < G.flow.scalar t y →
        |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2) →
      ∃ (first : Fin (H.eventCount + 1)) (hle : first ≤ last),
      H.time first ≤ s - Δ ∧
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → s - Δ < H.time j.succ) ∧
      let K := riemannianClosedBallOf L.metric x r;
      IsCompact K ∧
      range (H.backwardSurvivorIncomingFootprintMap first last hle G K) = interior K ∧
      ∃ (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.backwardSurvivorIncomingFootprint first last hle G K))
        (hcs : s - Δ ≤ s),
        (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
          ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
            gflow t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
              (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
                (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
        (∀ t ∈ Icc (H.time last) s,
          gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
        gflow s = localPullMetric L.metric
          (H.backwardSurvivorIncomingFootprintMap first last hle G K)
          (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last hle G K) ∧
        IsSolutionOn ({ metric := gflow } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorIncomingFootprint first last hle G K)) (Analysis.TimeInterval.RealTimeInterval.closed (s - Δ) s hcs) ∧
        ∀ t ∈ Icc (s - Δ) s, ∀ z : H.backwardSurvivorIncomingFootprint first last hle G K,
          normSq0S (gflow t) z 4 (metricRm04At (gflow t) z) ≤
            (4 * Real.sqrt 3 * (4 * Qbar + Phi (16 * Qbar) + Phi 0)) ^ 2 := by
  have hQbar : 0 < Qbar := hq.trans_le hqQ
  obtain ⟨Phi, ε₀, δ₀, hPhi, hε₀, hδ₀, hflow⟩ :=
    exists_uniform_backward_ball_flow_of_canonicalCutoffRecords_on_time_window P g Dbig c ρ Qbar
      hDbig hc hρ hQbar
  let θ := min (1 / 4 : ℝ) (min (1 / (6 * ((C : ℝ) + 1))) (4 * Qbar * tau))
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθquarter : θ ≤ 1 / 4 := min_le_left _ _
  have hθC : θ ≤ 1 / (6 * ((C : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hθtau : θ ≤ 4 * Qbar * tau := (min_le_right _ _).trans (min_le_right _ _)
  have hbudget : 6 * (C : ℝ) * θ ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 6 * ((C : ℝ) + 1))).mp hθC
    nlinarith [C.coe_nonneg]
  let Δ := θ / (4 * Qbar)
  have hΔ : 0 < Δ := div_pos hθ (by positivity)
  have hΔtau : Δ ≤ tau := (div_le_iff₀ (by positivity : 0 < 4 * Qbar)).mpr (by nlinarith)
  let r := localPropagationRadius Cgrad / (2 * Real.sqrt (2 * Qbar))
  have hr : 0 < r := div_pos (localPropagationRadius_pos Cgrad.coe_nonneg) (by positivity)
  refine ⟨Phi, ε₀, δ₀, Δ, r, hPhi, hε₀, hδ₀, hΔ, hΔtau, hr, ?_⟩
  intro p₀ hpD hpc hpm hpε H₀ hident hInv H last s G L hinit hs x hx hgradient hderiv hfinal
  obtain ⟨first, hle, hroom, hcross⟩ := exists_stage_covering_time_before H last
    (show 0 ≤ s - Δ by linarith)
  refine ⟨first, hle, hroom, hcross, ?_⟩
  exact hflow p₀ hpD hpc hpm hpε H₀ hident hInv first last hle s G L hinit x
    q Qbar θ C Cgrad hq hqQ le_rfl hθ hθquarter hbudget hroom hcross hx hgradient
    (fun j _ hl => hderiv j hl) hfinal

theorem exists_uniform_backward_ball_flow_of_bounded_terminal_scalar_on_time_window
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (Dbig c ρ q Qbar tau : ℝ) (C Cgrad : ℝ≥0)
    (hDbig : DifferentialGeometry.Geometry.Neck.transitionEnd < Dbig)
    (hc : 0 < c) (hρ : 0 < ρ) (hq : 0 < q) (hqQ : q ≤ Qbar) (htau : 0 < tau) :
    ∃ (Phi : ℝ → ℝ) (ε₀ δ₀ Δ r : ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      0 < ε₀ ∧ 0 < δ₀ ∧ 0 < Δ ∧ Δ ≤ tau ∧ 0 < r ∧
      ∀ p₀ : CutoffParameters, p₀.modelRadius = Dbig → p₀.recenterConstant ≤ c →
        2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ε₀ →
      ∀ H₀ : RetainedCoreHistory.{u}, InitialIdentification P g H₀.toHistory →
      H₀.hasCanonicalCutoffRecords p₀ δ₀ ρ →
      let H := H₀.toHistory;
      ∀ (last : Fin (H.eventCount + 1))
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last → tau ≤ s →
      ∀ x : G.terminalRegularOpen, metricScalarAt L.metric x ≤ Qbar →
      (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, s - Δ ≤ t → q < G.flow.scalar t y →
        ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          |Evolution.Curvature.scalarDifferential G.flow t y v| ≤ Cgrad * G.flow.scalar t y *
            Real.sqrt (G.flow.scalar t y) * Real.sqrt ((G.flow.metric t).inner y v v)) →
      (∀ j : Fin H.eventCount, j.succ ≤ last →
        ∀ y : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          s - Δ ≤ t → q < (H.event j).incoming.flow.scalar t y →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v y) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t y ^ 2) →
      (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, s - Δ ≤ t → q < G.flow.scalar t y →
        |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2) →
      ∃ (first : Fin (H.eventCount + 1)) (hle : first ≤ last),
      let K := riemannianClosedBallOf L.metric x r;
      IsCompact K ∧
      range (H.backwardSurvivorIncomingFootprintMap first last hle G K) = interior K ∧
      ∃ (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.backwardSurvivorIncomingFootprint first last hle G K))
        (hcs : s - Δ ≤ s),
        (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
          ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
            gflow t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
              (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
                (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
        (∀ t ∈ Icc (H.time last) s,
          gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
        gflow s = localPullMetric L.metric
          (H.backwardSurvivorIncomingFootprintMap first last hle G K)
          (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last hle G K) ∧
        IsSolutionOn ({ metric := gflow } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorIncomingFootprint first last hle G K)) (Analysis.TimeInterval.RealTimeInterval.closed (s - Δ) s hcs) ∧
        ∀ t ∈ Icc (s - Δ) s, ∀ z : H.backwardSurvivorIncomingFootprint first last hle G K,
          normSq0S (gflow t) z 4 (metricRm04At (gflow t) z) ≤
            (4 * Real.sqrt 3 * (4 * Qbar + Phi (16 * Qbar) + Phi 0)) ^ 2 := by
  obtain ⟨Phi, ε₀, δ₀, Δ, r, hPhi, hε₀, hδ₀, hΔ, hΔtau, hr, hflow⟩ :=
    exists_uniform_backward_ball_flow_with_stage_bounds P g Dbig c ρ q Qbar tau C Cgrad
      hDbig hc hρ hq hqQ htau
  refine ⟨Phi, ε₀, δ₀, Δ, r, hPhi, hε₀, hδ₀, hΔ, hΔtau, hr, ?_⟩
  intro p₀ hpD hpc hpm hpε H₀ hident hInv H last s G L hinit hs x hx hgradient hderiv hfinal
  obtain ⟨first, hle, _, _, hrest⟩ :=
    hflow p₀ hpD hpc hpm hpε H₀ hident hInv last s G L hinit hs x hx hgradient hderiv hfinal
  exact ⟨first, hle, hrest⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

end

noncomputable section
open Set Function DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature.RicciRestriction
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
universe u

private theorem test_radius_bounds {r Δ B : ℝ} (hr : 0 < r) (hΔ : 0 < Δ) (hB : 0 ≤ B) :
    let rt := min (r / 8) (min (Real.sqrt Δ / 4) ((Real.sqrt (B + 1))⁻¹ / 4))
    0 < rt ∧ rt < r ∧ rt ^ 2 ≤ Δ ∧ rt ^ 4 * B ^ 2 ≤ 1 := by
  dsimp only
  let rt := min (r / 8) (min (Real.sqrt Δ / 4) ((Real.sqrt (B + 1))⁻¹ / 4))
  have hrt : 0 < rt := by dsimp [rt]; positivity
  have hrr : rt ≤ r / 8 := min_le_left _ _
  have htΔ : rt ≤ Real.sqrt Δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have htB : rt ≤ (Real.sqrt (B + 1))⁻¹ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hsqΔ : rt ^ 2 ≤ Δ := by
    have hsq := Real.sq_sqrt hΔ.le
    nlinarith [Real.sqrt_nonneg Δ]
  have hroot : 0 < Real.sqrt (B + 1) := Real.sqrt_pos.mpr (by linarith)
  have hprod : rt * Real.sqrt (B + 1) ≤ 1 / 4 := by
    have hm := mul_le_mul_of_nonneg_right htB hroot.le
    have heq : ((Real.sqrt (B + 1))⁻¹ / 4) * Real.sqrt (B + 1) = (1 / 4 : ℝ) := by
      field_simp
    rwa [heq] at hm
  have hsq : rt ^ 2 * B ≤ 1 := by
    have hb := Real.sq_sqrt (by linarith : 0 ≤ B + 1)
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ rt * Real.sqrt (B + 1)) hprod 2
    nlinarith [sq_nonneg rt]
  have hsq2 := pow_le_pow_left₀ (by positivity : 0 ≤ rt ^ 2 * B) hsq 2
  exact ⟨hrt,by linarith,hsqΔ,by nlinarith only [hsq2]⟩

theorem exists_uniform_ordinary_backward_ball_flow
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (Dbig c ρ q Qbar tau : ℝ) (C Cgrad : ℝ≥0)
    (hDbig : DifferentialGeometry.Geometry.Neck.transitionEnd < Dbig)
    (hc : 0 < c) (hρ : 0 < ρ) (hq : 0 < q) (hqQ : q ≤ Qbar) (htau : 0 < tau) :
    ∃ (Phi : ℝ → ℝ) (ε₀ δ₀ Δ r rtest : ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      0 < ε₀ ∧ 0 < δ₀ ∧ 0 < Δ ∧ Δ ≤ tau ∧ 0 < r ∧ 0 < rtest ∧ rtest < r ∧
      rtest ^ 2 ≤ Δ ∧
      rtest ^ 4 * (4 * Real.sqrt 3 * (4 * Qbar + Phi (16 * Qbar) + Phi 0)) ^ 2 ≤ 1 ∧
      ∀ p₀ : CutoffParameters, p₀.modelRadius = Dbig → p₀.recenterConstant ≤ c →
        2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ε₀ →
      ∀ H₀ : RetainedCoreHistory.{u}, InitialIdentification P g H₀.toHistory →
      H₀.hasCanonicalCutoffRecords p₀ δ₀ ρ →
      let H := H₀.toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (ht : H.time (H.activeStage t) < (t : ℝ)), tau ≤ t →
      ∀ x : (H.stageAt t).Carrier, metricScalarAt (H.stageMetric (H.activeStage t) t) x ≤ Qbar →
      (∀ y : (H.stageAt t).Carrier, ∀ v ∈ Ioo (H.time (H.activeStage t)) t,
        (t : ℝ) - Δ ≤ v → q < (H.closedPrefixAt t ht).flow.scalar v y →
        ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          |Evolution.Curvature.scalarDifferential (H.closedPrefixAt t ht).flow v y w| ≤
            Cgrad * (H.closedPrefixAt t ht).flow.scalar v y *
              Real.sqrt ((H.closedPrefixAt t ht).flow.scalar v y) *
                Real.sqrt (((H.closedPrefixAt t ht).flow.metric v).inner y w w)) →
      (∀ j : Fin H.eventCount, j.succ ≤ H.activeStage t →
        ∀ y : (H.stage j.castSucc).Carrier, ∀ v ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          (t : ℝ) - Δ ≤ v → q < (H.event j).incoming.flow.scalar v y →
          |derivWithin (fun w => (H.event j).incoming.flow.scalar w y) (Iic v) v| ≤
            C * (H.event j).incoming.flow.scalar v y ^ 2) →
      (∀ y : (H.stageAt t).Carrier, ∀ v ∈ Ioo (H.time (H.activeStage t)) t,
        (t : ℝ) - Δ ≤ v → q < metricScalarAt (H.stageMetric (H.activeStage t) v) y →
        |derivWithin (fun w => metricScalarAt (H.stageMetric (H.activeStage t) w) y) (Iic v) v| ≤
          C * metricScalarAt (H.stageMetric (H.activeStage t) v) y ^ 2) →
      let S := H.closedPrefixAt t ht;
      let G := S.restrictIncoming le_rfl S.lt le_rfl;
      let L := S.endpointTerminalLimitMetric (H.stageAt t);
      ∃ (xL : G.terminalRegularOpen), xL.val = x ∧
      ∃ (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t),
      H.time first ≤ (t : ℝ) - Δ ∧
      let K := riemannianClosedBallOf L.metric xL r;
      IsCompact K ∧
      range (H.backwardSurvivorIncomingFootprintMap first (H.activeStage t) hle G K) = interior K ∧
      ∃ (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K))
        (hcs : (t : ℝ) - Δ ≤ t),
        (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ H.activeStage t),
          ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
            gflow v = ((H.backwardSurvivorSlabMetric first (H.activeStage t) hle j hf hl v).restrictOpen
              (H.backwardSurvivorIncomingDomain first (H.activeStage t) hle G)).restrictOpen
                (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K)) ∧
        (∀ v ∈ Icc (H.time (H.activeStage t)) t,
          gflow v = (H.backwardSurvivorIncomingMetric first (H.activeStage t) hle G L v).restrictOpen
            (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K)) ∧
        gflow t = localPullMetric L.metric
          (H.backwardSurvivorIncomingFootprintMap first (H.activeStage t) hle G K)
          (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first (H.activeStage t) hle G K) ∧
        IsSolutionOn ({ metric := gflow } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K)) (Analysis.TimeInterval.RealTimeInterval.closed ((t : ℝ) - Δ) t hcs) ∧
        (∀ v ∈ Icc ((t : ℝ) - Δ) t, ∀ z : H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K,
          normSq0S (gflow v) z 4 (metricRm04At (gflow v) z) ≤
            (4 * Real.sqrt 3 * (4 * Qbar + Phi (16 * Qbar) + Phi 0)) ^ 2) ∧
        let f : H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K →
            (H.stageAt t).Carrier := fun z =>
          (H.backwardSurvivorIncomingFootprintMap first (H.activeStage t) hle G K z).val;
        ∃ hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f,
          Function.Injective f ∧ gflow t = localPullMetric (H.stageMetric (H.activeStage t) t) f hf ∧
          riemannianBallOf (H.stageMetric (H.activeStage t) t) x rtest ⊆ range f ∧
          H.isParabolicallyRmControlledBall t x rtest := by
  obtain ⟨Phi, ε₀, δ₀, Δ, r, hPhi, hε₀, hδ₀, hΔ, hΔtau, hr, hflow⟩ :=
    exists_uniform_backward_ball_flow_with_stage_bounds P g Dbig c ρ q Qbar tau C Cgrad
      hDbig hc hρ hq hqQ htau
  let B := 4 * Real.sqrt 3 * (4 * Qbar + Phi (16 * Qbar) + Phi 0)
  have hB : 0 ≤ B := by have := hq.trans_le hqQ; have := hPhi.pos (16 * Qbar); have := hPhi.pos 0; dsimp [B]; positivity
  let rtest := min (r / 8) (min (Real.sqrt Δ / 4) ((Real.sqrt (B + 1))⁻¹ / 4))
  obtain ⟨hrt,hrr,htΔ,htB⟩ := test_radius_bounds hr hΔ hB
  refine ⟨Phi,ε₀,δ₀,Δ,r,rtest,hPhi,hε₀,hδ₀,hΔ,hΔtau,hr,hrt,hrr,htΔ,htB,?_⟩
  intro p₀ hpD hpc hpm hpε H₀ hident hInv H t ht htau x hx hgrad hderiv hfinal S G L
  have hregular : G.terminalRegularRegion = univ := S.terminalRegularRegion_eq_univ (H.stageAt t)
  have hclosed : IsClosed (G.terminalRegularOpen : Set (H.stageAt t).Carrier) := by
    change IsClosed G.terminalRegularRegion
    rw [hregular]
    exact isClosed_univ
  let xL : G.terminalRegularOpen := ⟨x, by change x ∈ G.terminalRegularRegion; rw [hregular]; trivial⟩
  have hGmetric (v : ℝ) : G.flow.metric v = H.stageMetric (H.activeStage t) v :=
    H.closedPrefixAt_metric t ht v
  have hGscalar (v : ℝ) (y : (H.stageAt t).Carrier) : G.flow.scalar v y = metricScalarAt (H.stageMetric (H.activeStage t) v) y := by
    change metricScalarAt (G.flow.metric v) y = _
    rw [hGmetric]
  have hLmetric : L.metric = (H.stageMetric (H.activeStage t) t).restrictOpen G.terminalRegularOpen := by
    change (S.flow.metric t).restrictOpen _ = _
    rw [H.closedPrefixAt_metric]
  have hxL : metricScalarAt L.metric xL ≤ Qbar := by
    rw [hLmetric, metricScalarAt_restrictOpen]
    exact hx
  have hgradG : ∀ y : (H.stageAt t).Carrier, ∀ v ∈ Ioo (H.time (H.activeStage t)) t,
      (t : ℝ) - Δ ≤ v → q < G.flow.scalar v y → ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
      |Evolution.Curvature.scalarDifferential G.flow v y w| ≤ Cgrad * G.flow.scalar v y * Real.sqrt (G.flow.scalar v y) *
        Real.sqrt ((G.flow.metric v).inner y w w) := hgrad
  have hfinalG : ∀ y : (H.stageAt t).Carrier, ∀ v ∈ Ioo (H.time (H.activeStage t)) t,
      (t : ℝ) - Δ ≤ v → q < G.flow.scalar v y →
      |derivWithin (fun w => G.flow.scalar w y) (Iic v) v| ≤ C * G.flow.scalar v y ^ 2 := by
    intro y v hv hvΔ hy
    simpa only [hGscalar] using hfinal y v hv hvΔ (by rwa [hGscalar] at hy)
  obtain ⟨first,hle,hroom,hcross,hK,hrange,gflow,hcs,hslabs,hlast,hterminal,hsol,hcurv⟩ :=
    hflow p₀ hpD hpc hpm hpε H₀ hident hInv (H.activeStage t) t G L
      (H.closedPrefixAt_initial t ht) htau xL hxL hgradG hderiv hfinalG
  let K := riemannianClosedBallOf L.metric xL r
  have hball : riemannianBallOf (H.stageMetric (H.activeStage t) t) x rtest ⊆
      range (fun z : H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K =>
        (H.backwardSurvivorIncomingFootprintMap first (H.activeStage t) hle G K z).val) := by
    intro y hy
    have heq := riemannianBallOf_eq_image_restrictOpen_of_isClosed
      (H.stageMetric (H.activeStage t) t) G.terminalRegularOpen hclosed xL rtest
    change y ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) xL.val rtest at hy
    rw [heq, ← hLmetric] at hy
    obtain ⟨yL,hyL,rfl⟩ := hy
    have hyint : yL ∈ interior K := by
      apply Geometry.Metric.riemannianBallOf_subset_interior_riemannianClosedBallOf L.metric xL r
      exact (show riemannianEDistOf L.metric xL yL < ENNReal.ofReal rtest from hyL).trans_le
        (ENNReal.ofReal_le_ofReal hrr.le)
    obtain ⟨z,hz⟩ := (hrange ▸ hyint : yL ∈ range (H.backwardSurvivorIncomingFootprintMap first (H.activeStage t) hle G K))
    exact ⟨z,congrArg Subtype.val hz⟩
  let F := H.backwardSurvivorIncomingFootprintMap first (H.activeStage t) hle G K
  have hF := H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first (H.activeStage t) hle G K
  let f : H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K → (H.stageAt t).Carrier :=
    Subtype.val ∘ F
  have hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) G.terminalRegularOpen) hF
  have hinj : Function.Injective f :=
    Subtype.val_injective.comp (H.backwardSurvivorIncomingFootprintMap_injective first (H.activeStage t) hle G K)
  have hstageTerminal : gflow t = localPullMetric (H.stageMetric (H.activeStage t) t) f hf := by
    calc
      gflow t = localPullMetric L.metric F hF := hterminal
      _ = localPullMetric ((H.stageMetric (H.activeStage t) t).restrictOpen G.terminalRegularOpen) F hF :=
        congrArg (fun h => localPullMetric h F hF) hLmetric
      _ = _ := by
        rw [← localPullMetric_subtype_val]
        exact localPullMetric_comp _ Subtype.val F _ hF hf
  refine ⟨xL,rfl,first,hle,hroom,hK,hrange,gflow,hcs,hslabs,hlast,hterminal,hsol,hcurv,hf,hinj,hstageTerminal,hball,?_⟩
  exact H.isParabolicallyRmControlledBall_of_closedPrefixAt_incomingFootprint t ht first hle K gflow
    hslabs hlast x rtest Δ (B^2) hrt htΔ hroom hball hcurv htB

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

end

noncomputable section
open Set Function DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature.RicciRestriction DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
universe u

theorem incoming_footprint_sigmaCompact (H : EventData.ObservedHistory.{u}) (first last : Fin (H.eventCount + 1))
    (hle : first ≤ last) {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s)
    (K : Set G.terminalRegularOpen) :
    SigmaCompactSpace (H.backwardSurvivorIncomingFootprint first last hle G K) := by
  let : SigmaCompactSpace (H.backwardSurvivorDomain first last hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorDomain first last hle).isOpen)
  let : SigmaCompactSpace (H.backwardSurvivorIncomingDomain first last hle G) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G).isOpen)
  exact isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingFootprint first last hle G K).isOpen)

theorem exists_uniform_ordinary_backward_patch_volume_and_action
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (Dbig c ρ q Qbar tau κ epsTest : ℝ) (C Cgrad : ℝ≥0)
    (hDbig : DifferentialGeometry.Geometry.Neck.transitionEnd < Dbig)
    (hc : 0 < c) (hρ : 0 < ρ) (hq : 0 < q) (hqQ : q ≤ Qbar) (htau : 0 < tau) (hκ : 0 < κ) (hepsTest : 0 < epsTest) :
    ∃ (Phi : ℝ → ℝ) (ε₀ δ₀ Δ r rtest rpatch : ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      0 < ε₀ ∧ 0 < δ₀ ∧ 0 < Δ ∧ Δ ≤ tau ∧ 0 < r ∧ 0 < rtest ∧ rtest < r ∧
      0 < rpatch ∧ rpatch < rtest ∧ rpatch ≤ epsTest ∧ rpatch ^ 2 ≤ Δ ∧
      rtest ^ 2 ≤ Δ ∧
      rtest ^ 4 * (4 * Real.sqrt 3 * (4 * Qbar + Phi (16 * Qbar) + Phi 0)) ^ 2 ≤ 1 ∧
      ∀ p₀ : CutoffParameters, p₀.modelRadius = Dbig → p₀.recenterConstant ≤ c →
        2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ε₀ →
      ∀ H₀ : RetainedCoreHistory.{u}, InitialIdentification P g H₀.toHistory →
      H₀.hasCanonicalCutoffRecords p₀ δ₀ ρ →
      let H := H₀.toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (ht : H.time (H.activeStage t) < (t : ℝ)), tau ≤ t →
      ∀ x : (H.stageAt t).Carrier, metricScalarAt (H.stageMetric (H.activeStage t) t) x ≤ Qbar →
      (∀ y : (H.stageAt t).Carrier, ∀ v ∈ Ioo (H.time (H.activeStage t)) t,
        (t : ℝ) - Δ ≤ v → q < (H.closedPrefixAt t ht).flow.scalar v y →
        ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          |Evolution.Curvature.scalarDifferential (H.closedPrefixAt t ht).flow v y w| ≤
            Cgrad * (H.closedPrefixAt t ht).flow.scalar v y *
              Real.sqrt ((H.closedPrefixAt t ht).flow.scalar v y) *
                Real.sqrt (((H.closedPrefixAt t ht).flow.metric v).inner y w w)) →
      (∀ j : Fin H.eventCount, j.succ ≤ H.activeStage t →
        ∀ y : (H.stage j.castSucc).Carrier, ∀ v ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          (t : ℝ) - Δ ≤ v → q < (H.event j).incoming.flow.scalar v y →
          |derivWithin (fun w => (H.event j).incoming.flow.scalar w y) (Iic v) v| ≤
            C * (H.event j).incoming.flow.scalar v y ^ 2) →
      (∀ y : (H.stageAt t).Carrier, ∀ v ∈ Ioo (H.time (H.activeStage t)) t,
        (t : ℝ) - Δ ≤ v → q < metricScalarAt (H.stageMetric (H.activeStage t) v) y →
        |derivWithin (fun w => metricScalarAt (H.stageMetric (H.activeStage t) w) y) (Iic v) v| ≤
          C * metricScalarAt (H.stageMetric (H.activeStage t) v) y ^ 2) →
      (∀ ρ' : ℝ, 0 < ρ' → ρ' ≤ epsTest → H.isParabolicallyRmControlledBall t x ρ' →
        ENNReal.ofReal κ * ENNReal.ofReal ρ' ^ 3 ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier (H.stageMetric (H.activeStage t) t)
            (riemannianBallOf (H.stageMetric (H.activeStage t) t) x ρ')) →
      let S := H.closedPrefixAt t ht;
      let G := S.restrictIncoming le_rfl S.lt le_rfl;
      let L := S.endpointTerminalLimitMetric (H.stageAt t);
      ∃ (xL : G.terminalRegularOpen), xL.val = x ∧
      ∃ (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t),
      H.time first ≤ (t : ℝ) - Δ ∧
      let K := riemannianClosedBallOf L.metric xL r;
      IsCompact K ∧
      range (H.backwardSurvivorIncomingFootprintMap first (H.activeStage t) hle G K) = interior K ∧
      ∃ (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K))
        (hcs : (t : ℝ) - Δ ≤ t),
        (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ H.activeStage t),
          ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
            gflow v = ((H.backwardSurvivorSlabMetric first (H.activeStage t) hle j hf hl v).restrictOpen
              (H.backwardSurvivorIncomingDomain first (H.activeStage t) hle G)).restrictOpen
                (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K)) ∧
        (∀ v ∈ Icc (H.time (H.activeStage t)) t,
          gflow v = (H.backwardSurvivorIncomingMetric first (H.activeStage t) hle G L v).restrictOpen
            (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K)) ∧
        gflow t = localPullMetric L.metric
          (H.backwardSurvivorIncomingFootprintMap first (H.activeStage t) hle G K)
          (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first (H.activeStage t) hle G K) ∧
        IsSolutionOn ({ metric := gflow } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K)) (Analysis.TimeInterval.RealTimeInterval.closed ((t : ℝ) - Δ) t hcs) ∧
        (∀ v ∈ Icc ((t : ℝ) - Δ) t, ∀ z : H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K,
          normSq0S (gflow v) z 4 (metricRm04At (gflow v) z) ≤
            (4 * Real.sqrt 3 * (4 * Qbar + Phi (16 * Qbar) + Phi 0)) ^ 2) ∧
        let f : H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K →
            (H.stageAt t).Carrier := fun z =>
          (H.backwardSurvivorIncomingFootprintMap first (H.activeStage t) hle G K z).val;
        ∃ hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f,
          Function.Injective f ∧ gflow t = localPullMetric (H.stageMetric (H.activeStage t) t) f hf ∧
          riemannianBallOf (H.stageMetric (H.activeStage t) t) x rtest ⊆ range f ∧
          H.isParabolicallyRmControlledBall t x rtest ∧
          let _ : SigmaCompactSpace (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K) :=
            incoming_footprint_sigmaCompact H first (H.activeStage t) hle G K;
          let Sflow : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
              (M := H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K) := { metric := gflow };
          let B := 4 * Real.sqrt 3 * (4 * Qbar + Phi (16 * Qbar) + Phi 0);
          ∃ p : H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K,
            f p = x ∧
            let V := riemannianBallOf (gflow t) p rpatch;
            IsOpen V ∧ f '' V = riemannianBallOf (H.stageMetric (H.activeStage t) t) x rpatch ∧
            0 < Real.exp (-27 * B * rpatch ^ 2) * κ ∧
            ENNReal.ofReal (Real.exp (-27 * B * rpatch ^ 2) * κ) * ENNReal.ofReal rpatch ^ 3 ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
                (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K)
                (gflow ((t : ℝ) - rpatch ^ 2)) V ∧
            ∀ T Emax : ℝ, (t : ℝ) ≤ T → T - t + rpatch ^ 2 ≤ Emax → ∀ q' ∈ V,
              ∃ α : ℝ → H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K,
                ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ α ∧
                α (Real.sqrt (T - t)) = p ∧ α (Real.sqrt (T - t + rpatch ^ 2)) = q' ∧
                MapsTo α (Icc (Real.sqrt (T - t)) (Real.sqrt (T - t + rpatch ^ 2)))
                  (riemannianClosedBallOf (gflow t) p rpatch) ∧
                Perelman.lRegularizedAction Sflow T α (Real.sqrt (T - t))
                  (Real.sqrt (T - t + rpatch ^ 2)) ≤
                    (Real.exp (18 * B * Δ) + 18 * B * rpatch ^ 2) * Real.sqrt Emax := by
  obtain ⟨Phi,ε₀,δ₀,Δ,r,rtest,hPhi,hε₀,hδ₀,hΔ,hΔtau,hr,hrt,hrr,htΔ,htB,hflow⟩ :=
    exists_uniform_ordinary_backward_ball_flow P g Dbig c ρ q Qbar tau C Cgrad
      hDbig hc hρ hq hqQ htau
  let rpatch := min (rtest / 2) epsTest
  have hrpatch : 0 < rpatch := lt_min (half_pos hrt) hepsTest
  have hrpt : rpatch < rtest := (min_le_left _ _).trans_lt (half_lt_self hrt)
  have hrpeps : rpatch ≤ epsTest := min_le_right _ _
  have hrpΔ : rpatch ^ 2 ≤ Δ := (pow_le_pow_left₀ hrpatch.le hrpt.le 2).trans htΔ
  refine ⟨Phi,ε₀,δ₀,Δ,r,rtest,rpatch,hPhi,hε₀,hδ₀,hΔ,hΔtau,hr,hrt,hrr,
    hrpatch,hrpt,hrpeps,hrpΔ,htΔ,htB,?_⟩
  intro p₀ hpD hpc hpm hpε H₀ hident hInv H t ht htau x hx hgrad hderiv hfinal hNC S G L
  obtain ⟨xL,hxL,first,hle,hroom,hK,hrange,gflow,hcs,hslabs,hlast,hterminal,hsol,hcurv,
    hf,hinj,hstageTerminal,hball,htest⟩ :=
    hflow p₀ hpD hpc hpm hpε H₀ hident hInv t ht htau x hx hgrad hderiv hfinal
  let K := riemannianClosedBallOf L.metric xL r
  let F := H.backwardSurvivorIncomingFootprintMap first (H.activeStage t) hle G K
  let f : H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K → (H.stageAt t).Carrier :=
    fun z => (F z).val
  let Sflow : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K) := { metric := gflow }
  let B := 4 * Real.sqrt 3 * (4 * Qbar + Phi (16 * Qbar) + Phi 0)
  have hB : 0 ≤ B := by
    have := hq.trans_le hqQ
    have := hPhi.pos (16 * Qbar)
    have := hPhi.pos 0
    dsimp [B]
    positivity
  let _ : SigmaCompactSpace (H.backwardSurvivorIncomingFootprint first (H.activeStage t) hle G K) :=
    incoming_footprint_sigmaCompact H first (H.activeStage t) hle G K
  have hcompact : IsCompact (riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) x rtest) :=
    (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
  have htestpatch : H.isParabolicallyRmControlledBall t x rpatch :=
    htest.mono_radius H hrpatch hrpt.le
  have hvolume : ENNReal.ofReal κ * ENNReal.ofReal rpatch ^ Module.finrank ℝ ThreeSpace ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier (H.stageMetric (H.activeStage t) t)
        (riemannianBallOf (H.stageMetric (H.activeStage t) t) x rpatch) := by
    simpa only [show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace]] using hNC rpatch hrpatch hrpeps htestpatch
  obtain ⟨p,hp,hV,himage,hvol,hconnect⟩ := Perelman.exists_volume_and_connector_action_bound_of_terminal_map
    Sflow hsol (H.stageMetric (H.activeStage t) t) f hf hinj hB hcs Subset.rfl Subset.rfl hcurv
    hstageTerminal x hrpatch hrpt hcompact hball (by linarith only [hrpΔ]) hvolume
  refine ⟨xL,hxL,first,hle,hroom,hK,hrange,gflow,hcs,hslabs,hlast,hterminal,hsol,hcurv,
    hf,hinj,hstageTerminal,hball,htest,p,hp,hV,himage,by positivity,?_,?_⟩
  · simpa only [show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace], Nat.cast_ofNat,
      show (3 : ℝ) ^ 3 = 27 by norm_num, neg_mul] using hvol
  · intro T Emax hT hE q' hq'
    obtain ⟨α,hα,hαa,hαb,hαstay,hact⟩ := hconnect T Emax hT hE q' hq'
    refine ⟨α,hα,hαa,hαb,hαstay,?_⟩
    simpa only [show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace], Nat.cast_ofNat,
      show (3 : ℝ) ^ 2 = 9 by norm_num, show 2 * (9 : ℝ) = 18 by norm_num,
      sub_sub_cancel] using hact

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

end
