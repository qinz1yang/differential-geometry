module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapResidualWithScalarControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapResidualDepthExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapResidualWithoutTerminalScalarControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapResidualDepthExtensionOnly
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapResidual
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalDepthExtensionAndCrossingResidual
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SelectorCompatibility

@[expose] public section


set_option autoImplicit false

noncomputable section

universe u

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta p6FineEta_pos epsW)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower capWindowRadius FineOf BudgetCertificate SameConstructionRetentionSupplyPlus chainDiagonal firstClosedTermCeiling secondClosedTermCeiling firstStandardAdditionalCeiling secondStandardAdditionalCeiling p6Ctime p6BadC htransMBad)


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

def cexCb : ℝ≥0 → ℕ → ℝ := fun _ n => 1 / ((n : ℝ) + 1) ^ (2 : ℕ)

def cexDelta : ℝ≥0 → ℕ → ℝ := fun _ n => 1 / ((n : ℝ) + 1)

def cexRn : ℝ≥0 → ℕ → ℝ := fun _ n => (n : ℝ) + 1

def counterexampleModelOrder : ℝ≥0 → ℕ → ℕ := fun _ n => n + 2

theorem cexTuple_premises :
    (∀ (C : ℝ≥0) (n : ℕ), 0 < cexCb C n ∧ cexCb C n ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℕ)) ∧
    (∀ (C : ℝ≥0) (n : ℕ), 0 < cexDelta C n ∧ cexDelta C n ≤ 1 / ((n : ℝ) + 1)) ∧
    (∀ (C : ℝ≥0) (n : ℕ), (n : ℝ) + 1 ≤ cexRn C n) ∧
    (∀ (C : ℝ≥0) (n : ℕ), n + 2 ≤ counterexampleModelOrder C n) := by
  refine ⟨fun C n => ⟨by unfold cexCb; positivity, le_rfl⟩,
    fun C n => ⟨by unfold cexDelta; positivity, le_rfl⟩, fun C n => le_rfl, fun C n => le_rfl⟩

theorem not_hδ₀Cb_cex :
    ¬ ∀ (C : ℝ≥0) (n : ℕ), 2 * cexDelta C n ^ 2 ≤ cexCb C n := by
  intro h
  have h0 := h 0 0
  simp only [cexDelta, cexCb, Nat.cast_zero, zero_add] at h0
  norm_num at h0

theorem hgwResE2_cex_false {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters)
    (ε C1 C2 : ℝ) (Ctime Ctime₀ : ℝ≥0) (T₀ Qt : ℕ → ℝ) (a₀ : ℝ) :
    ¬ HgwResE2 F q ε C1 C2 Ctime Ctime₀ T₀ Qt cexCb cexRn
      cexDelta cexDelta counterexampleModelOrder a₀ :=
  fun h => not_hδ₀Cb_cex h.2.1

theorem not_local_gap_residual_without_terminal_scalar_control_counterexample {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters)
    (ε C1 C2 : ℝ) (Ctime Ctime₀ : ℝ≥0) (T₀ Qt : ℕ → ℝ) (a₀ : ℝ) :
    ¬ localGapResidualAtEightRadiusWithoutTerminalScalarControl F q ε C1 C2 Ctime Ctime₀ T₀ Qt cexCb cexRn
      cexDelta cexDelta counterexampleModelOrder a₀ :=
  fun h => not_hδ₀Cb_cex h.2.1

theorem not_local_gap_residual_with_depth_extension_counterexample {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters)
    (ε C1 C2 : ℝ) (Ctime Ctime₀ : ℝ≥0) (T₀ Qt : ℕ → ℝ) (a₀ : ℝ) :
    ¬ localGapResidualAtEightRadiusWithDepthExtension F q ε C1 C2 Ctime Ctime₀ T₀ Qt cexCb cexRn
      cexDelta cexDelta counterexampleModelOrder a₀ :=
  fun h => not_hδ₀Cb_cex h.2.1

theorem not_local_gap_residual_with_scalar_control_counterexample {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters)
    (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    (ε C1 C2 : ℝ) (Ctime Ctime₀ : ℝ≥0) (T₀ Qt : ℕ → ℝ) (a₀ : ℝ) :
    ¬ localGapResidualAtEightRadiusWithScalarControl F q records ε C1 C2 Ctime Ctime₀ T₀ Qt cexCb cexRn
      cexDelta cexDelta counterexampleModelOrder a₀ :=
  fun h => not_hδ₀Cb_cex h.2.1

theorem hgwResE3_cex_false {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters)
    (ε C1 C2 : ℝ) (Ctime : ℝ≥0) (T₀ Qt : ℕ → ℝ) :
    ¬ HgwResE3 F q ε C1 C2 Ctime T₀ Qt cexCb cexDelta :=
  fun h => not_hδ₀Cb_cex h.2.1

theorem not_local_gap_residual_with_depth_extension_and_crossing_counterexample {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters)
    (ε C1 C2 : ℝ) (Ctime : ℝ≥0) (T₀ Qt : ℕ → ℝ) :
    ¬ canonicalDepthCrossingResidualWithEightfoldCurvatureLowerBound F q ε C1 C2 Ctime T₀ Qt cexCb cexDelta :=
  fun h => not_hδ₀Cb_cex h.2.1

theorem hgw5_hresJ_refuted (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (_hresJ :
        ∀ (Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ) (m₀ : ℝ≥0 → ℕ → ℕ),
        (∀ (C : ℝ≥0) (n : ℕ), 0 < Cb C n ∧ Cb C n ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℕ)) →
        (∀ (C : ℝ≥0) (n : ℕ), 0 < ζ C n ∧ ζ C n ≤ 1 / ((n : ℝ) + 1)) →
        (∀ (C : ℝ≥0) (n : ℕ), 0 < δ₀ C n ∧ δ₀ C n ≤ 1 / ((n : ℝ) + 1)) →
        (∀ (C : ℝ≥0) (n : ℕ), (n : ℝ) + 1 ≤ Rn C n) → (∀ (C : ℝ≥0) (n : ℕ), n + 2 ≤ m₀ C n) →
        ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, LongTime.FineOf.{u} Γf Γ →
        Γ.epsilon ≤ LongTime.εStrong.{u} → Γ.epsilon ≤ LongTime.epsW.{u} →
        ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
          (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve),
        (∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
          (T.block j) (T.lookahead j) (T.request j)) →
        LongTime.SameConstructionRetentionSupplyPlus T →
        ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
          q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t) →
        pB.modelAccuracy ≤ LongTime.εSel.{u} Γ Γf → LongTime.capWindowRadius + 1 ≤ pB.modelRadius →
        2 ≤ pB.modelOrder →
        ∀ {a₀ : ℝ}, 0 < a₀ →
        (∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
          -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
        ∃ Θ : ℕ → ℝ,
        ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
        C1 = LongTime.firstClosedTermCeiling.{u} LongTime.firstStandardAdditionalCeiling.{u} Γ →
        C2 = LongTime.secondClosedTermCeiling.{u} LongTime.secondStandardAdditionalCeiling.{u} Γ →
        Ctime = LongTime.p6Ctime.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
        HgwResE2 F q ε C1 C2 Ctime Ctime₀ T₀ (fun _ => (0 : ℝ)) Cb Rn ζ δ₀ m₀ a₀)
    {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants} (hfine : LongTime.FineOf.{u} Γf Γ)
    (hs : Γ.epsilon ≤ LongTime.εStrong.{u}) (hW : Γ.epsilon ≤ LongTime.epsW.{u})
    (Cdist : ℝ≥0) (εReserve : ℝ)
    (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve)
    (hcert : ∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
      (T.block j) (T.lookahead j) (T.request j))
    (hS : LongTime.SameConstructionRetentionSupplyPlus T)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters) (hF : F.tower = T.toChain.tower)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t)
    (hacc : pB.modelAccuracy ≤ LongTime.εSel.{u} Γ Γf) (hrad : LongTime.capWindowRadius + 1 ≤ pB.modelRadius)
    (hord : 2 ≤ pB.modelOrder) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hHI : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) :
    False := by
  obtain ⟨hCb, hδ, hRn, hm⟩ := cexTuple_premises
  obtain ⟨Θ, hΘ⟩ := _hresJ cexCb cexRn cexDelta cexDelta counterexampleModelOrder hCb hδ hδ
    hRn hm hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord ha₀ hHI
  exact hgwResE2_cex_false F q _ _ _ _ _ Θ _ a₀
    (hΘ rfl rfl rfl rfl rfl (fun n => le_refl (Θ n)))

theorem not_uniform_local_gap_residual_supply (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (_hresJ8 :
        ∀ (Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ) (m₀ : ℝ≥0 → ℕ → ℕ),
        (∀ (C : ℝ≥0) (n : ℕ), 0 < Cb C n ∧ Cb C n ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℕ)) →
        (∀ (C : ℝ≥0) (n : ℕ), 0 < ζ C n ∧ ζ C n ≤ 1 / ((n : ℝ) + 1)) →
        (∀ (C : ℝ≥0) (n : ℕ), 0 < δ₀ C n ∧ δ₀ C n ≤ 1 / ((n : ℝ) + 1)) →
        (∀ (C : ℝ≥0) (n : ℕ), (n : ℝ) + 1 ≤ Rn C n) → (∀ (C : ℝ≥0) (n : ℕ), n + 2 ≤ m₀ C n) →
        ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, LongTime.FineOf.{u} Γf Γ →
        Γ.epsilon ≤ LongTime.εStrong.{u} → Γ.epsilon ≤ LongTime.epsW.{u} →
        ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
          (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve),
        (∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
          (T.block j) (T.lookahead j) (T.request j)) →
        LongTime.SameConstructionRetentionSupplyPlus T →
        ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
          q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t) →
        pB.modelAccuracy ≤ LongTime.εSel.{u} Γ Γf → LongTime.capWindowRadius + 1 ≤ pB.modelRadius →
        2 ≤ pB.modelOrder →
        ∀ {a₀ : ℝ}, 0 < a₀ →
        (∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
          -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
        ∃ Θ : ℕ → ℝ,
        ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
        C1 = LongTime.firstClosedTermCeiling.{u} LongTime.firstStandardAdditionalCeiling.{u} Γ →
        C2 = LongTime.secondClosedTermCeiling.{u} LongTime.secondStandardAdditionalCeiling.{u} Γ →
        Ctime = LongTime.p6Ctime.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
        localGapResidualAtEightRadiusWithoutTerminalScalarControl F q ε C1 C2 Ctime Ctime₀ T₀ (fun _ => (0 : ℝ)) Cb Rn ζ δ₀ m₀ a₀)
    {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants} (hfine : LongTime.FineOf.{u} Γf Γ)
    (hs : Γ.epsilon ≤ LongTime.εStrong.{u}) (hW : Γ.epsilon ≤ LongTime.epsW.{u})
    (Cdist : ℝ≥0) (εReserve : ℝ)
    (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve)
    (hcert : ∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
      (T.block j) (T.lookahead j) (T.request j))
    (hS : LongTime.SameConstructionRetentionSupplyPlus T)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters) (hF : F.tower = T.toChain.tower)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t)
    (hacc : pB.modelAccuracy ≤ LongTime.εSel.{u} Γ Γf) (hrad : LongTime.capWindowRadius + 1 ≤ pB.modelRadius)
    (hord : 2 ≤ pB.modelOrder) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hHI : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) :
    False := by
  obtain ⟨hCb, hδ, hRn, hm⟩ := cexTuple_premises
  obtain ⟨Θ, hΘ⟩ := _hresJ8 cexCb cexRn cexDelta cexDelta counterexampleModelOrder hCb hδ hδ
    hRn hm hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord ha₀ hHI
  exact not_local_gap_residual_without_terminal_scalar_control_counterexample F q _ _ _ _ _ Θ _ a₀
    (hΘ rfl rfl rfl rfl rfl (fun n => le_refl (Θ n)))

theorem hgwResE4_tuple_indep {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0}
    {T₀ Qt : ℕ → ℝ} (Cb Rn ζ δ₀ Cb' Rn' ζ' δ₀' : ℝ≥0 → ℕ → ℝ) (m₀ m₀' : ℝ≥0 → ℕ → ℕ) (a₀ a₀' : ℝ) :
    HgwResE4 F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀ ↔
      HgwResE4 F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb' Rn' ζ' δ₀' m₀' a₀' := Iff.rfl

theorem cexTuple_shrink :
    ∃ d : ℝ≥0 → ℕ → ℝ, (∀ (C : ℝ≥0) (n : ℕ), 0 < d C n ∧ d C n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ C n, d C n ≤ cexDelta C n) ∧ (∀ (C : ℝ≥0) (n : ℕ), 2 * d C n ^ 2 ≤ cexCb C n) :=
  kernelDelta_shrink_all cexTuple_premises.1 cexTuple_premises.2.1

theorem local_gap_estimate_at_four_radius_same_witness_scale {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0}
    {T₀ Qt : ℕ → ℝ} {Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ} {m₀ : ℝ≥0 → ℕ → ℕ}
    (h : localGapCutoff F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀) :
  ∀ A : ℝ, 1 < A → ∀ (ind : ℕ → ℕ),
    let Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => F.tower.history (ind k)
    ∀ (Tno : ∀ k, Icc (0 : ℝ) (Ho k).toHistory.horizon)
      (pTo : ∀ k, ((Ho k).toHistory.stageAt (Tno k)).Carrier) (r : ℕ → ℝ)
      (hr : ∀ k, 0 < r k), (∀ k : ℕ, (k : ℝ) + 1 ≤ (Tno k : ℝ)) →
      (∀ k, 2 * r k ^ 2 < (Tno k : ℝ)) →
      (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Ho k).toHistory (Tno k) (pTo k) (r k)) →
      (∀ k, ENNReal.ofReal (A⁻¹ * r k ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume ((Ho k).toHistory.stageMetric
        ((Ho k).toHistory.activeStage (Tno k)) (Tno k)) (pTo k) (r k)) →
    let c : ℕ → ℝ := fun k => r k ^ 2
    let hc : ∀ k, 0 < c k := fun k => pow_pos (hr k) 2
    let K : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => (Ho k).rescale (c k) (hc k)
    let Kh : ℕ → ObservedHistory.{u} := fun k => (K k).toHistory
    let Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon := fun k => (Ho k).rescaleTime (hc k) (Tno k)
    let pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier := fun k =>
      (Ho k).castRescale (hc k) (Tno k) (pTo k)
    ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
      (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ 2) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
      (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
      (∀ k, T₀ k ≤ c k * (aSeed k : ℝ)) →
    ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
        ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
      (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
      (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
      (∀ k, R k =
        metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
      ∀ (_hRpos : ∀ k, 0 < R k), (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) → (∀ k, Qt k < R k) →
      Tendsto L atTop atTop →
      (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
      (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
        (σ k : ℝ) - L k ^ 2 / R k ≤ (v : ℝ) →
        ∀ z : ((Kh k).stageAt v).Carrier,
          riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
              ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
            riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                ((seedTrace k).point ((Kh k).activeStage (σ k))
                  ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
              ENNReal.ofReal (L k / Real.sqrt (R k)) →
          4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
          (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
      (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
      (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ (σ k : ℝ) - T / R k) →
      Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ 2 / 2))) atTop atTop →
      Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
      (∀ k, R k ≤ ((q.rescale (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹) →
      (∀ k, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ σ k - L k ^ 2 / R k) →
      (∀ k, y k ∈ riemannianBallOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
        ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
          ((Kh k).activeStage_mono (hsT k))) ((A + 1) * 1)) →
      (∀ᶠ k in atTop,
        riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
            ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
              ((Kh k).activeStage_mono (hsT k))) (y k) +
          ENNReal.ofReal ((L k + 1) / Real.sqrt (R k)) ≤ ENNReal.ofReal ((A + 3) * 1)) →
      (∀ k, ∃ j : Fin (Kh k).eventCount, (Kh k).time j.castSucc < (σ k : ℝ) ∧
      (σ k : ℝ) < (Kh k).time j.succ) →
      (∀ k : ℕ, (k : ℝ) + 1 < R k) →
    ∃ (p : ℕ → Surgery.Topology.CutoffParameters) (Qs : ℕ → ℝ)
      (recordsK : ∀ n (i : Fin (Ho n).eventCount),
        max (T₀ n) (c n * ((σ n : ℝ) - L n / R n)) ≤ (Ho n).time i.succ →
          Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i (p n)),
      (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Qs n) ≤
        ((recordsK n i hi).static b).neck.scale) ∧
      (∀ n, (q.neckRadius (Tno n : ℝ) ^ 2)⁻¹ ≤ Qs n) ∧
      (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * (q.neckRadius (Tno n : ℝ) ^ 2)⁻¹ ≤
        ((recordsK n i hi).static b).neck.scale) := by
  intro A _h0 ind Ho Tno pTo r hr _h1 _h2 _h3 _h4 c hc K Kh Tn pT aSeed haT _h5 _h6 _h7 _h8
    seedTrace σ y R hsT has L _h9 hRpos _h10 _h11 _h12 _h13 _h14 _h15 _h16 _h17 _h18 _h19 _h20 _h21
    _h22 _h23 _h24
  obtain ⟨p, -, Qs, recordsK, -, -, -, -, -, -, -, -, -, hJ6, -, -, -, -, -, -, -, -, -, hQs⟩ :=
    h A _h0 ind Tno pTo r hr _h1 _h2 _h3 _h4 aSeed haT _h5 _h6 _h7 _h8 seedTrace σ y R hsT has L _h9
      hRpos _h10 _h11 _h12 _h13 _h14 _h15 _h16 _h17 _h18 _h19 _h20 _h21 _h22 _h23 _h24
  exact ⟨p, Qs, recordsK, hJ6, hQs, fun n i hi b =>
    le_trans (mul_le_mul_of_nonneg_left ((hQs n).trans (le_max_right _ _))
      (Nat.cast_add_one_pos n).le) (hJ6 n i hi b)⟩

theorem local_gap_estimate_at_eight_radius_same_witness_scale {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {η₁ C1₁ C2₁ : ℝ} {Ctime₁ : ℝ≥0}
    {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0}
    {T₀ Qt : ℕ → ℝ} {Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ} {m₀ : ℝ≥0 → ℕ → ℕ}
    (h : localGapCutoffWithSpatialCeilings F q η₁ C1₁ C2₁ Ctime₁ ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀) :
  ∀ A : ℝ, 1 < A → ∀ (ind : ℕ → ℕ),
    let Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => F.tower.history (ind k)
    ∀ (Tno : ∀ k, Icc (0 : ℝ) (Ho k).toHistory.horizon)
      (pTo : ∀ k, ((Ho k).toHistory.stageAt (Tno k)).Carrier) (r : ℕ → ℝ)
      (hr : ∀ k, 0 < r k), (∀ k : ℕ, (k : ℝ) + 1 ≤ (Tno k : ℝ)) →
      (∀ k, 2 * r k ^ 2 < (Tno k : ℝ)) →
      (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Ho k).toHistory (Tno k) (pTo k) (r k)) →
      (∀ k, ENNReal.ofReal (A⁻¹ * r k ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume ((Ho k).toHistory.stageMetric
        ((Ho k).toHistory.activeStage (Tno k)) (Tno k)) (pTo k) (r k)) →
    let c : ℕ → ℝ := fun k => r k ^ 2
    let hc : ∀ k, 0 < c k := fun k => pow_pos (hr k) 2
    let K : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => (Ho k).rescale (c k) (hc k)
    let Kh : ℕ → ObservedHistory.{u} := fun k => (K k).toHistory
    let Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon := fun k => (Ho k).rescaleTime (hc k) (Tno k)
    let pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier := fun k =>
      (Ho k).castRescale (hc k) (Tno k) (pTo k)
    ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
      (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ 2) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
      (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
      (∀ k, T₀ k ≤ c k * (aSeed k : ℝ)) →
    ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
        ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
      (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
      (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
      (∀ k, R k =
        metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
      ∀ (_hRpos : ∀ k, 0 < R k), (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) → (∀ k, Qt k < R k) →
      Tendsto L atTop atTop →
      (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl η₁ C1₁ C2₁ Ctime₁ (σ k) (y k)) →
      (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
        (σ k : ℝ) - L k ^ 2 / R k ≤ (v : ℝ) →
        ∀ z : ((Kh k).stageAt v).Carrier,
          riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
              ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
            riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                ((seedTrace k).point ((Kh k).activeStage (σ k))
                  ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
              ENNReal.ofReal (L k / Real.sqrt (R k)) →
          8 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
          (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
      (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
      (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ (σ k : ℝ) - T / R k) →
      Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ 2 / 2))) atTop atTop →
      Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
      (∀ k, R k ≤ ((q.rescale (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹) →
      (∀ k, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ σ k - L k ^ 2 / R k) →
      (∀ k, y k ∈ riemannianBallOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
        ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
          ((Kh k).activeStage_mono (hsT k))) ((A + 1) * 1)) →
      (∀ᶠ k in atTop,
        riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
            ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
              ((Kh k).activeStage_mono (hsT k))) (y k) +
          ENNReal.ofReal ((L k + 1) / Real.sqrt (R k)) ≤ ENNReal.ofReal ((A + 3) * 1)) →
      (∀ k, ∃ j : Fin (Kh k).eventCount, (Kh k).time j.castSucc < (σ k : ℝ) ∧
      (σ k : ℝ) < (Kh k).time j.succ) →
      (∀ k : ℕ, (k : ℝ) + 1 < R k) →
    ∃ (p : ℕ → Surgery.Topology.CutoffParameters) (Qs : ℕ → ℝ)
      (recordsK : ∀ n (i : Fin (Ho n).eventCount),
        max (T₀ n) (c n * ((σ n : ℝ) - L n / R n)) ≤ (Ho n).time i.succ →
          Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i (p n)),
      (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Qs n) ≤
        ((recordsK n i hi).static b).neck.scale) ∧
      (∀ n, (q.neckRadius (Tno n : ℝ) ^ 2)⁻¹ ≤ Qs n) ∧
      (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * (q.neckRadius (Tno n : ℝ) ^ 2)⁻¹ ≤
        ((recordsK n i hi).static b).neck.scale) := by
  intro A _h0 ind Ho Tno pTo r hr _h1 _h2 _h3 _h4 c hc K Kh Tn pT aSeed haT _h5 _h6 _h7 _h8
    seedTrace σ y R hsT has L _h9 hRpos _h10 _h11 _h12 _h13 _h14 _h15 _h16 _h17 _h18 _h19 _h20 _h21
    _h22 _h23 _h24
  obtain ⟨p, pF, Qs, recordsK, a₀, hprops⟩ :=
    h A _h0 ind Tno pTo r hr _h1 _h2 _h3 _h4 aSeed haT _h5 _h6 _h7 _h8 seedTrace σ y R hsT has L _h9
      hRpos _h10 _h11 _h12 _h13 _h14 _h15 _h16 _h17 _h18 _h19 _h20 _h21 _h22 _h23 _h24
  have hJ6 := hprops.2.2.2.2.2.2.2.2.1
  have hQs := hprops.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨p, Qs, recordsK, hJ6, hQs, fun n i hi b =>
    le_trans (mul_le_mul_of_nonneg_left ((hQs n).trans (le_max_right _ _))
      (Nat.cast_add_one_pos n).le) (hJ6 n i hi b)⟩



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
