import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4Rows

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem nb_cw_slots_VAL6 {D : ClosedEarlyData} (S : ClosedStage D) :
    ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
      (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
      (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
      (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
      (P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
        εr e T V vs ζ Λz),
      0 ≤ Λ → 1 ≤ Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → e ≤ 1 / 8 →
      1000000 * Δ * Λ < 1 / 100000 →
      ∀ sel : BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) → X,
      (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
        cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
          (sel x) = x) →
      ∀ sg : ℝ, 0 < sg → 128 * stageBuffer_VAL6 S * sg ≤ 1 / 5 →
      ∀ Γ : ℝ, 0 < Γ → Γ * ((80 * (5 / 3) + 31) * stageBuffer_VAL6 S + 2) < 1 →
      ∀ plane : BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) →
        Submodule ℝ (BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)),
      (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
        Module.finrank ℝ (plane x) = gafStageDim 0) →
      (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
        hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 0 ∩
            ball x (sg * ρ (sel x) / Γ))
          ((AffineSubspace.mk' x (plane x) :
              Set (BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))) ∩
            ball x (sg * ρ (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (sel x)))) →
      ∀ (I : Set (BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)))
        (hI : I.Finite), I ⊆ gafCloud P.toLocalChartFamily P.zero 0 →
        I.PairwiseDisjoint (fun i => ball i (sg * ρ (sel i))) →
        (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
          ((I ∩ {i | (closedBall i (80 * stageBuffer_VAL6 S * (sg * ρ (sel i))) ∩
              ball x (30 * stageBuffer_VAL6 S * (sg * ρ (sel x)))).Nonempty}).ncard : ℝ) ≤
            sharedNb_VAL6 S ∧
          ∀ i ∈ I, (closedBall i (80 * stageBuffer_VAL6 S * (sg * ρ (sel i))) ∩
              ball x (30 * stageBuffer_VAL6 S * (sg * ρ (sel x)))).Nonempty →
            sg * ρ (sel x) / (5 / 3) ≤ sg * ρ (sel i) ∧
            sg * ρ (sel i) ≤ (5 / 3) * (sg * ρ (sel x)) ∧
            dist i x < 165 * stageBuffer_VAL6 S * (sg * ρ (sel x))) ∧
        ((⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
            ball x (8 * stageBuffer_VAL6 S * (sg * ρ (sel x)))) ⊆
          ⋃ i ∈ I, ball i (20 * stageBuffer_VAL6 S * (sg * ρ (sel i))) →
          ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
          ∀ y ∈ ball x (8 * stageBuffer_VAL6 S * (sg * ρ (sel x))),
            (∑ i ∈ hI.toFinset, ‖fderiv ℝ (fun y' => ballCutoff i (40 * stageBuffer_VAL6 S * (sg *
                ρ (sel i)))
                (2 * (40 * stageBuffer_VAL6 S * (sg * ρ (sel i)))) y' / (∑ a ∈ hI.toFinset,
                  ballCutoff a (40 * stageBuffer_VAL6 S * (sg * ρ (sel a))) (2 * (40 *
                      stageBuffer_VAL6 S * (sg * ρ (sel a))))
                    y')) y‖) ≤ sharedCw_VAL6 S / (sg * ρ (sel x))) :=
  (Classical.choose_spec nb_cw_stage_selection_GAFS3 0 (stageBuffer_VAL6 S)
    S.one_le_stageBuffer_VAL6).2

def rowsStrategyNbV4 (D : ClosedEarlyData) : ClosedThresholdsV4 D :=
  { rowsStrategyV4 D with
    Nb := sharedNb_VAL6
    Nb_nonneg := fun _ => Nat.cast_nonneg _
    cw := sharedCw_VAL6
    cw_nonneg := sharedCw_nonneg_VAL6 }

theorem rowsStrategyNbV4_below_VAL6 (D : ClosedEarlyData) :
    ClosedStrategyBelowV4 (rowsStrategyNbV4 D) (rowsStrategyV4 D) where
  lc18_le := le_rfl
  circleUp_le := fun _ _ _ _ _ => le_rfl
  β₂Up_le := fun _ _ _ => le_rfl
  ΔLow_ge := fun _ _ _ _ => le_rfl
  errorsUp_le := fun _ _ _ => le_rfl
  sectionUp_le := fun _ _ _ _ => le_rfl
  lfr29W_le := fun _ _ _ _ _ => le_rfl
  endpointUp_le := fun _ _ _ _ _ _ => le_rfl
  σcolUp_le := fun _ _ _ _ _ _ _ => le_rfl
  scaleUp_le := fun _ _ _ _ => le_rfl
  wUp_le := fun _ _ _ _ _ => le_rfl
  splitUp_le := fun _ _ _ _ _ => le_rfl
  β₁Up_le := fun _ _ _ _ _ _ => le_rfl
  T₀Low_ge := fun _ _ _ _ _ _ _ => le_rfl
  LmaxLow_ge := fun _ _ _ _ _ _ => le_rfl
  tailLow_ge := fun _ _ _ _ _ _ _ => le_rfl

theorem exists_partialClosedThresholdValidityV4Rows_nbcw_VAL6 (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedThresholdsV4 (earlyDataSharedV4 K),
      PartialClosedThresholdValidityV4Rows K A Wseq gseq (earlyDataSharedV4 K) T ∧
        T.Nb = sharedNb_VAL6 ∧ T.cw = sharedCw_VAL6 := by
  obtain ⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hC⟩ := earlyDataSharedV4_fields_VAL6 K
  obtain ⟨T, hTU, hH, hlc, hfam⟩ :=
    exists_closed_realization_VAL6 K hK A hA Wseq gseq hf hg
      (rowsStrategyNbV4 (earlyDataSharedV4 K))
  have hb : ClosedStrategyBelowV4 T
      (rowsStrategyV4 (earlyDataSharedV4 K)) :=
    hTU.below_VAL6.trans_VAL6 (rowsStrategyNbV4_below_VAL6 _)
  have hsc : ClosedStrategyBelowV4 T
      (scaleStrategyV4 (earlyDataSharedV4 K)) :=
    hb.trans_VAL6 ((ClosedThresholdsV4.inf_below_left_VAL6 _ _).trans_VAL6
      (ClosedThresholdsV4.inf_below_left_VAL6 _ _))
  refine ⟨T, ⟨⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hlc, hTU.I₁_eq, fun m p => ?_, fun _ => hfam⟩,
    hC, closedScaleBudgetV4_of_below_VAL6 hsc,
    fun _ _ _ _ hεr hΛz _ _ F => closedRowOuts_of_below_VAL6 hC hb F hεr hΛz⟩,
    hTU.Nb_eq, hTU.cw_eq⟩
  rw [hH m]
  exact closed_standing_clauses_VAL K A Wseq gseq hg m p

end DifferentialGeometry.Geometry.Collapse
