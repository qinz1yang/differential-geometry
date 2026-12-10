module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChain
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainPbr
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterComplete
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeScaleBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedDensityRealization
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterVolumeExit
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterWholeSupportCountInstance

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem register_yields_chain (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T ∧
      Collapse.ClosedStaticStrategyRefines T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) ∧
      Collapse.closedFamilyAtDensity K Wseq gseq T ∧ T.Nb = Collapse.maxNb ∧ T.cw = Collapse.maxCw ∧
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T,
        (3 * R.later.circle.βc < R.later.excl.β₂ ∧
          R.later.excl.β₂ < R.later.circle.γc / 1000 ∧
          3 * R.later.excl.β₂ < R.later.circle.δ ∧
          Collapse.edgeStripNumericBounds R.later.excl.Δ R.later.err.bd.τ R.later.err.wk.b' R.later.err.wk.s'
            R.later.err.s R.later.scale.Λ R.later.split.b ∧
          (0 < R.later.circle.γ ∧ R.later.circle.γ < 1 / 100 ∧ R.β 2 ≤ R.later.circle.γ / 2 ∧
            R.β 2 ≤ 1 / 10 ^ 7) ∧
          (∀ j, Collapse.stageNbAt R.stage j ≤ T.Nb R.stage ∧ Collapse.stageCwAt R.stage j ≤ T.cw R.stage) ∧
          Collapse.closedStaticScaleConstant (Collapse.earlyDataShared K) T R.stage * R.later.excl.Δ *
            R.later.scale.Λ < 1 / 10 ^ 6) ∧
        ∃ εr δ'cone Λz : ℝ, ∃ δcone : ℝ, 0 < δcone ∧ δcone < δ'cone ∧ ∀ m, R.later.tail ≤ m →
          ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
            ∃ F : Collapse.ClosedFamilyInstanceDensity K R M δcone εr Λz,
              Collapse.circleChartsRawBuffer F.family.toLocalChartAtlas R.later.circle.δ ∧
              Collapse.circleCoordGramQuadBound F.family.toLocalChartAtlas (3 * R.later.circle.γ) ∧
              (∀ p : M.X, 0 < Collapse.closedStaticVStar T R.later.scale ∧
                Collapse.closedStaticVStar T R.later.scale ≤ (DifferentialGeometry.Geometry.Measure.ballVolume M.gX p (F.ρ p)).toReal / F.ρ p ^ 3) ∧
              Collapse.supportCountBound + 1 ≤ (Collapse.earlyDataShared K).N ∧
              (∀ i : M.X,
                (Collapse.circleSupportCentres F.family.toLocalChartFamily i).ncard +
                    (Collapse.edgeSupportCentres F.family.toLocalChartFamily i).ncard +
                    (Collapse.slimSupportCentres F.family.toLocalChartFamily i).ncard ≤ Collapse.supportCountBound ∧
                  (Collapse.zeroMeetingList F.family.zero i 10).ncard ≤ 1 ∧
                  (Collapse.circleSupportCentres F.family.toLocalChartFamily i).ncard +
                      (Collapse.edgeSupportCentres F.family.toLocalChartFamily i).ncard +
                      (Collapse.slimSupportCentres F.family.toLocalChartFamily i).ncard +
                      (Collapse.zeroMeetingList F.family.zero i 10).ncard ≤ (Collapse.earlyDataShared K).N) ∧
              (∀ j ∈ F.family.edge.centres,
                ∃ (Y : Type) (mY : MetricSpace Y) (q : Y) (C : ℝ) (hC : 0 ≤ C),
                  200 * R.later.excl.Δ < C ∧
                  ∃ (Fj : @KleinerLottApprox M.X (WithLp 2 (ℝ × Y))
                      (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) _ j
                      (WithLp.toLp 2 ((0 : ℝ), q)) R.later.split.b)
                    (Gj : @KleinerLottApprox Y (Icc (0 : ℝ) C) mY _ q ⟨0, le_rfl, hC⟩
                      R.later.err.s),
                    Collapse.edgeStripModel hC F.ρ F.ρ_pos Fj Gj R.later.excl.Δ R.later.err.bd.τ
                      R.later.err.wk.b' R.later.err.wk.s' ∧
                    ∀ a : M.X, dist a j ≤ 101 * R.later.excl.Δ * F.ρ j →
                      dist (@KleinerLottApprox.toFun M.X (WithLp 2 (ℝ × Y))
                        (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) _ j _
                        R.later.split.b Fj a).snd q < 2 * R.later.split.b →
                      @Collapse.KleinerLottProductApprox M.X (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) Y mY
                        j q C R.later.split.b R.later.err.s hC Fj Gj a (F.ρ a / F.ρ j)⁻¹
                        (inv_pos.mpr (div_pos (F.ρ_pos a) (F.ρ_pos j))) R.later.excl.Δ
                        R.later.err.wk.b' R.later.err.wk.s') ∧
              ∀ sel : Fin 3 → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : Collapse.GlobalBlockIndex F.family.toLocalChartFamily
                  F.family.zero => ℝ²) → M.X,
                (∀ st, ∀ x ∈ Collapse.gafCloudEnlarged F.family.toLocalChartFamily F.family.zero st,
                  Collapse.cgpProjMap F.family.toLocalChartFamily F.family.zero
                    (Collapse.gafStageTags F.family.toLocalChartFamily F.family.zero st) (sel st x) = x) →
                ∃ C : Collapse.StageChain F.family.toLocalChartAtlas K
                    (fun j => (Collapse.earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig
                    R.stage.e R.stage.c (Collapse.stageCwAt R.stage),
                  C.sel = sel ∧ ∀ p : M.X,
                    MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) C.scale p ∧
                    |C.scale p - F.ρ p| ≤
                      Collapse.closedStaticScaleConstant (Collapse.earlyDataShared K) T R.stage * R.later.scale.Λ *
                        F.ρ p ∧
                    (∀ v : TangentSpace 𝓘(ℝ, E3) p, |mvfderiv 𝓘(ℝ, E3) C.scale p v| ≤
                      Collapse.closedStaticScaleConstant (Collapse.earlyDataShared K) T R.stage * R.later.scale.Λ *
                        Real.sqrt (M.gX.inner p v v)) ∧
                    0 < C.scale p := by
  obtain ⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hC⟩ := Collapse.earlyDataShared_fields K
  obtain ⟨U', hU'U, hchain⟩ :=
    Collapse.exists_chainStrategy K (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K))
  obtain ⟨T, hTU', hH, hlc, hfam⟩ :=
    exists_closed_realization_density K hK A hA Wseq gseq hf hg U'
  have hTU := hTU'.trans hU'U
  have hbU' : Collapse.ClosedStrategyBelow T U' := hTU'.below
  have hb : Collapse.ClosedStrategyBelow T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) :=
    hTU.below
  obtain ⟨hraw, hlfr, hgram, hrows⟩ := hb.complete_caps
  have hsc : Collapse.ClosedStrategyBelow T (Collapse.scaleStrategy (Collapse.earlyDataShared K)) :=
    hrows.transitive ((Collapse.ClosedStaticThresholds.inf_below_left _ _).transitive
      (Collapse.ClosedStaticThresholds.inf_below_left _ _))
  have hv : Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T :=
    ⟨⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hlc, hTU.I₁_eq, fun m p => by
      rw [hH m]
      exact Collapse.closed_standing_clauses K A Wseq gseq hg m p, fun _ => hfam.toUnorientedFamily⟩,
      hC, Collapse.closedScaleBudget_of_below hsc,
      fun _ _ _ _ hεr hΛz _ _ F => Collapse.closedRowOuts_of_below hC hrows F hεr hΛz⟩
  have hNb : T.Nb = Collapse.maxNb := hTU.Nb_eq
  have hcw : T.cw = Collapse.maxCw := hTU.cw_eq
  refine ⟨T, hv, hTU, hfam, hNb, hcw, fun R => ⟨?_, ?_⟩⟩
  · obtain ⟨-, hst, hCρ⟩ := R.scaleConstant_maxNb hNb hcw
    have hCeq := (R.scaleConstant_maxNb hNb hcw).1
    refine ⟨R.later.three_mul_βc_lt_β₂, R.β₂_lt_γc_of_below hb,
      R.three_mul_β₂_lt_δ_of_below hraw, R.numeric_of_below hlfr,
      R.gram_request_of_below hgram, hst, ?_⟩
    rw [hCeq]
    exact hCρ
  · obtain ⟨εrF, δ'F, ΛzF, hF⟩ := hfam
    obtain ⟨hεr0, -, hεrε₀, -, -, hΛz, δc, hδc0, hδc, ht⟩ := hF R
    refine ⟨εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
      R.later.split.β₁, δ'F R.stage R.later.circle R.later.excl R.later.err R.later.scale
      R.later.split.b R.later.split.β₁, ΛzF R.stage R.later.circle R.later.excl R.later.err
      R.later.scale R.later.split.b R.later.split.β₁, δc, hδc0, hδc, fun m hm => ?_⟩
    obtain ⟨M, ⟨F⟩, -, -⟩ := ht m hm
    have hcount := F.wholeSupportCounts hN hrows.below_partialRows
    refine ⟨M, F, F.raw_buffer hraw, (F.gram hgram).1,
      fun p => F.volume_exit hv.toPartialClosedStaticThresholdValidity p, hcount.1, hcount.2.1,
      fun j hj => F.edge_maps hlfr j hj, fun sel hsel => ?_⟩
    obtain ⟨C, hCsel⟩ := hchain T hbU' R F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections hεr0.le hεrε₀ hΛz sel hsel
    obtain ⟨-, hed⟩ := C.scale_bounds (Collapse.stageCwAt_nonneg R.stage 0) R.stage.sig_zero_le
    have hdom := R.stage.chain_scaleConstant_le hNb hcw
    have hΛ : 0 ≤ R.later.scale.Λ := R.later.Λ_pos.le
    refine ⟨C, hCsel, fun p => ?_⟩
    obtain ⟨hdiff, hval, hder, hpos⟩ := hed p
    have hρp := F.ρ_pos p
    refine ⟨hdiff, hval.trans ?_, fun v => (hder v).trans ?_, hpos⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom hΛ) hρp.le
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom hΛ) (Real.sqrt_nonneg _)

theorem closed_binding (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.ClosedStaticStrategyRefines T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) ∧
      Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T ∧
      Nonempty (Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T) ∧
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T,
        ((∀ j, 0 < (Collapse.earlyDataShared K).Ξ j (R.stage.Γ j) ∧ 0 < R.stage.Sig j ∧
            128 * ((Collapse.earlyDataShared K).Ξ j (R.stage.Γ j))⁻¹ * R.stage.Sig j ≤ 1 / 5 ∧
            0 ≤ R.stage.e j) ∧
          5 / 3 * (Collapse.earlyDataShared K).Ξ 0 (R.stage.Γ 0) * R.stage.Sig 0 < R.stage.c 0 ∧
          R.stage.c 0 ≤ 1 / 512 ∧
          (5 / 3 * (Collapse.earlyDataShared K).Ξ 0 (R.stage.Γ 0) * R.stage.Sig 0 * Collapse.gafCutoffConstant *
              Collapse.gafDerivativeBound + (Collapse.earlyDataShared K).Ξ 0 (R.stage.Γ 0) * Collapse.gafDerivativeBound +
              R.stage.e 0) < R.stage.c 0 ∧
          R.stage.c 0 ≤ 4 * Collapse.gafKappa / 5 ∧ R.stage.c 0 ≤ 3 * R.stage.Sig 1 / 10 ∧
          (R.stage.c 0 + (5 / 3 * (Collapse.earlyDataShared K).Ξ 1 (R.stage.Γ 1) * R.stage.Sig 1 +
              (1 + (Collapse.earlyDataShared K).Ξ 1 (R.stage.Γ 1)) * R.stage.c 0)) < R.stage.c 1 ∧
          R.stage.c 1 ≤ 1 / 512 ∧
          ((5 / 3 * (Collapse.earlyDataShared K).Ξ 1 (R.stage.Γ 1) * R.stage.Sig 1 +
              (1 + (Collapse.earlyDataShared K).Ξ 1 (R.stage.Γ 1)) * R.stage.c 0) * Collapse.gafCutoffConstant *
              (Collapse.gafDerivativeBound + R.stage.c 0) +
              (Collapse.earlyDataShared K).Ξ 1 (R.stage.Γ 1) * (Collapse.gafDerivativeBound + R.stage.c 0) +
              R.stage.e 1 + 2 * R.stage.c 0) < R.stage.c 1 ∧
          R.stage.c 1 ≤ 4 * Collapse.gafKappa / 5 ∧ R.stage.c 1 ≤ 3 * R.stage.Sig 2 / 10 ∧
          (R.stage.c 1 + (5 / 3 * (Collapse.earlyDataShared K).Ξ 2 (R.stage.Γ 2) * R.stage.Sig 2 +
              (1 + (Collapse.earlyDataShared K).Ξ 2 (R.stage.Γ 2)) * R.stage.c 1)) < R.stage.c 2 ∧
          R.stage.c 2 ≤ 1 / 512 ∧
          ((5 / 3 * (Collapse.earlyDataShared K).Ξ 2 (R.stage.Γ 2) * R.stage.Sig 2 +
              (1 + (Collapse.earlyDataShared K).Ξ 2 (R.stage.Γ 2)) * R.stage.c 1) * Collapse.gafCutoffConstant *
              (Collapse.gafDerivativeBound + R.stage.c 1) +
              (Collapse.earlyDataShared K).Ξ 2 (R.stage.Γ 2) * (Collapse.gafDerivativeBound + R.stage.c 1) +
              R.stage.e 2 + 2 * R.stage.c 1) < R.stage.c 2) ∧
        100 * (Collapse.gafDerivativeBound + 1) *
            (1 + Collapse.gafCutoffConstant + 1 * Collapse.stageCwAt R.stage 0 / R.stage.Sig 0) ≤
          Collapse.closedStaticScaleConstant (Collapse.earlyDataShared K) T R.stage ∧
        (∀ j, 2 * Collapse.stageCwAt R.stage j / R.stage.Sig j ≤
          Collapse.closedStaticScaleConstant (Collapse.earlyDataShared K) T R.stage / 100) ∧
        Collapse.closedStaticScaleConstant (Collapse.earlyDataShared K) T R.stage * R.later.excl.Δ *
          R.later.scale.Λ < 1 / 10 ^ 6 ∧
        ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
          ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
            ∃ F : Collapse.ClosedFamilyInstanceDensity K R M δ εr Λz,
              ∃ sel : Fin 3 → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : Collapse.GlobalBlockIndex F.family.toLocalChartFamily
                  F.family.zero => ℝ²) → M.X,
                (∀ st, ∀ x ∈ Collapse.gafCloudEnlarged F.family.toLocalChartFamily F.family.zero st,
                  Collapse.cgpProjMap F.family.toLocalChartFamily F.family.zero
                    (Collapse.gafStageTags F.family.toLocalChartFamily F.family.zero st) (sel st x) = x) ∧
                ∃ C : Collapse.StageChain F.family.toLocalChartAtlas K
                    (fun j => (Collapse.earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig
                    R.stage.e R.stage.c (Collapse.stageCwAt R.stage),
                  C.sel = sel := by
  obtain ⟨T, hv, hTU, -, hNb, hcw, hR⟩ := register_yields_chain K hK A hA Wseq gseq hf hg
  refine ⟨T, hTU, hv, Collapse.exists_closedStaticRegister _ T, fun R => ⟨R.stage.chain_numbers,
    R.stage.chain_scaleConstant_le hNb hcw, R.stage.smv_le_scaleConstant hNb hcw,
    R.later.regScale_Cρ, ?_⟩⟩
  obtain ⟨-, εr, -, Λz, δc, -, -, ht⟩ := hR R
  refine ⟨εr, δc, Λz, fun m hm => ?_⟩
  obtain ⟨M, F, -, -, -, -, -, -, hchain⟩ := ht m hm
  have : ConnectedSpace (Wseq m).Carrier := (hf m).connected
  have : Nonempty M.X := ⟨M.ψ.symm (Classical.arbitrary (Wseq m).Carrier)⟩
  obtain ⟨sel, hsel⟩ := Collapse.exists_gafSelection F.family.toLocalChartAtlas
  obtain ⟨C, hC, -⟩ := hchain sel hsel
  exact ⟨M, F, sel, hsel, C, hC⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
