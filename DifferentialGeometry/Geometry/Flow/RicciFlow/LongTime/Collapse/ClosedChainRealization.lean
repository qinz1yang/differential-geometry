module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChain
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainPbr
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterComplete
public import DifferentialGeometry.Geometry.Fibration.EdgeScaleBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedDensityRealization
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterVolumeExit
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterWholeSupportCountInstance

@[expose] public section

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

theorem register_yields_chain (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      closedFamilyAtDensity K Wseq gseq T ∧ T.Nb = maxNb ∧ T.cw = maxCw ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T,
        (3 * R.later.circle.βc < R.later.excl.β₂ ∧
          R.later.excl.β₂ < R.later.circle.γc / 1000 ∧
          3 * R.later.excl.β₂ < R.later.circle.δ ∧
          edgeStripNumericBounds R.later.excl.Δ R.later.err.bd.τ R.later.err.wk.b' R.later.err.wk.s'
            R.later.err.s R.later.scale.Λ R.later.split.b ∧
          (0 < R.later.circle.γ ∧ R.later.circle.γ < 1 / 100 ∧ R.β 2 ≤ R.later.circle.γ / 2 ∧
            R.β 2 ≤ 1 / 10 ^ 7) ∧
          (∀ j, stageNbAt R.stage j ≤ T.Nb R.stage ∧ stageCwAt R.stage j ≤ T.cw R.stage) ∧
          closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.excl.Δ *
            R.later.scale.Λ < 1 / 10 ^ 6) ∧
        ∃ εr δ'cone Λz : ℝ, ∃ δcone : ℝ, 0 < δcone ∧ δcone < δ'cone ∧ ∀ m, R.later.tail ≤ m →
          ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
            ∃ F : ClosedFamilyInstanceDensity K R M δcone εr Λz,
              circleChartsRawBuffer F.family.toLocalChartAtlas R.later.circle.δ ∧
              circleCoordGramQuadBound F.family.toLocalChartAtlas (3 * R.later.circle.γ) ∧
              (∀ p : M.X, 0 < closedStaticVStar T R.later.scale ∧
                closedStaticVStar T R.later.scale ≤ (ballVolume M.gX p (F.ρ p)).toReal / F.ρ p ^ 3) ∧
              supportCountBound + 1 ≤ (earlyDataShared K).N ∧
              (∀ i : M.X,
                (circleSupportCentres F.family.toLocalChartFamily i).ncard +
                    (edgeSupportCentres F.family.toLocalChartFamily i).ncard +
                    (slimSupportCentres F.family.toLocalChartFamily i).ncard ≤ supportCountBound ∧
                  (zeroMeetingList F.family.zero i 10).ncard ≤ 1 ∧
                  (circleSupportCentres F.family.toLocalChartFamily i).ncard +
                      (edgeSupportCentres F.family.toLocalChartFamily i).ncard +
                      (slimSupportCentres F.family.toLocalChartFamily i).ncard +
                      (zeroMeetingList F.family.zero i 10).ncard ≤ (earlyDataShared K).N) ∧
              (∀ j ∈ F.family.edge.centres,
                ∃ (Y : Type) (mY : MetricSpace Y) (q : Y) (C : ℝ) (hC : 0 ≤ C),
                  200 * R.later.excl.Δ < C ∧
                  ∃ (Fj : @KleinerLottApprox M.X (WithLp 2 (ℝ × Y))
                      (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) _ j
                      (WithLp.toLp 2 ((0 : ℝ), q)) R.later.split.b)
                    (Gj : @KleinerLottApprox Y (Icc (0 : ℝ) C) mY _ q ⟨0, le_rfl, hC⟩
                      R.later.err.s),
                    edgeStripModel hC F.ρ F.ρ_pos Fj Gj R.later.excl.Δ R.later.err.bd.τ
                      R.later.err.wk.b' R.later.err.wk.s' ∧
                    ∀ a : M.X, dist a j ≤ 101 * R.later.excl.Δ * F.ρ j →
                      dist (@KleinerLottApprox.toFun M.X (WithLp 2 (ℝ × Y))
                        (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) _ j _
                        R.later.split.b Fj a).snd q < 2 * R.later.split.b →
                      @KleinerLottProductApprox M.X (M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))) Y mY
                        j q C R.later.split.b R.later.err.s hC Fj Gj a (F.ρ a / F.ρ j)⁻¹
                        (inv_pos.mpr (div_pos (F.ρ_pos a) (F.ρ_pos j))) R.later.excl.Δ
                        R.later.err.wk.b' R.later.err.wk.s') ∧
              ∀ sel : Fin 3 → BlockSpace (fun _ : GlobalBlockIndex F.family.toLocalChartFamily
                  F.family.zero => ℝ²) → M.X,
                (∀ st, ∀ x ∈ gafCloudEnlarged F.family.toLocalChartFamily F.family.zero st,
                  cgpProjMap F.family.toLocalChartFamily F.family.zero
                    (gafStageTags F.family.toLocalChartFamily F.family.zero st) (sel st x) = x) →
                ∃ C : StageChain F.family.toLocalChartAtlas K
                    (fun j => (earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig
                    R.stage.e R.stage.c (stageCwAt R.stage),
                  C.sel = sel ∧ ∀ p : M.X,
                    MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) C.scale p ∧
                    |C.scale p - F.ρ p| ≤
                      closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.scale.Λ *
                        F.ρ p ∧
                    (∀ v : TangentSpace 𝓘(ℝ, E3) p, |mvfderiv 𝓘(ℝ, E3) C.scale p v| ≤
                      closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.scale.Λ *
                        Real.sqrt (M.gX.inner p v v)) ∧
                    0 < C.scale p := by
  obtain ⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hC⟩ := earlyDataShared_fields K
  obtain ⟨U', hU'U, hchain⟩ :=
    exists_chainStrategy K (closedStrategyCompleteC (earlyDataShared K))
  obtain ⟨T, hTU', hH, hlc, hfam⟩ :=
    exists_closed_realization_density K hK A hA Wseq gseq hf hg U'
  have hTU := hTU'.trans hU'U
  have hbU' : ClosedStrategyBelow T U' := hTU'.below
  have hb : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)) :=
    hTU.below
  obtain ⟨hraw, hlfr, hgram, hrows⟩ := hb.complete_caps
  have hsc : ClosedStrategyBelow T (scaleStrategy (earlyDataShared K)) :=
    hrows.transitive ((ClosedStaticThresholds.inf_below_left _ _).transitive
      (ClosedStaticThresholds.inf_below_left _ _))
  have hv : PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T :=
    ⟨⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hlc, hTU.I₁_eq, fun m p => by
      rw [hH m]
      exact closed_standing_clauses K A Wseq gseq hg m p, fun _ => hfam.toUnorientedFamily⟩,
      hC, closedScaleBudget_of_below hsc,
      fun _ _ _ _ hεr hΛz _ _ F => closedRowOuts_of_below hC hrows F hεr hΛz⟩
  have hNb : T.Nb = maxNb := hTU.Nb_eq
  have hcw : T.cw = maxCw := hTU.cw_eq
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
    obtain ⟨-, hed⟩ := C.scale_bounds (stageCwAt_nonneg R.stage 0) R.stage.sig_zero_le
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
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      Nonempty (ClosedStaticRegister (earlyDataShared K) T) ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T,
        ((∀ j, 0 < (earlyDataShared K).Ξ j (R.stage.Γ j) ∧ 0 < R.stage.Sig j ∧
            128 * ((earlyDataShared K).Ξ j (R.stage.Γ j))⁻¹ * R.stage.Sig j ≤ 1 / 5 ∧
            0 ≤ R.stage.e j) ∧
          5 / 3 * (earlyDataShared K).Ξ 0 (R.stage.Γ 0) * R.stage.Sig 0 < R.stage.c 0 ∧
          R.stage.c 0 ≤ 1 / 512 ∧
          (5 / 3 * (earlyDataShared K).Ξ 0 (R.stage.Γ 0) * R.stage.Sig 0 * gafCutoffConstant *
              gafDerivativeBound + (earlyDataShared K).Ξ 0 (R.stage.Γ 0) * gafDerivativeBound +
              R.stage.e 0) < R.stage.c 0 ∧
          R.stage.c 0 ≤ 4 * gafKappa / 5 ∧ R.stage.c 0 ≤ 3 * R.stage.Sig 1 / 10 ∧
          (R.stage.c 0 + (5 / 3 * (earlyDataShared K).Ξ 1 (R.stage.Γ 1) * R.stage.Sig 1 +
              (1 + (earlyDataShared K).Ξ 1 (R.stage.Γ 1)) * R.stage.c 0)) < R.stage.c 1 ∧
          R.stage.c 1 ≤ 1 / 512 ∧
          ((5 / 3 * (earlyDataShared K).Ξ 1 (R.stage.Γ 1) * R.stage.Sig 1 +
              (1 + (earlyDataShared K).Ξ 1 (R.stage.Γ 1)) * R.stage.c 0) * gafCutoffConstant *
              (gafDerivativeBound + R.stage.c 0) +
              (earlyDataShared K).Ξ 1 (R.stage.Γ 1) * (gafDerivativeBound + R.stage.c 0) +
              R.stage.e 1 + 2 * R.stage.c 0) < R.stage.c 1 ∧
          R.stage.c 1 ≤ 4 * gafKappa / 5 ∧ R.stage.c 1 ≤ 3 * R.stage.Sig 2 / 10 ∧
          (R.stage.c 1 + (5 / 3 * (earlyDataShared K).Ξ 2 (R.stage.Γ 2) * R.stage.Sig 2 +
              (1 + (earlyDataShared K).Ξ 2 (R.stage.Γ 2)) * R.stage.c 1)) < R.stage.c 2 ∧
          R.stage.c 2 ≤ 1 / 512 ∧
          ((5 / 3 * (earlyDataShared K).Ξ 2 (R.stage.Γ 2) * R.stage.Sig 2 +
              (1 + (earlyDataShared K).Ξ 2 (R.stage.Γ 2)) * R.stage.c 1) * gafCutoffConstant *
              (gafDerivativeBound + R.stage.c 1) +
              (earlyDataShared K).Ξ 2 (R.stage.Γ 2) * (gafDerivativeBound + R.stage.c 1) +
              R.stage.e 2 + 2 * R.stage.c 1) < R.stage.c 2) ∧
        100 * (gafDerivativeBound + 1) *
            (1 + gafCutoffConstant + 1 * stageCwAt R.stage 0 / R.stage.Sig 0) ≤
          closedStaticScaleConstant (earlyDataShared K) T R.stage ∧
        (∀ j, 2 * stageCwAt R.stage j / R.stage.Sig j ≤
          closedStaticScaleConstant (earlyDataShared K) T R.stage / 100) ∧
        closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.excl.Δ *
          R.later.scale.Λ < 1 / 10 ^ 6 ∧
        ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
          ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
            ∃ F : ClosedFamilyInstanceDensity K R M δ εr Λz,
              ∃ sel : Fin 3 → BlockSpace (fun _ : GlobalBlockIndex F.family.toLocalChartFamily
                  F.family.zero => ℝ²) → M.X,
                (∀ st, ∀ x ∈ gafCloudEnlarged F.family.toLocalChartFamily F.family.zero st,
                  cgpProjMap F.family.toLocalChartFamily F.family.zero
                    (gafStageTags F.family.toLocalChartFamily F.family.zero st) (sel st x) = x) ∧
                ∃ C : StageChain F.family.toLocalChartAtlas K
                    (fun j => (earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig
                    R.stage.e R.stage.c (stageCwAt R.stage),
                  C.sel = sel := by
  obtain ⟨T, hv, hTU, -, hNb, hcw, hR⟩ := register_yields_chain K hK A hA Wseq gseq hf hg
  refine ⟨T, hTU, hv, exists_closedStaticRegister _ T, fun R => ⟨R.stage.chain_numbers,
    R.stage.chain_scaleConstant_le hNb hcw, R.stage.smv_le_scaleConstant hNb hcw,
    R.later.regScale_Cρ, ?_⟩⟩
  obtain ⟨-, εr, -, Λz, δc, -, -, ht⟩ := hR R
  refine ⟨εr, δc, Λz, fun m hm => ?_⟩
  obtain ⟨M, F, -, -, -, -, -, -, hchain⟩ := ht m hm
  have : ConnectedSpace (Wseq m).Carrier := (hf m).connected
  have : Nonempty M.X := ⟨M.ψ.symm (Classical.arbitrary (Wseq m).Carrier)⟩
  obtain ⟨sel, hsel⟩ := exists_gafSelection F.family.toLocalChartAtlas
  obtain ⟨C, hC, -⟩ := hchain sel hsel
  exact ⟨M, F, sel, hsel, C, hC⟩

end DifferentialGeometry.Geometry.Collapse
