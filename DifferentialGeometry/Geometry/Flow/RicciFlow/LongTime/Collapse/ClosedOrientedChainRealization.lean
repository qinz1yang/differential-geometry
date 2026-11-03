module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainE
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterComplete
public import DifferentialGeometry.Geometry.Fibration.EdgeScaleBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedOrientedRealization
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

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem exists_oriented_stage_chain_with_scale_bounds_of_density (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      closedFamilyAtOriented K Wseq gseq T ∧ T.Nb = maxNb ∧ T.cw = maxCw ∧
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
          ∃ M : ClosedModel (Wseq m) (gseq m),
            ∃ F : ClosedFamilyInstanceOriented K R M δcone εr Λz,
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
              ∀ x₀ : M.X,
                ∃ C : StageChainWithAdjustmentBound F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections K
                    (fun j => (earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig
                    R.stage.e R.stage.c (stageCwAt R.stage) (registerCadj K),
                  C.x₀ = x₀ ∧ R.stage.c 2 < 1 / 100000 ∧
                  (1 + 2 * cgpProfileBound) * (5 / 4 * R.stage.c 2) < 1 / 1000 ∧ ∀ p : M.X,
                    MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) C.toChain.scale p ∧
                    |C.toChain.scale p - F.ρ p| ≤
                      closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.scale.Λ *
                        F.ρ p ∧
                    (∀ v : TangentSpace 𝓘(ℝ, E3) p, |mvfderiv 𝓘(ℝ, E3) C.toChain.scale p v| ≤
                      closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.scale.Λ *
                        Real.sqrt (M.gX.inner p v v)) ∧
                    0 < C.toChain.scale p := by
  obtain ⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hC⟩ := earlyDataShared_fields K
  obtain ⟨U', hU'U, hchain⟩ :=
    exists_chainEStrategy K (closedStrategyCompleteC (earlyDataShared K))
  obtain ⟨T, hTU', hH, hlc, hfam⟩ :=
    exists_oriented_closed_realization K hK A hA Wseq gseq hf hg U'
  have hTU : ClosedStaticStrategyRefines T
      (closedStrategyCompleteC (earlyDataShared K)) := hTU'.trans hU'U
  have hbU' : ClosedStrategyBelow T U' := hTU'.below
  have hb : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)) :=
    hTU.below
  obtain ⟨hraw, hlfr, hgram, hrows⟩ := hb.complete_caps
  have hsc : ClosedStrategyBelow T (scaleStrategy (earlyDataShared K)) :=
    hrows.transitive ((ClosedStaticThresholds.inf_below_left _ _).transitive
      (ClosedStaticThresholds.inf_below_left _ _))
  have hv : PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T := by
    refine ⟨?_, hC, closedScaleBudget_of_below hsc, ?_⟩
    · refine ⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hlc, hTU.I₁_eq, ?_, ?_⟩
      · intro m p
        rw [hH m]
        exact closed_standing_clauses K A Wseq gseq hg m p
      · intro _
        exact hfam.toDensity.toUnorientedFamily
    · intro _ _ _ _ hεr hΛz _ _ F
      exact closedRowOuts_of_below hC hrows F hεr hΛz
  have hNb : T.Nb = maxNb := hTU.Nb_eq
  have hcw : T.cw = maxCw := hTU.cw_eq
  refine ⟨T, hv, hTU, hfam, hNb, hcw, ?_⟩
  intro R
  constructor
  · obtain ⟨hCeq, hst, hCρ⟩ := R.scaleConstant_maxNb hNb hcw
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
      R.later.scale R.later.split.b R.later.split.β₁, δc, hδc0, hδc, ?_⟩
    intro m hm
    obtain ⟨M, ⟨F⟩, -, -⟩ := ht m hm
    let Fd := F.toDensityInstance
    have hcount := Fd.wholeSupportCounts hN hrows.below_partialRows
    refine ⟨M, F, Fd.raw_buffer hraw, (Fd.gram hgram).1,
      fun p => Fd.volume_exit hv.toPartialClosedStaticThresholdValidity p,
      hcount.1, hcount.2.1, ?_, ?_⟩
    · intro j hj
      exact Fd.edge_maps hlfr j hj
    · intro x₀
      obtain ⟨C, hCx⟩ :=
        hchain T hbU' R (X := M.X) (g := M.gX) (hmetric := M.hmetric)
          (ρ := F.ρ) (hρ := F.ρ_pos) (Kf := K)
          F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections hεr0.le hεrε₀ hΛz x₀
      obtain ⟨-, hed⟩ := C.toChain.scale_bounds (stageCwAt_nonneg R.stage 0)
        R.stage.sig_zero_le
      have hdom := R.stage.chain_scaleConstant_le hNb hcw
      have hΛ : 0 ≤ R.later.scale.Λ := R.later.Λ_pos.le
      have hscaled := mul_le_mul_of_nonneg_right hdom hΛ
      obtain ⟨-, -, hc5, hβ⟩ := R.stage.c_two_bounds
      refine ⟨C, hCx, hc5, hβ, ?_⟩
      intro p
      obtain ⟨hdiff, hval, hder, hpos⟩ := hed p
      have hρp := F.ρ_pos p
      refine ⟨hdiff, ?_, ?_, hpos⟩
      · exact hval.trans (mul_le_mul_of_nonneg_right hscaled hρp.le)
      · intro v
        exact (hder v).trans (mul_le_mul_of_nonneg_right hscaled (Real.sqrt_nonneg _))

end DifferentialGeometry.Geometry.Collapse
