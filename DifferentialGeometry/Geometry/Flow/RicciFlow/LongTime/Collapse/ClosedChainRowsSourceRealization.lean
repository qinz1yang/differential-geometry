module

public import DifferentialGeometry.Geometry.Collapse.CircleStageProjection
public import DifferentialGeometry.Geometry.Collapse.EdgeStageProjection
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainE
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainOrientedRowsSource
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSmoothBases
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterComplete
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterVolumeExit
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterWholeSupportCountInstance
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeScaleBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedOrientedRealization

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

universe u

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K)}
  {R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

end ClosedChainOrientedRowsSource

section
local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_oriented_stage_chain_with_scale_bounds_of_density (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T ∧
      Collapse.ClosedStaticStrategyRefines T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) ∧
      Collapse.closedFamilyAtOriented K Wseq gseq T ∧ T.Nb = Collapse.maxNb ∧ T.cw = Collapse.maxCw ∧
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
            ∃ F : Collapse.ClosedFamilyInstanceOriented K R M δcone εr Λz,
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
              ∀ x₀ : M.X,
                ∃ C : Collapse.StageChainWithAdjustmentBound F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections K
                    (fun j => (Collapse.earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig
                    R.stage.e R.stage.c (Collapse.stageCwAt R.stage) (Collapse.registerCadj K),
                  C.x₀ = x₀ ∧ R.stage.c 2 < 1 / 100000 ∧
                  (1 + 2 * Collapse.cgpProfileBound) * (5 / 4 * R.stage.c 2) < 1 / 1000 ∧ ∀ p : M.X,
                    MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) C.toChain.scale p ∧
                    |C.toChain.scale p - F.ρ p| ≤
                      Collapse.closedStaticScaleConstant (Collapse.earlyDataShared K) T R.stage * R.later.scale.Λ *
                        F.ρ p ∧
                    (∀ v : TangentSpace 𝓘(ℝ, E3) p, |mvfderiv 𝓘(ℝ, E3) C.toChain.scale p v| ≤
                      Collapse.closedStaticScaleConstant (Collapse.earlyDataShared K) T R.stage * R.later.scale.Λ *
                        Real.sqrt (M.gX.inner p v v)) ∧
                    0 < C.toChain.scale p := by
  obtain ⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hC⟩ := Collapse.earlyDataShared_fields K
  obtain ⟨U', hU'U, hchain⟩ :=
    Collapse.exists_chainEStrategy K (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K))
  obtain ⟨T, hTU', hH, hlc, hfam⟩ :=
    exists_oriented_closed_realization K hK A hA Wseq gseq hf hg U'
  have hTU : Collapse.ClosedStaticStrategyRefines T
      (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) := hTU'.trans hU'U
  have hbU' : Collapse.ClosedStrategyBelow T U' := hTU'.below
  have hb : Collapse.ClosedStrategyBelow T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) :=
    hTU.below
  obtain ⟨hraw, hlfr, hgram, hrows⟩ := hb.complete_caps
  have hsc : Collapse.ClosedStrategyBelow T (Collapse.scaleStrategy (Collapse.earlyDataShared K)) :=
    hrows.transitive ((Collapse.ClosedStaticThresholds.inf_below_left _ _).transitive
      (Collapse.ClosedStaticThresholds.inf_below_left _ _))
  have hv : Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T := by
    refine ⟨?_, hC, Collapse.closedScaleBudget_of_below hsc, ?_⟩
    · refine ⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hlc, hTU.I₁_eq, ?_, ?_⟩
      · intro m p
        rw [hH m]
        exact Collapse.closed_standing_clauses K A Wseq gseq hg m p
      · intro _
        exact hfam.toDensity.toUnorientedFamily
    · intro _ _ _ _ hεr hΛz _ _ F
      exact Collapse.closedRowOuts_of_below hC hrows F hεr hΛz
  have hNb : T.Nb = Collapse.maxNb := hTU.Nb_eq
  have hcw : T.cw = Collapse.maxCw := hTU.cw_eq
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
      obtain ⟨-, hed⟩ := C.toChain.scale_bounds (Collapse.stageCwAt_nonneg R.stage 0)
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

end

theorem exists_closedFamily_with_oriented_chain (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.ClosedStaticStrategyRefines T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) ∧
      Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T ∧
      T.Nb = Collapse.maxNb ∧ T.cw = Collapse.maxCw ∧
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T, ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
        ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧ ∀ x₀ : M.X,
          ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ := by
  obtain ⟨T, hT⟩ := exists_oriented_stage_chain_with_scale_bounds_of_density K hK A hA Wseq gseq hf hg
  refine ⟨T, hT.2.1, hT.1, hT.2.2.2.1, hT.2.2.2.2.1, fun R => ?_⟩
  obtain ⟨εr, -, Λz, δc, -, -, ht⟩ := (hT.2.2.2.2.2 R).2
  refine ⟨εr, δc, Λz, fun m hm => ?_⟩
  obtain ⟨M, F, hF⟩ := ht m hm
  have : ConnectedSpace (Wseq m).Carrier := (hf m).connected
  refine ⟨M, ⟨M.ψ.symm (Classical.arbitrary (Wseq m).Carrier)⟩, fun x₀ => ?_⟩
  obtain ⟨C, hC⟩ := hF.2.2.2.2.2.2 x₀
  exact ⟨⟨F, C⟩, hC.1⟩

section
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K)}
  {R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

end ClosedChainOrientedRowsSource

theorem register_yields_edgeStage (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.ClosedStaticStrategyRefines T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) ∧
      T.Nb = Collapse.maxNb ∧ T.cw = Collapse.maxCw ∧
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T, ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
        ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧ ∀ x₀ : M.X,
          ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ E : EdgeHeightSubmersion (Wseq m), E.parent = S.edgeParent ∧
              E.level = 4 * R.later.excl.Δ := by
  obtain ⟨T, hTU, -, hNb, hcw, hR⟩ := exists_closedFamily_with_oriented_chain K hK A hA Wseq gseq hf hg
  refine ⟨T, hTU, hNb, hcw, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, ht⟩ := hR R
  refine ⟨εr, δ, Λz, fun m hm => ?_⟩
  obtain ⟨M, hne, hS⟩ := ht m hm
  refine ⟨M, hne, fun x₀ => ?_⟩
  obtain ⟨S, hS0⟩ := hS x₀
  exact ⟨S, hS0, S.edgeStageProjection S.smoothBases,
    S.edgeStageProjection_parent S.smoothBases, S.edgeStageProjection_level S.smoothBases⟩

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K)}
  {R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

end ClosedChainOrientedRowsSource

theorem register_yields_circleStage (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{0})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.ClosedStaticStrategyRefines T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) ∧
      T.Nb = Collapse.maxNb ∧ T.cw = Collapse.maxCw ∧
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T, ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
        ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧ ∀ x₀ : M.X,
          ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ E : SmoothSubmersion (Wseq m) 2, E.parent = S.circleParent := by
  obtain ⟨T, hTU, -, hNb, hcw, hR⟩ := exists_closedFamily_with_oriented_chain K hK A hA Wseq gseq hf hg
  refine ⟨T, hTU, hNb, hcw, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, ht⟩ := hR R
  refine ⟨εr, δ, Λz, fun m hm => ?_⟩
  obtain ⟨M, hne, hS⟩ := ht m hm
  refine ⟨M, hne, fun x₀ => ?_⟩
  obtain ⟨S, hS0⟩ := hS x₀
  exact ⟨S, hS0, S.circleStageProjection S.smoothBases, rfl⟩

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K)}
  {R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

end ClosedChainOrientedRowsSource

namespace ClosedStageBases

variable {K : ℕ} {T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K)}
  {R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
  {S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz}

end ClosedStageBases

theorem register_yields_bases (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.ClosedStaticStrategyRefines T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) ∧
      Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T ∧
      T.Nb = Collapse.maxNb ∧ T.cw = Collapse.maxCw ∧
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T, ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
        ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧ ∀ x₀ : M.X,
          ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ B : Collapse.ClosedStageBases S, B = S.bases74 ∧
              (∀ j p, S.toE.toRowsSource.stageMap j p =
                S.chain.toChain.laterTransport j (S.chain.toChain.stageMap j p)) ∧
              ∀ j, MapsTo (S.toE.toRowsSource.stageMap j)
                (Collapse.gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas j)
                (S.chain.toChain.finalBase j) := by
  obtain ⟨T, hTU, hv, hNb, hcw, hR⟩ := exists_closedFamily_with_oriented_chain K hK A hA Wseq gseq hf hg
  refine ⟨T, hTU, hv, hNb, hcw, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, ht⟩ := hR R
  refine ⟨εr, δ, Λz, fun m hm => ?_⟩
  obtain ⟨M, hne, hS⟩ := ht m hm
  refine ⟨M, hne, fun x₀ => ?_⟩
  obtain ⟨S, hS0⟩ := hS x₀
  refine ⟨S, hS0, S.bases74, rfl, ?_, ?_⟩
  · intro j p
    exact S.bases74.stageMap_ident j p
  · intro j
    exact S.bases74.mapsTo j

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K)}
  {R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

end ClosedChainOrientedRowsSource

namespace SmoothStageBasis

variable {K : ℕ} {T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K)}
  {R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
  {S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz}

end SmoothStageBasis

theorem register_yields_smoothBases (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.ClosedStaticStrategyRefines T (Collapse.closedStrategyCompleteC (Collapse.earlyDataShared K)) ∧
      Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T ∧
      T.Nb = Collapse.maxNb ∧ T.cw = Collapse.maxCw ∧
      ∀ R : Collapse.ClosedStaticRegister (Collapse.earlyDataShared K) T, ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
        ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧ ∀ x₀ : M.X,
          ∃ S : Collapse.ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ Ab : Collapse.SmoothStageBases S, Ab = S.smoothBases ∧
              (∀ j, IsOpen (Collapse.gafStageDomain5
                S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas j)) ∧
              (∀ j p, S.toE.toRowsSource.stageMap j p =
                S.chain.toChain.laterTransport j (S.chain.toChain.stageMap j p)) ∧
              (let _ := Ab.circleChartedSpace
               IsManifold 𝓘(ℝ, ℝ²) ∞ (S.chain.toChain.finalBase 0)) := by
  obtain ⟨T, hTU, hv, hNb, hcw, hR⟩ := exists_closedFamily_with_oriented_chain K hK A hA Wseq gseq hf hg
  refine ⟨T, hTU, hv, hNb, hcw, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, ht⟩ := hR R
  refine ⟨εr, δ, Λz, fun m hm => ?_⟩
  obtain ⟨M, hne, hS⟩ := ht m hm
  refine ⟨M, hne, fun x₀ => ?_⟩
  obtain ⟨S, hS0⟩ := hS x₀
  exact ⟨S, hS0, S.smoothBases, rfl, S.smoothBases.proj.domain_open,
    S.smoothBases.stageMap_ident, S.smoothBases.circle_isManifold.1⟩

end

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
