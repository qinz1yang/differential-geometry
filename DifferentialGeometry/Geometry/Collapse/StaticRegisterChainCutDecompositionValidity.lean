import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCutDecompositionCaps
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsNumericsOfRegister
import DifferentialGeometry.Geometry.Fibration.StageChainSlimCutChoice
import DifferentialGeometry.Geometry.Fibration.ZeroExclusionFourPieceCover
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedOrientedRealization
import DifferentialGeometry.Geometry.Collapse.CurvatureScale
import DifferentialGeometry.Geometry.Collapse.GraphManifold
import DifferentialGeometry.Geometry.Collapse.LocalExport.ClosedMemberModel
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyApplications
import DifferentialGeometry.Geometry.Collapse.RescaledLimits.RankExclusion
import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCaps
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainE
import DifferentialGeometry.Geometry.Collapse.ClosedGeometricExportsOfRows
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainOrientedRowsSource
import DifferentialGeometry.Geometry.Collapse.StaticRegisterComplete
import DifferentialGeometry.Geometry.Collapse.StaticRegisterNbBinding
import DifferentialGeometry.Geometry.Collapse.StaticRegisterRows
import DifferentialGeometry.Geometry.Collapse.ClosedStaticRegisterConstruction
import DifferentialGeometry.Geometry.Collapse.StaticRegisterSharedModulus
import DifferentialGeometry.Geometry.Collapse.ClosedFamilyDensity
import DifferentialGeometry.Geometry.Collapse.ClosedFamilyOrientation
import DifferentialGeometry.Geometry.Collapse.StaticRegisterPartialRowsStrategy
import DifferentialGeometry.Geometry.Collapse.StaticRegisterThresholdValidityRows
import DifferentialGeometry.Geometry.Collapse.StaticRegisterValidity
import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
import DifferentialGeometry.Geometry.Fibration.StageChainCutChoice
import DifferentialGeometry.Geometry.Fibration.SlimRemainderExclusion
import DifferentialGeometry.Geometry.Fibration.StageChainSlimZeroFaces
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Pullback.Cross
import DifferentialGeometry.Geometry.TensorField.Defs
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem register_yields_fdcFacts_head (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      T.Nb = maxNb ∧ T.cw = maxCw ∧
      Nonempty (ClosedStaticRegister (earlyDataShared K) T) ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, R.later.tail ≤ n ∧ ∀ m, n ≤ m → ∃ M : ClosedModel (Wseq m) (gseq m),
          M.gX = Diffeomorph.pullbackMetricCross (gseq m) M.ψ ∧ Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : ClosedChainOrientedRowsSource K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            Nonempty (ClosedRowsNumerics S) ∧ ∀ B : ClosedStageBases S,
              ClosedCutDecompositionFactsForAllChoices S B := by
  classical
  have h2 := fun (Δ β₂ Λ : ℝ) (h : 100 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 / 1000000 ∧ 0 < Λ) =>
    eventually_edge_compact_domain_of_zero_excluded h.1 h.2.1 h.2.2.1 h.2.2.2
  choose! Lc₂ η₂ hLc₂ hη₂ w₂ hw₂ ht₂ using h2
  have h4 := fun (Δ β₂ Λ : ℝ) (h : 100 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 / 1000000 ∧ 0 < Λ) =>
    eventually_four_piece_cover_of_zero_domain_union h.1 h.2.1 h.2.2.1 h.2.2.2
  choose! Lc₄ η₄ hLc₄ hη₄ w₄ hw₄ ht₄ using h4
  obtain ⟨U', hU'U, hchain⟩ := exists_chainEStrategy K
    ((closedStrategyCompleteC (earlyDataShared K)).withFdcCaps
      (fun Δ β₂ Λ => max (Lc₂ Δ β₂ Λ) (Lc₄ Δ β₂ Λ))
      (fun Δ β₂ Λ => min (η₂ Δ β₂ Λ) (η₄ Δ β₂ Λ))
      (fun Δ β₂ Λ => min (w₂ Δ β₂ Λ) (w₄ Δ β₂ Λ)))
  obtain ⟨T, hTU', hH, hlc18, hfam⟩ :=
    exists_oriented_closed_realization K hK A hA Wseq gseq hf hg U'
  have hTU := hTU'.trans hU'U
  have hT0 := hTU.trans (ClosedStaticThresholds.withFdcCaps_refines _ _ _ _)
  obtain ⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hC⟩ := earlyDataShared_fields K
  have hb : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)) :=
    hT0.below
  obtain ⟨-, -, -, hrows⟩ := hb.complete_caps
  have hsc : ClosedStrategyBelow T (scaleStrategy (earlyDataShared K)) :=
    hrows.transitive ((ClosedStaticThresholds.inf_below_left _ _).transitive
      (ClosedStaticThresholds.inf_below_left _ _))
  have hv : PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T :=
    ⟨⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hlc18, hT0.I₁_eq, fun m p => by
      rw [hH m]
      exact closed_standing_clauses K A Wseq gseq hg m p, fun _ => hfam.toDensity.toUnorientedFamily⟩,
      hC, closedScaleBudget_of_below hsc,
      fun _ _ _ _ hεr hΛz _ _ F => closedRowOuts_of_below hC hrows F hεr hΛz⟩
  refine ⟨T, hT0, hv, hT0.Nb_eq, hT0.cw_eq, exists_closedStaticRegister _ T, fun R => ?_⟩
  obtain ⟨εrF, δ'F, ΛzF, hF⟩ := hfam
  obtain ⟨hεr0, hεr14, hεrε₀, -, -, hΛz, δc, -, -, ht⟩ := hF R
  generalize εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
    R.later.split.β₁ = εr at hεr0 hεr14 hεrε₀ ht
  generalize ΛzF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
    R.later.split.β₁ = Λz at hΛz ht
  refine ⟨εr, δc, Λz, hεr0, hεr14, ?_⟩
  have hΔ100 : 100 ≤ R.later.excl.Δ := R.later.hundred_lt_Δ.le
  have hβ₂1 : R.later.excl.β₂ < 1 / 1000000 := by
    have := R.later.β₂_lt_audit
    norm_num at this ⊢
    exact this
  have hcond : 100 ≤ R.later.excl.Δ ∧ 0 < R.later.excl.β₂ ∧ R.later.excl.β₂ < 1 / 1000000 ∧
      0 < R.later.scale.Λ := ⟨hΔ100, R.later.β₂_pos, hβ₂1, R.later.Λ_pos⟩
  have hη₀p : 0 < min (η₂ R.later.excl.Δ R.later.excl.β₂ R.later.scale.Λ)
      (η₄ R.later.excl.Δ R.later.excl.β₂ R.later.scale.Λ) :=
    lt_min (hη₂ _ _ _ hcond) (hη₄ _ _ _ hcond)
  have hw₀p : 0 < min (w₂ R.later.excl.Δ R.later.excl.β₂ R.later.scale.Λ)
      (w₄ R.later.excl.Δ R.later.excl.β₂ R.later.scale.Λ) :=
    lt_min (hw₂ _ _ _ hcond) (hw₄ _ _ _ hcond)
  obtain ⟨hμΔ, hw, hb, hβ1, hLcT⟩ := R.fdcCaps hTU.below hη₀p hw₀p
  have hne : ∀ m, Nonempty (ClosedModel (Wseq m) (gseq m)) := fun m =>
    nonempty_closedModel (Wseq m) (gseq m) (hf m)
  let M' : ∀ m, ClosedModel (Wseq m) (gseq m) := fun m =>
    if h : R.later.tail ≤ m then Classical.choose (ht m h) else Classical.choice (hne m)
  have hM' : ∀ m (h : R.later.tail ≤ m),
      Nonempty (ClosedFamilyInstanceOriented K R (M' m) δc εr Λz) := fun m h => by
    have e : M' m = Classical.choose (ht m h) := dite_eq_left h
    rw [e]
    exact (Classical.choose_spec (ht m h)).1
  have hstand : ∀ m (p : (M' m).X), ENNReal.ofReal (((m : ℝ) + 2) *
      firstVolumeScale (M' m).gX p ((m : ℝ) + 2)⁻¹) ≤ curvatureRadius (M' m).gX p := fun m p => by
    have h := (closed_standing_clauses K A Wseq gseq hg m ((M' m).ψ p)).1
    rwa [← (M' m).firstVolumeScale_eq, ← (M' m).curvatureRadius_eq] at h
  have htend : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hwc : R.later.scale.w < 4 * Real.pi / 3 := R.later.w_lt.trans_le (min_le_right _ _)
  have ev2 := ht₂ _ _ _ hcond R.later.scale.w R.later.w_pos
    (hw.trans_le (min_le_left _ _)) hwc (fun m => (M' m).X) (fun m => (M' m).gX)
    (fun m => (M' m).hmetric) (fun m : ℕ => (m : ℝ) + 2) htend hstand
  have ev4 := ht₄ _ _ _ hcond R.later.scale.w R.later.w_pos
    (hw.trans_le (min_le_right _ _)) hwc (fun m => (M' m).X) (fun m => (M' m).gX)
    (fun m => (M' m).hmetric) (fun m : ℕ => (m : ℝ) + 2) htend hstand
  obtain ⟨n, hn⟩ := eventually_atTop.mp (ev2.and ev4)
  refine ⟨max n R.later.tail, le_max_right _ _, fun m hm => ?_⟩
  have hmt : R.later.tail ≤ m := (le_max_right _ _).trans hm
  obtain ⟨hn2, hn4⟩ := hn m ((le_max_left _ _).trans hm)
  have hMm : M' m = Classical.choose (ht m hmt) := dite_eq_left hmt
  obtain ⟨F⟩ := hM' m hmt
  have : ConnectedSpace (Wseq m).Carrier := (hf m).connected
  refine ⟨M' m, (M' m).metric_eq, ⟨(M' m).ψ.symm (Classical.arbitrary (Wseq m).Carrier)⟩,
    fun x₀ => ?_⟩
  obtain ⟨C, hCx⟩ := hchain T hTU'.below R F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections hεr0.le hεrε₀
    hΛz x₀
  refine ⟨⟨F, C⟩, hCx, ⟨closedRowsNumerics_of_register hT0.below hT0.Nb_eq hT0.cw_eq
    (by linarith only [hεr14]) ⟨F, C⟩⟩, fun B => ⟨fun D => ?_⟩⟩
  have hεr2 : εr < 1 / 2 := by linarith only [hεr14]
  have he : R.later.err.co.e₀ ≤ 1 / 1000 := (R.later.e₀_lt.trans_le (min_le_left _ _)).le
  have hwin : ∀ p, firstVolumeScale (M' m).gX p R.later.scale.w / 2 ≤ F.ρ p ∧
      F.ρ p ≤ 2 * firstVolumeScale (M' m).gX p
        (R.later.scale.w / (2 * (1 + 2 * R.later.scale.Λ⁻¹) ^ 3)) := fun p =>
    ⟨(F.ρ_bounds p).1.le, (F.ρ_bounds p).2.le⟩
  have hβ3 : R.β 3 ≤ threeSplittingExclusionThreshold.{0, 0} := by
    rw [R.β_three]
    exact R.later.β₃_lt.le.trans hlc18
  have hβ2 : R.β 2 < 1 / 1000000 := by
    rw [R.β_two]
    exact hβ₂1
  have hb6 : R.later.split.b < 1 / 1000000 := by
    have := R.later.b_lt_audit
    norm_num at this ⊢
    exact this
  have hs6 : R.later.err.s < 1 / 1000000 := by
    have := R.later.s_lt_audit
    norm_num at this ⊢
    exact this
  have hLmax : max (Lc₂ R.later.excl.Δ R.later.excl.β₂ R.later.scale.Λ)
      (Lc₄ R.later.excl.Δ R.later.excl.β₂ R.later.scale.Λ) ≤ R.later.Lmax := by
    have h1 := R.later.T₀_le_V
    have h2 := R.later.four_hundred_mul_V_lt_Lmax
    have h3 := R.later.T₀_pos
    linarith only [hLcT, h1, h2, h3]
  have hσc : R.later.err.co.qe ≤ 1 / 10 ^ 12 := by
    have h1 : R.later.err.co.qe < R.later.circle.θe ^ 2 / 10 ^ 8 :=
      R.later.qe_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h2 := R.later.θe_lt_hundredth
    have h3 := R.later.θe_pos
    have h4 : R.later.circle.θe ^ 2 / 10 ^ 8 ≤ 1 / 10 ^ 12 := by
      rw [div_le_iff₀ (by norm_num)]
      nlinarith only [h2, h3]
    exact h1.le.trans h4
  obtain ⟨hSeq, -, hSreg, hScollar, -⟩ :=
    StageChainWithAdjustmentBound.cutChoice_slim_spec (P := F.family) C hεr2 D.toStageChainCutChoice
  have hSfar : ∀ q ∈ D.M₂, ∀ k (hk : k ∈ F.family.slim.centres),
      dist q k < 9 * R.later.excl.Δ * F.ρ k →
        10 * R.later.excl.Δ ≤ |(F.family.slim.centre k hk).coord q| := fun q hq k hk hd =>
    C.toStageChainWithPlanes.slim_far_of_relint (subset_union_left.trans D.K₃_req)
      (M₁ := C.toStageChainWithPlanes.outsideZeroUnionInterior) (Msl := D.slimSet)
      (fun p hp hpK => by rw [hSeq]; exact ⟨hp, hpK⟩) (by rwa [D.M₂_eq] at hq) hk hd
  have K2 := hn2 F.ρ F.ρ_pos hwin R.later.scale.Λ R.β R.later.err.co.qs K R.later.err.co.qe
    R.later.err.bd.μ R.later.split.b R.later.err.s R.later.err.wk.b' R.later.err.wk.s'
    R.later.err.co.ε R.later.circle.γc R.later.circle.βc R.later.Lmax R.later.err.bd.τ
    R.later.circle.γ δc εr R.later.err.co.e₀ R.later.split.T₀ R.later.split.V R.later.err.co.ve
    R.later.err.co.ζ Λz (M' m).orientation hβ3 hβ2 hb6
    (hb.trans_le (min_le_left _ _)).le hs6 (hβ1.trans_le (min_le_left _ _)).le
    ((le_max_left _ _).trans hLmax) R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le hσc hμΔ hεr2 he
    F.family K (fun j => (earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig
    R.stage.e R.stage.c (stageCwAt R.stage) C.toStageChainWithPlanes C.zeroUnion D.slimSet
    (interior C.zeroUnion)ᶜ D.M₂ rfl rfl D.M₂_eq hSfar
  obtain ⟨hEq, -, -⟩ := K2
  obtain ⟨hAc, hM3c, hM2eq, -, hcov, h1, h2, h3, h4, h5, h6⟩ := hn4 F.ρ F.ρ_pos hwin
    R.later.scale.Λ R.β R.later.err.co.qs K R.later.err.co.qe
    R.later.err.bd.μ R.later.split.b R.later.err.s R.later.err.wk.b' R.later.err.wk.s'
    R.later.err.co.ε R.later.circle.γc R.later.circle.βc R.later.Lmax R.later.err.bd.τ
    R.later.circle.γ δc εr R.later.err.co.e₀ R.later.split.T₀ R.later.split.V R.later.err.co.ve
    R.later.err.co.ζ Λz (M' m).orientation hβ3 hβ2 hb6
    (hb.trans_le (min_le_right _ _)).le hs6 (hβ1.trans_le (min_le_right _ _)).le
    ((le_max_right _ _).trans hLmax) R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le hσc hμΔ hεr2 he
    F.family K (fun j => (earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig
    R.stage.e R.stage.c (stageCwAt R.stage) C.toStageChainWithPlanes C.zeroUnion D.slimSet
    (interior C.zeroUnion)ᶜ D.M₂ D.edgeSet D.M₃ rfl rfl D.M₂_eq hEq D.M₃_eq
    (by rw [hSeq]; exact inter_subset_left) hSreg hScollar hSfar
  exact ⟨hAc, hM3c, hM2eq, hcov, h1, h2, h3, h4, h5, h6⟩

end DifferentialGeometry.Geometry.Collapse
