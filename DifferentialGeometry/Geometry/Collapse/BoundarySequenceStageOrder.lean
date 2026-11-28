module

public import DifferentialGeometry.Geometry.Collapse.BoundarySequenceValidityBridge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspPhysical
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspRequest
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeFamilyCentreClosure
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamilyWithRankBound
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollarCompletionCore
public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterWithDetailedErrors
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRealization

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

def PartialBoundaryFamilyOnSeq (K : ℕ) (A : ℝ → ℝ) {δStar : ℝ}
    (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
    (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
    (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1)))
    {D : BoundaryEarlyData} {T : BoundaryThresholdsWithDetailedErrors D} (R : BoundaryRegisterWithRefinedErrors D T)
    (βd εN εr δ' Λz : ℝ) : Prop :=
  0 < εr ∧ εr < 1 / 4 ∧ εr < R.later.err.co.ε₀ ∧ 0 < δ' ∧ 0 < Λz ∧
    20 * Λz ≤ (T.toClosed R.ϑ R.shortErr R.bcgErr).T₀Low R.stage R.later.circle R.later.excl
      R.later.err R.later.scale R.later.split.b R.later.split.β₁ ∧
    ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ n : ℕ, R.tail ≤ n →
      BoundaryCollarCompletion (W n) (g n) K A (boundaryCounterexampleRatio δStar (n + 1)) (B n)
        ((n + 1 : ℕ) : ℝ) R.later.scale.Λ R.later.scale.w
        (closedBetaByDimension R.later.split.β₁ R.later.excl) R.later.excl.Δ R.later.err.co.qs
        R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s R.later.err.wk.b'
        R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc R.later.Lmax
        R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
        R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz βd εN

def PartialBoundaryFamilyAtSeq (K : ℕ) (A : ℝ → ℝ) {δStar : ℝ}
    (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
    (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
    (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1)))
    {D : BoundaryEarlyData} (T : BoundaryThresholdsWithDetailedErrors D) : Prop :=
  ∃ εrF δ'F ΛzF : ClosedStage D.toClosedEarlyData → ClosedCircleParameters → ClosedExclusions →
      ClosedErrorParameters → ClosedScales → ℝ → ℝ → ℝ,
    ∀ (R : BoundaryRegisterWithRefinedErrors D T) (εN : ℝ), 0 < εN →
      PartialBoundaryFamilyOnSeq K A W g B R R.cuspQuality εN
        (εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (δ'F R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (ΛzF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)

namespace PartialBoundaryFamilyOnSeq

variable {K : ℕ} {A : ℝ → ℝ} {δStar : ℝ} {W : ℕ → CompactCarrier.{0}}
  [∀ n, ConnectedSpace (W n).Carrier] {g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier}
  {B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1))}
  {D : BoundaryEarlyData} {T : BoundaryThresholdsWithDetailedErrors D} {R : BoundaryRegisterWithRefinedErrors D T}
  {βd εN εr δ' Λz : ℝ}

theorem exists_tail (h : PartialBoundaryFamilyOnSeq K A W g B R βd εN εr δ' Λz) :
    ∃ N : ℕ, R.tail ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ P : BoundaryCollarWithProductOrSeparation (W n) (g n) K A (boundaryCounterexampleRatio δStar (n + 1))
        (cuspTolerance (closedBetaByDimension R.later.split.β₁ R.later.excl 1) βd εN), P.cusp = B n := by
  obtain ⟨δ, hδ⟩ := h.2.2.2.2.2.2
  refine ⟨R.tail, le_rfl, fun n hN => ?_⟩
  exact (hδ.2.2 n hN).imp fun P hP => hP.1

theorem ratio_le (h : PartialBoundaryFamilyOnSeq K A W g B R βd εN εr δ' Λz) (n : ℕ)
    (hn : R.tail ≤ n) : boundaryCounterexampleRatio δStar (n + 1) ≤ βd ^ 2 / 1000 := by
  obtain ⟨-, -, -, -, -, -, δ, -, -, hseq⟩ := h
  obtain ⟨P, -, hle, -⟩ := hseq n hn
  exact hle

end PartialBoundaryFamilyOnSeq

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse

def PartialBoundaryFamilyAtSeqTied (K : ℕ) (A : ℝ → ℝ) {δStar : ℝ}
    (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
    (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
    (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1)))
    {D : BoundaryEarlyData} (T : BoundaryThresholdsWithDetailedErrors D) : Prop :=
  ∃ εrF δ'F ΛzF : ClosedStage D.toClosedEarlyData → ClosedCircleParameters → ClosedExclusions →
      ClosedErrorParameters → ClosedScales → ℝ → ℝ → ℝ,
    ∀ R : BoundaryRegisterWithRefinedErrors D T,
      PartialBoundaryFamilyOnSeq K A W g B R R.cuspQuality R.cuspQuality
        (εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (δ'F R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (ΛzF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)

variable {K : ℕ} {A : ℝ → ℝ} {δStar : ℝ} {W : ℕ → CompactCarrier.{0}}
  [∀ n, ConnectedSpace (W n).Carrier] {g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier}
  {B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1))}
  {D : BoundaryEarlyData} {T : BoundaryThresholdsWithDetailedErrors D}

theorem PartialBoundaryFamilyAtSeq.toTied
    (h : PartialBoundaryFamilyAtSeq K A W g B T) :
    PartialBoundaryFamilyAtSeqTied K A W g B T := by
  obtain ⟨εrF, δ'F, ΛzF, h⟩ := h
  exact ⟨εrF, δ'F, ΛzF, fun R => h R R.cuspQuality R.cuspQuality_pos⟩

theorem PartialBoundaryFamilyAtSeqTied.exists_tail
    (h : PartialBoundaryFamilyAtSeqTied K A W g B T) (R : BoundaryRegisterWithRefinedErrors D T) :
    ∃ N : ℕ, R.tail ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ P : BoundaryCollarWithProductOrSeparation (W n) (g n) K A (boundaryCounterexampleRatio δStar (n + 1))
        (cuspTolerance (closedBetaByDimension R.later.split.β₁ R.later.excl 1) R.cuspQuality
          R.cuspQuality), P.cusp = B n := by
  obtain ⟨εrF, δ'F, ΛzF, h⟩ := h
  exact (h R).exists_tail

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse

theorem ClosedStrategyRefines.toClosed {D : BoundaryEarlyData} {T U : BoundaryThresholdsWithDetailedErrors D}
    {ϑ : Fin 3 → ℝ} {sh bc : ℝ}
    (h : ClosedStrategyRefines (T.interior ϑ sh bc) (U.interior ϑ sh bc)) :
    ClosedStrategyRefines (T.toClosed ϑ sh bc) (U.toClosed ϑ sh bc) where
  Nb_eq := h.Nb_eq
  cw_eq := h.cw_eq
  I₁_eq := h.I₁_eq
  LmaxLow_eq := h.LmaxLow_eq
  endpointUp_eq := h.endpointUp_eq
  circleUp_le := h.circleUp_le
  threeSplittingExclusionBound_le := h.threeSplittingExclusionBound_le
  β₂Up_le := h.β₂Up_le
  ΔLow_ge := h.ΔLow_ge
  errorsUp_le := h.errorsUp_le
  sectionUp_le := h.sectionUp_le
  coarseBorderScale_le := h.coarseBorderScale_le
  σcolUp_le := h.σcolUp_le
  scaleUp_le := h.scaleUp_le
  wUp_le := fun st ci ex er Λ => min_le_min_right _ (h.wUp_le st ci ex er Λ)
  splitUp_le := h.splitUp_le
  β₁Up_le := h.β₁Up_le
  T₀Low_ge := h.T₀Low_ge
  tailLow_ge := h.tailLow_ge

def ClosedRegisterChoices.ofRefines {D : ClosedEarlyData} {T U : ClosedCollapseThresholds D}
    {st : ClosedStage D} (h : ClosedStrategyRefines T U) (hV : T.volumeScale = U.volumeScale)
    (hH : T.H = U.H) (la : ClosedRegisterChoices D T st) : ClosedRegisterChoices D U st :=
  { la with
    γ_lt := la.γ_lt.trans_le (min_le_min_left _ (h.circleUp_le _ _ _ _))
    E_lt := la.E_lt.trans_le (min_le_min_left _ (h.circleUp_le _ _ _ _))
    δ_lt := la.δ_lt.trans_le (min_le_min_left _ (h.circleUp_le _ _ _ _))
    γc_lt := la.γc_lt.trans_le (h.circleUp_le _ _ _ _)
    βc_lt := la.βc_lt.trans_le (min_le_min_left _ (h.circleUp_le _ _ _ _))
    β₃_lt := la.β₃_lt.trans_le h.threeSplittingExclusionBound_le
    β₂_lt := la.β₂_lt.trans_le (min_le_min_right _ (h.β₂Up_le _ _ _))
    Δ_gt := (max_le_max le_rfl (max_le_max le_rfl (h.ΔLow_ge _ _ _ _))).trans_lt la.Δ_gt
    qe_lt := la.qe_lt.trans_le (min_le_min_left _ (h.errorsUp_le _ _ _))
    qs_lt := la.qs_lt.trans_le (min_le_min_left _ (h.errorsUp_le _ _ _))
    ve_lt := la.ve_lt.trans_le (min_le_min_left _ (h.errorsUp_le _ _ _))
    ε_lt := la.ε_lt.trans_le (h.errorsUp_le _ _ _)
    ζ_lt := la.ζ_lt.trans_le (h.errorsUp_le _ _ _)
    e₀_lt := la.e₀_lt.trans_le (min_le_min_left _ (h.errorsUp_le _ _ _))
    ε₀_lt := la.ε₀_lt.trans_le (min_le_min_left _ (h.errorsUp_le _ _ _))
    τ_lt := la.τ_lt.trans_le (min_le_min_left _ (h.sectionUp_le _ _ _ _))
    μ_lt := la.μ_lt.trans_le (min_le_min_left _ (h.sectionUp_le _ _ _ _))
    b'_lt := la.b'_lt.trans_le (min_le_min_right _ (h.coarseBorderScale_le _ _ _ _ _))
    s'_lt := la.s'_lt.trans_le (min_le_min_right _ (h.coarseBorderScale_le _ _ _ _ _))
    s_lt := by rw [← h.endpointUp_eq]; exact la.s_lt
    σcol_lt := la.σcol_lt.trans_le (min_le_min_right _ (h.σcolUp_le _ _ _ _ _ _ _))
    Λ_lt := la.Λ_lt.trans_le (h.scaleUp_le _ _ _ _)
    regScale_Cρ := by
      have e : closedCollapseScaleConstant D U st = closedCollapseScaleConstant D T st := by
        simp only [closedCollapseScaleConstant, h.Nb_eq, h.cw_eq]
      rw [e]
      exact la.regScale_Cρ
    w_lt := la.w_lt.trans_le (min_le_min_right _ (h.wUp_le _ _ _ _ _))
    b_lt := la.b_lt.trans_le (min_le_min_right _ (h.splitUp_le _ _ _ _ _))
    β₁_lt := la.β₁_lt.trans_le (min_le_min_right _ (h.β₁Up_le _ _ _ _ _ _))
    T₀_ge := (max_le_max le_rfl (h.T₀Low_ge _ _ _ _ _ _ _)).trans la.T₀_ge
    V_eq := by rw [← hV]; exact la.V_eq
    Lmax_gt := by rw [← h.LmaxLow_eq]; exact la.Lmax_gt
    tail_ge := (h.tailLow_ge _ _ _ _ _ _ _).trans la.tail_ge
    H_gt := by rw [← hH]; exact la.H_gt }

structure BoundaryStrategyRefinesWithVolume {D : BoundaryEarlyData} (T U : BoundaryThresholdsWithDetailedErrors D) :
    Prop extends BoundaryStrategyRefines T U where
  volumeScale_eq : ∀ ϑ sh bc, (T.interior ϑ sh bc).volumeScale = (U.interior ϑ sh bc).volumeScale

def BoundaryRegisterWithRefinedErrors.ofRefines {D : BoundaryEarlyData} {T U : BoundaryThresholdsWithDetailedErrors D}
    (h : BoundaryStrategyRefinesWithVolume T U) (R : BoundaryRegisterWithRefinedErrors D T) : BoundaryRegisterWithRefinedErrors D U
    where
  stage := R.stage
  ϑ := R.ϑ
  shortErr := R.shortErr
  bcgErr := R.bcgErr
  later := R.later.ofRefines (h.interior_refines R.ϑ R.shortErr R.bcgErr).toClosed
    (h.volumeScale_eq R.ϑ R.shortErr R.bcgErr) rfl
  cuspQuality := R.cuspQuality
  cuspRadius := R.cuspRadius
  physicalScale := R.physicalScale
  tail := R.tail
  ϑ_pos := R.ϑ_pos
  ϑ_lt := fun j => (R.ϑ_lt j).trans_le (min_le_min_left _ (h.ϑUp_le _))
  ϑ_e := R.ϑ_e
  shortErr_pos := R.shortErr_pos
  shortErr_lt := R.shortErr_lt.trans_le (min_le_min_left _ (h.shortUp_le _ _))
  bcgErr_pos := R.bcgErr_pos
  bcgErr_lt := R.bcgErr_lt.trans_le (min_le_min_left _ (h.bcgUp_le _ _))
  cuspQuality_pos := R.cuspQuality_pos
  cuspQuality_lt := R.cuspQuality_lt.trans_le (min_le_min_right _ (h.cuspUp_le _ _ _ _ _))
  cuspRadius_ge := (max_le_max le_rfl (h.cuspRadii_ge _ _ _ _ _ _)).trans R.cuspRadius_ge
  physicalScale_pos := R.physicalScale_pos
  physicalScale_lt := R.physicalScale_lt.trans_le
    (min_le_min_left _ (h.productUp_le _ _ _ _ _ _ _))
  tail_ge_later := R.tail_ge_later
  tail_ge := (h.tailLow_ge _ _ _ _ _ _ _ _).trans R.tail_ge
  tail_wPrime := R.tail_wPrime
  tail_testRadius := R.tail_testRadius
  tail_fixed := fun n hn C hC => R.tail_fixed n hn C (h.fixed_subset hC)
  tail_edgeCollar := R.tail_edgeCollar
  tail_Δ := R.tail_Δ

theorem exists_register_same_values {D : BoundaryEarlyData} {T U : BoundaryThresholdsWithDetailedErrors D}
    (h : BoundaryStrategyRefinesWithVolume T U) (R : BoundaryRegisterWithRefinedErrors D T) :
    ∃ R' : BoundaryRegisterWithRefinedErrors D U, R'.stage = R.stage ∧ R'.ϑ = R.ϑ ∧ R'.shortErr = R.shortErr ∧
      R'.bcgErr = R.bcgErr ∧ R'.later.values = R.later.values ∧
      R'.later.split.V = R.later.split.V ∧ R'.cuspQuality = R.cuspQuality ∧
      R'.cuspRadius = R.cuspRadius ∧ R'.physicalScale = R.physicalScale ∧ R'.tail = R.tail :=
  ⟨R.ofRefines h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

structure BoundaryOutputParameters (D : BoundaryEarlyData) where
  εrF : ClosedStage D.toClosedEarlyData → ClosedCircleParameters → ClosedExclusions →
    ClosedErrorParameters → ClosedScales → ℝ → ℝ → ℝ
  δ'F : ClosedStage D.toClosedEarlyData → ClosedCircleParameters → ClosedExclusions →
    ClosedErrorParameters → ClosedScales → ℝ → ℝ → ℝ
  ΛzF : ClosedStage D.toClosedEarlyData → ClosedCircleParameters → ClosedExclusions →
    ClosedErrorParameters → ClosedScales → ℝ → ℝ → ℝ
  VF : ClosedStage D.toClosedEarlyData → ClosedCircleParameters → ClosedExclusions →
    ClosedErrorParameters → ClosedScales → ℝ → ℝ → ℝ → ℝ
  δF : ClosedStage D.toClosedEarlyData → ClosedCircleParameters → ClosedExclusions →
    ClosedErrorParameters → ClosedScales → ℝ → ℝ → ℝ → ℝ
  initial_time_le_volume_scale : ∀ st ci ex er sc b β₁ T₀, T₀ ≤ VF st ci ex er sc b β₁ T₀

def BoundaryThresholdsWithDetailedErrors.withV {D : BoundaryEarlyData} (U : BoundaryThresholdsWithDetailedErrors D)
    (VF : ClosedStage D.toClosedEarlyData → ClosedCircleParameters → ClosedExclusions →
      ClosedErrorParameters → ClosedScales → ℝ → ℝ → ℝ → ℝ)
    (hVF : ∀ st ci ex er sc b β₁ T₀, T₀ ≤ VF st ci ex er sc b β₁ T₀) : BoundaryThresholdsWithDetailedErrors D :=
  { U with
    interior := fun ϑ sh bc =>
      { U.interior ϑ sh bc with volumeScale := VF, T₀_le_volumeScale := hVF } }

namespace BoundaryStrategyRefinesWithVolume

variable {D : BoundaryEarlyData} {T U : BoundaryThresholdsWithDetailedErrors D}
  {VF : ClosedStage D.toClosedEarlyData → ClosedCircleParameters → ClosedExclusions →
    ClosedErrorParameters → ClosedScales → ℝ → ℝ → ℝ → ℝ}
  {hVF : ∀ st ci ex er sc b β₁ T₀, T₀ ≤ VF st ci ex er sc b β₁ T₀}

theorem V_eq (h : BoundaryStrategyRefinesWithVolume T (U.withV VF hVF))
    (R : BoundaryRegisterWithRefinedErrors D T) :
    R.later.split.V = VF R.stage R.later.circle R.later.excl R.later.err R.later.scale
      R.later.split.b R.later.split.β₁ R.later.split.T₀ := by
  rw [R.later.V_eq]
  exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
    (h.volumeScale_eq R.ϑ R.shortErr R.bcgErr) _) _) _) _) _) _) _) _

theorem to_withV (h : BoundaryStrategyRefinesWithVolume T (U.withV VF hVF)) :
    BoundaryStrategyRefines T U where
  ϑUp_le := h.ϑUp_le
  shortUp_le := h.shortUp_le
  bcgUp_le := h.bcgUp_le
  interior_refines := fun ϑ sh bc =>
    have hi := h.interior_refines ϑ sh bc
    { Nb_eq := hi.Nb_eq, cw_eq := hi.cw_eq, I₁_eq := hi.I₁_eq, LmaxLow_eq := hi.LmaxLow_eq
      endpointUp_eq := hi.endpointUp_eq, circleUp_le := hi.circleUp_le, threeSplittingExclusionBound_le := hi.threeSplittingExclusionBound_le
      β₂Up_le := hi.β₂Up_le, ΔLow_ge := hi.ΔLow_ge, errorsUp_le := hi.errorsUp_le
      sectionUp_le := hi.sectionUp_le, coarseBorderScale_le := hi.coarseBorderScale_le, σcolUp_le := hi.σcolUp_le
      scaleUp_le := hi.scaleUp_le, wUp_le := hi.wUp_le, splitUp_le := hi.splitUp_le
      β₁Up_le := hi.β₁Up_le, T₀Low_ge := hi.T₀Low_ge, tailLow_ge := hi.tailLow_ge }
  cuspUp_le := h.cuspUp_le
  cuspRadii_ge := h.cuspRadii_ge
  productUp_le := h.productUp_le
  tailLow_ge := h.tailLow_ge
  fixed_subset := h.fixed_subset

end BoundaryStrategyRefinesWithVolume

theorem PartialBoundaryThresholdValidityWithCollarBounds.of_withV_refines {K : ℕ} {D : BoundaryEarlyData}
    {T U : BoundaryThresholdsWithDetailedErrors D}
    {VF : ClosedStage D.toClosedEarlyData → ClosedCircleParameters → ClosedExclusions →
      ClosedErrorParameters → ClosedScales → ℝ → ℝ → ℝ → ℝ}
    {hVF : ∀ st ci ex er sc b β₁ T₀, T₀ ≤ VF st ci ex er sc b β₁ T₀}
    (hv : PartialBoundaryThresholdValidityWithCollarBounds K D U)
    (h : BoundaryStrategyRefinesWithVolume T (U.withV VF hVF)) :
    PartialBoundaryThresholdValidityWithCollarBounds K D T :=
  hv.of_refines h.to_withV

def PartialBoundaryFamilyOnSeqWithDelta (K : ℕ) (A : ℝ → ℝ) {D : BoundaryEarlyData}
    (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
    (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
    (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio D.δStar (n + 1)))
    {T : BoundaryThresholdsWithDetailedErrors D} (R : BoundaryRegisterWithRefinedErrors D T) (εr δ' Λz δ : ℝ) : Prop :=
  0 < εr ∧ εr < 1 / 4 ∧ εr < R.later.err.co.ε₀ ∧ 0 < δ' ∧ 0 < Λz ∧
    20 * Λz ≤ (T.toClosed R.ϑ R.shortErr R.bcgErr).T₀Low R.stage R.later.circle R.later.excl
      R.later.err R.later.scale R.later.split.b R.later.split.β₁ ∧
    0 < δ ∧ δ < δ' ∧ ∀ n : ℕ, R.tail ≤ n →
      BoundaryCollarCompletion (W n) (g n) K A (boundaryCounterexampleRatio D.δStar (n + 1)) (B n)
        ((n + 1 : ℕ) : ℝ) R.later.scale.Λ R.later.scale.w
        (closedBetaByDimension R.later.split.β₁ R.later.excl) R.later.excl.Δ R.later.err.co.qs
        R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s R.later.err.wk.b'
        R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc R.later.Lmax
        R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
        R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz R.cuspQuality R.cuspQuality

def PartialBoundaryFamilyWithOutputParameters (K : ℕ) (A : ℝ → ℝ) {D : BoundaryEarlyData}
    (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
    (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
    (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio D.δStar (n + 1)))
    (T : BoundaryThresholdsWithDetailedErrors D) (P : BoundaryOutputParameters D) : Prop :=
  ∀ R : BoundaryRegisterWithRefinedErrors D T,
    PartialBoundaryFamilyOnSeqWithDelta K A W g B R
      (P.εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
        R.later.split.β₁)
      (P.δ'F R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
        R.later.split.β₁)
      (P.ΛzF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
        R.later.split.β₁)
      (P.δF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
        R.later.split.β₁ R.later.split.T₀)

namespace PartialBoundaryFamilyOnSeqWithDelta

variable {K : ℕ} {A : ℝ → ℝ} {D : BoundaryEarlyData} {W : ℕ → CompactCarrier.{0}}
  [∀ n, ConnectedSpace (W n).Carrier] {g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier}
  {B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio D.δStar (n + 1))}
  {T : BoundaryThresholdsWithDetailedErrors D} {R : BoundaryRegisterWithRefinedErrors D T} {εr δ' Λz δ : ℝ}

theorem twenty_Λz_le_T₀ (h : PartialBoundaryFamilyOnSeqWithDelta K A W g B R εr δ' Λz δ) :
    20 * Λz ≤ R.later.split.T₀ := by
  obtain ⟨-, -, -, -, -, hT, -⟩ := h
  exact hT.trans ((le_max_right _ _).trans R.later.T₀_ge)

theorem toOnSeq (h : PartialBoundaryFamilyOnSeqWithDelta K A W g B R εr δ' Λz δ) :
    PartialBoundaryFamilyOnSeq K A W g B R R.cuspQuality R.cuspQuality εr δ' Λz := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, δ, h7, h8, h9⟩

end PartialBoundaryFamilyOnSeqWithDelta

namespace PartialBoundaryFamilyWithOutputParameters

variable {K : ℕ} {A : ℝ → ℝ} {D : BoundaryEarlyData} {W : ℕ → CompactCarrier.{0}}
  [∀ n, ConnectedSpace (W n).Carrier] {g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier}
  {B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio D.δStar (n + 1))}
  {T : BoundaryThresholdsWithDetailedErrors D} {P : BoundaryOutputParameters D}

theorem toTied (h : PartialBoundaryFamilyWithOutputParameters K A W g B T P) :
    PartialBoundaryFamilyAtSeqTied K A W g B T :=
  ⟨P.εrF, P.δ'F, P.ΛzF, fun R => (h R).toOnSeq⟩

theorem exists_tail (h : PartialBoundaryFamilyWithOutputParameters K A W g B T P)
    (R : BoundaryRegisterWithRefinedErrors D T) :
    ∃ N : ℕ, R.tail ≤ N ∧
      0 < P.δF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
        R.later.split.β₁ R.later.split.T₀ ∧ ∀ n : ℕ, N ≤ n →
      ∃ Pk : BoundaryCollarWithProductOrSeparation (W n) (g n) K A (boundaryCounterexampleRatio D.δStar (n + 1))
        (cuspTolerance (closedBetaByDimension R.later.split.β₁ R.later.excl 1) R.cuspQuality
          R.cuspQuality), Pk.cusp = B n := by
  obtain ⟨-, -, -, -, -, -, hδ, -, hn⟩ := h R
  exact ⟨R.tail, le_rfl, hδ, fun n hN => by
    obtain ⟨Pk, hPk, -⟩ := hn n hN
    exact ⟨Pk, hPk⟩⟩

end PartialBoundaryFamilyWithOutputParameters

end DifferentialGeometry.Geometry.Collapse
