module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterWithDetailedErrors
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRowsStrategy
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterBranchOuts
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRowOuts
public import DifferentialGeometry.Geometry.Collapse.ClosedCollapseValidity
public import DifferentialGeometry.Geometry.Fibration.StageClouds
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterValidityCore
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.Submersion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_smoothing_modulus_five_thirds (k K : ℕ) : ∃ Ξ : ℝ → ℝ, isSmoothingModulus k K (5 / 3) Ξ := by
  obtain ⟨θ₁, hθ₁, Ξ, hΞ, h⟩ := modulus_row k K (5 / 3) (by norm_num)
  exact ⟨Ξ, θ₁, hθ₁, hΞ, h⟩

def smoothingModulus (k K : ℕ) : ℝ → ℝ := Classical.choose (exists_smoothing_modulus_five_thirds k K)

theorem smoothingModulus_spec (k K : ℕ) : isSmoothingModulus k K (5 / 3) (smoothingModulus k K) :=
  Classical.choose_spec (exists_smoothing_modulus_five_thirds k K)

def smoothingModulusRange (k K : ℕ) : ℝ := Classical.choose (smoothingModulus_spec k K)

theorem smoothingModulusRange_spec (k K : ℕ) : 0 < smoothingModulusRange k K ∧
    Tendsto (smoothingModulus k K) (𝓝[>] 0) (𝓝 0) ∧
    ∀ Γ, 0 < Γ → Γ < smoothingModulusRange k K →
      smoothingModulusAt k K (5 / 3) (smoothingModulus k K) Γ :=
  Classical.choose_spec (smoothingModulus_spec k K)

def closedModulus (K : ℕ) (j : Fin 3) (Γ : ℝ) : ℝ :=
  if Γ < smoothingModulusRange (gafStageDim j) K then smoothingModulus (gafStageDim j) K Γ else 1

theorem smoothing_modulus_at_congr {k K : ℕ} {B Γ : ℝ} {Ξ Ξ' : ℝ → ℝ} (h : Ξ Γ = Ξ' Γ)
    (hΞ : smoothingModulusAt k K B Ξ Γ) : smoothingModulusAt k K B Ξ' Γ := by
  have e : smoothingModulusAt k K B (fun _ => Ξ Γ) Γ := hΞ
  rw [h] at e
  exact e

theorem closedModulus_spec (K : ℕ) (j : Fin 3) {Γ : ℝ} (hΓ : 0 < Γ)
    (hΓ1 : Γ < smoothingModulusRange (gafStageDim j) K) :
    smoothingModulusAt (gafStageDim j) K (5 / 3) (closedModulus K j) Γ :=
  smoothing_modulus_at_congr (by simp only [closedModulus, hΓ1, ↓reduceIte])
    ((smoothingModulusRange_spec _ K).2.2 Γ hΓ hΓ1)

theorem closedModulus_pos (K : ℕ) (j : Fin 3) {Γ : ℝ} (hΓ : 0 < Γ) :
    0 < closedModulus K j Γ := by
  by_cases h : Γ < smoothingModulusRange (gafStageDim j) K
  · obtain ⟨m, hm⟩ := (closedModulus_spec K j hΓ h).1
    rw [hm]
    positivity
  · simp only [closedModulus, h, ↓reduceIte]
    exact one_pos

theorem closedModulus_tendsto (K : ℕ) (j : Fin 3) :
    Tendsto (closedModulus K j) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hθ, hT, -⟩ := smoothingModulusRange_spec (gafStageDim j) K
  refine hT.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hθ)] with Γ hΓ
  have hΓ' : Γ < smoothingModulusRange (gafStageDim j) K := hΓ
  simp only [closedModulus, hΓ', ↓reduceIte]

theorem gafGraphConst_pos (j : Fin 3) : 0 < gafGraphConst j := by
  fin_cases j
  · exact zero_lt_one.trans_le one_le_tcpGraphConst
  · exact edgeGraphBound_pos
  · exact (by norm_num : (0 : ℝ) < 4000).trans_le four_le_sgpGraphBound

def closedEarlyData (K : ℕ) : ClosedEarlyData where
  N := gafMultiplicity
  P := max 1 (max cgpProfileBound (max sgpProfileBound zeroProfileBound))
  one_le_P := le_max_left _ _
  C := gafGraphConst
  C_pos := gafGraphConst_pos
  L₀ := max 1 gafDerivativeBound
  one_le_L₀ := le_max_left _ _
  Ξ := closedModulus K
  Ξ_pos := fun j _ hΓ => closedModulus_pos K j hΓ
  Ξ_tendsto := closedModulus_tendsto K

theorem ClosedStage.Γ_lt_smoothingModulusRange {K : ℕ} (st : ClosedStage (closedEarlyData K))
    (j : Fin 3) : st.Γ j < smoothingModulusRange (gafStageDim j) K := by
  by_contra h
  have hlt := st.Ξ_lt j
  have hb : closedAccuracyBound (closedEarlyData K) (st.c j) ≤ 1 / 10 := min_le_left _ _
  have h1 : (closedEarlyData K).Ξ j (st.Γ j) = 1 := by
    change closedModulus K j (st.Γ j) = 1
    simp only [closedModulus, h, ↓reduceIte]
  rw [h1] at hlt
  linarith

theorem closedEarlyData_fields (K : ℕ) :
    gafMultiplicity ≤ (closedEarlyData K).N ∧ cgpProfileBound ≤ (closedEarlyData K).P ∧
      sgpProfileBound ≤ (closedEarlyData K).P ∧ zeroProfileBound ≤ (closedEarlyData K).P ∧
      gafDerivativeBound ≤ (closedEarlyData K).L₀ ∧
      (∀ j, isSmoothingModulus (gafStageDim j) K (5 / 3) ((closedEarlyData K).Ξ j)) ∧
      (∀ (st : ClosedStage (closedEarlyData K)) j,
        smoothingModulusAt (gafStageDim j) K (5 / 3) ((closedEarlyData K).Ξ j) (st.Γ j)) ∧
      ∀ j, gafGraphConst j ≤ (closedEarlyData K).C j := by
  refine ⟨le_rfl, (le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _), le_max_right _ _,
    fun j => ?_, fun st j => closedModulus_spec K j (st.Γ_pos j)
      (st.Γ_lt_smoothingModulusRange j), fun j => le_rfl⟩
  obtain ⟨hθ, -, -⟩ := smoothingModulusRange_spec (gafStageDim j) K
  exact ⟨_, hθ, closedModulus_tendsto K j,
    fun Γ hΓ hΓ1 => closedModulus_spec K j hΓ hΓ1⟩

theorem closedEarlyData_stage_ranges {K : ℕ} (st : ClosedStage (closedEarlyData K)) :
    (0 < st.Γ 0 ∧ st.Γ 0 < 1 ∧ 0 < st.Sig 0 ∧ st.Sig 0 < st.Γ 0 / 200 ∧
      st.Sig 0 < st.Γ 0 ^ 3 / (100 * tcpGraphConst) ∧ 0 < st.e 0 ∧ st.e 0 < 1 / 100 ∧
      st.e 0 < st.Γ 0 * st.Sig 0 / 100) ∧
    (st.Γ 1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < st.Sig 1 ∧
      st.Sig 1 < min (st.Γ 1 / 200) (st.Γ 1 ^ 3 / (100 * egpGraphConst)) ∧ 0 < st.e 1 ∧
      st.e 1 < min (1 / 100) (min (st.Γ 1 * st.Sig 1 / 100) (st.Sig 1 / 1000))) ∧
    (0 < st.Γ 2 ∧ st.Γ 2 < 1 ∧ 0 < st.Sig 2 ∧ st.Sig 2 < st.Γ 2 / 200 ∧
      st.Sig 2 < st.Γ 2 ^ 3 / (100 * sgpGraphBound) ∧ 0 < st.e 2 ∧ st.e 2 < 1 / 100 ∧
      st.e 2 < st.Γ 2 * st.Sig 2 / 100) :=
  ⟨st.stage_zero_range (fun _ => le_rfl), st.range (fun _ => le_rfl),
    st.stage_two_range (fun _ => le_rfl)⟩

theorem _root_.DifferentialGeometry.Geometry.Boundary.ClosedModel.nonempty_orientation {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : Boundary.ClosedModel W g) :
    Nonempty (ManifoldOrientation (𝓡 3) M.X 3) := by
  have hdim : Module.finrank ℝ E3 = 3 := by simp
  let o₁ : ManifoldOrientation W.model W.Carrier (Module.finrank ℝ E3) :=
    ConnectedSum.SeamOrientation.reindexManifoldOrientation W.model (finCongr hdim.symm) W.orientation
  let so := DifferentialGeometry.Topology.Manifold.smoothOrientationOfManifoldOrientation
    W.model o₁
  let so' := DifferentialGeometry.Topology.Manifold.pullbackSmoothOrientation (𝓡 3) W.model M.ψ
    M.ψ.contMDiff (fun x => (M.ψ.mfderivToContinuousLinearEquiv (by simp) x).bijective) so
  obtain ⟨O, -⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation
      (𝓡 3) so'
  exact ⟨ConnectedSum.SeamOrientation.reindexManifoldOrientation (𝓡 3) (finCongr hdim) O⟩

theorem exists_closedModel_sequence (K : ℕ) (A : ℝ → ℝ) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ M : ∀ m, Boundary.ClosedModel (Wseq m) (gseq m),
      (∀ m (p : (M m).X), ENNReal.ofReal (((m : ℝ) + 2) *
          firstVolumeScale (M m).gX p ((m : ℝ) + 2)⁻¹) ≤ curvatureRadius (M m).gX p) ∧
      (∀ m (p : (M m).X) v, 0 < v → v < 4 * Real.pi / 3 → ((m : ℝ) + 2)⁻¹ ≤ v →
        ∀ C, 0 < C → C < (m : ℝ) + 2 → ∀ k ≤ K,
        ∀ y ∈ riemannianBallOf (M m).gX p (C * firstVolumeScale (M m).gX p v),
          curvatureDerivativeNorm (M m).gX k y ≤
            boundaryDerivativeConstant A K C v * (firstVolumeScale (M m).gX p v ^ (k + 2))⁻¹) ∧
      ∀ m, Nonempty (ManifoldOrientation (𝓡 3) (M m).X 3) := by
  let M : ∀ m, Boundary.ClosedModel (Wseq m) (gseq m) := fun m =>
    Classical.choice (Boundary.nonempty_closedModel (Wseq m) (gseq m) (hf m))
  refine ⟨M, fun m p => ?_, fun m p v hv hvc hvH C hC hCH k hk y hy => ?_,
    fun m => (M m).nonempty_orientation⟩
  · have h := (closed_standing_clauses K A Wseq gseq hg m ((M m).ψ p)).1
    rwa [← (M m).firstVolumeScale_eq, ← (M m).curvatureRadius_eq] at h
  · have h := (closed_standing_clauses K A Wseq gseq hg m ((M m).ψ p)).2 v hv hvc hvH C hC
      hCH k hk ((M m).ψ y)
    rw [(M m).ball_eq_preimage, (M m).firstVolumeScale_eq] at hy
    rw [(M m).curvatureDerivativeNorm_eq, (M m).firstVolumeScale_eq]
    exact h hy

end DifferentialGeometry.Geometry.Collapse

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Topology
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

structure PartialBoundaryThresholdValidity (K : ℕ) (D : BoundaryEarlyData)
    (T : BoundaryThresholdsWithDetailedErrors D) : Prop where
  N_ge : gafMultiplicity ≤ D.N
  P_ge : cgpProfileBound ≤ D.P
  P_ge_sgp : sgpProfileBound ≤ D.P
  P_ge_zero : zeroProfileBound ≤ D.P
  L₀_ge : gafDerivativeBound ≤ D.L₀
  Ξ_isSmoothingModulus : ∀ j, isSmoothingModulus (gafStageDim j) K (5 / 3) (D.Ξ j)
  Ξ_range : ∀ (st : ClosedStage D.toClosedEarlyData) j,
    smoothingModulusAt (gafStageDim j) K (5 / 3) (D.Ξ j) (st.Γ j)
  threshold_le_threeSplittingExclusionThreshold : ∀ ϑ sh bc, (T.interior ϑ sh bc).threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0}
  I₁_eq : ∀ ϑ sh bc, (T.interior ϑ sh bc).I₁ = ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2

structure BoundaryStrategyRefines {D : BoundaryEarlyData} (T U : BoundaryThresholdsWithDetailedErrors D) :
    Prop where
  ϑUp_le : ∀ st, T.ϑUp st ≤ U.ϑUp st
  shortUp_le : ∀ st ϑ, T.shortUp st ϑ ≤ U.shortUp st ϑ
  bcgUp_le : ∀ st ϑ, T.bcgUp st ϑ ≤ U.bcgUp st ϑ
  interior_refines : ∀ ϑ sh bc, ClosedStrategyRefines (T.interior ϑ sh bc) (U.interior ϑ sh bc)
  cuspUp_le : ∀ st ϑ sh bc v, T.cuspUp st ϑ sh bc v ≤ U.cuspUp st ϑ sh bc v
  cuspRadii_ge : ∀ st ϑ sh bc v q, U.cuspRadii st ϑ sh bc v q ≤ T.cuspRadii st ϑ sh bc v q
  productUp_le : ∀ st ϑ sh bc v q H, T.productUp st ϑ sh bc v q H ≤ U.productUp st ϑ sh bc v q H
  tailLow_ge : ∀ st ϑ sh bc v q H r, U.tailLow st ϑ sh bc v q H r ≤ T.tailLow st ϑ sh bc v q H r
  fixed_subset : U.fixedConstants ⊆ T.fixedConstants

namespace PartialBoundaryThresholdValidity

variable {K : ℕ} {D : BoundaryEarlyData} {T : BoundaryThresholdsWithDetailedErrors D}

theorem β₃_le (hv : PartialBoundaryThresholdValidity K D T) (R : BoundaryRegisterWithRefinedErrors D T) :
    R.later.excl.β₃ ≤ threeSplittingExclusionThreshold.{0, 0} :=
  (R.later.β₃_lt.trans_le (hv.threshold_le_threeSplittingExclusionThreshold R.ϑ R.shortErr R.bcgErr)).le

theorem toClosed_threshold_le_and_integral_sinh_sq (hv : PartialBoundaryThresholdValidity K D T)
    (ϑ : Fin 3 → ℝ) (sh bc : ℝ) :
    (T.toClosed ϑ sh bc).threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0} ∧
      (T.toClosed ϑ sh bc).I₁ = ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 :=
  ⟨hv.threshold_le_threeSplittingExclusionThreshold ϑ sh bc, hv.I₁_eq ϑ sh bc⟩

end PartialBoundaryThresholdValidity

namespace BoundaryStrategyRefines

variable {D : BoundaryEarlyData} {T U : BoundaryThresholdsWithDetailedErrors D}

theorem ϑ_lt (h : BoundaryStrategyRefines T U) (R : BoundaryRegisterWithRefinedErrors D T) (j : Fin 3) :
    R.ϑ j < U.ϑUp R.stage :=
  ((R.ϑ_lt j).trans_le (min_le_right _ _)).trans_le (h.ϑUp_le R.stage)

theorem tailLow_le (h : BoundaryStrategyRefines T U) (R : BoundaryRegisterWithRefinedErrors D T) :
    U.tailLow R.stage R.ϑ R.shortErr R.bcgErr R.later.values R.cuspQuality R.cuspRadius
      R.physicalScale ≤ R.tail :=
  (h.tailLow_ge _ _ _ _ _ _ _ _).trans R.tail_ge

theorem cuspQuality_lt (h : BoundaryStrategyRefines T U) (R : BoundaryRegisterWithRefinedErrors D T) :
    R.cuspQuality < U.cuspUp R.stage R.ϑ R.shortErr R.bcgErr R.later.values :=
  (R.cuspQuality_lt.trans_le (min_le_left _ _)).trans_le (h.cuspUp_le _ _ _ _ _)

end BoundaryStrategyRefines

def boundaryEarlyData (K : ℕ) : BoundaryEarlyData :=
  { closedEarlyData K with δStar := 1, δStar_pos := one_pos, C₀ := 1, C₀_pos := one_pos }

def boundaryThresholds (K : ℕ) : BoundaryThresholdsWithDetailedErrors (boundaryEarlyData K) where
  ϑUp := fun _ => 1
  ϑUp_pos := fun _ => one_pos
  shortUp := fun _ _ => 1
  shortUp_pos := fun _ _ => one_pos
  bcgUp := fun _ _ => 1
  bcgUp_pos := fun _ _ => one_pos
  interior := fun _ _ _ =>
    { partialRowsStrategy (boundaryEarlyData K).toClosedEarlyData with
      threeSplittingExclusionBound := threeSplittingExclusionThreshold.{0, 0}
      threeSplittingExclusionBound_pos := threeSplittingExclusionThreshold_pos
      I₁ := ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2
      I₁_pos := VolumeComparison.sectionalThree_hyperbolic_integral_pos }
  cuspUp := fun _ _ _ _ _ => 1
  cuspUp_pos := fun _ _ _ _ _ => one_pos
  cuspRadii := fun _ _ _ _ _ _ => 0
  productUp := fun _ _ _ _ _ _ _ => 1
  productUp_pos := fun _ _ _ _ _ _ _ => one_pos
  tailLow := fun _ _ _ _ _ _ _ _ => 0
  fixedConstants := ∅

theorem nonempty_partialBoundaryThresholdValidity (K : ℕ) :
    PartialBoundaryThresholdValidity K (boundaryEarlyData K) (boundaryThresholds K) ∧
      ∃ R : BoundaryRegisterWithRefinedErrors (boundaryEarlyData K) (boundaryThresholds K),
        R.later.excl.β₃ ≤ threeSplittingExclusionThreshold.{0, 0} := by
  obtain ⟨hN, hP, hPs, hPz, hL, hΞ, hΞr, -⟩ := closedEarlyData_fields K
  have hv : PartialBoundaryThresholdValidity K (boundaryEarlyData K)
      (boundaryThresholds K) :=
    ⟨hN, hP, hPs, hPz, hL, hΞ, hΞr, fun _ _ _ => le_rfl, fun _ _ _ => rfl⟩
  obtain ⟨R⟩ := exists_boundaryRegisterWithDetailedErrors (boundaryEarlyData K) (boundaryThresholds K)
  exact ⟨hv, R, hv.β₃_le R⟩

protected theorem BoundaryStrategyRefines.refl {D : BoundaryEarlyData} (T : BoundaryThresholdsWithDetailedErrors D) :
    BoundaryStrategyRefines T T where
  ϑUp_le := fun _ => le_rfl
  shortUp_le := fun _ _ => le_rfl
  bcgUp_le := fun _ _ => le_rfl
  interior_refines := fun _ _ _ =>
    { Nb_eq := rfl, cw_eq := rfl, I₁_eq := rfl, LmaxLow_eq := rfl, endpointUp_eq := rfl,
      circleUp_le := fun _ _ _ _ => le_rfl, threeSplittingExclusionBound_le := le_rfl, β₂Up_le := fun _ _ _ => le_rfl,
      ΔLow_ge := fun _ _ _ _ => le_rfl, errorsUp_le := fun _ _ _ => le_rfl,
      sectionUp_le := fun _ _ _ _ => le_rfl, coarseBorderScale_le := fun _ _ _ _ _ => le_rfl,
      σcolUp_le := fun _ _ _ _ _ _ _ => le_rfl, scaleUp_le := fun _ _ _ _ => le_rfl,
      wUp_le := fun _ _ _ _ _ => le_rfl, splitUp_le := fun _ _ _ _ _ => le_rfl,
      β₁Up_le := fun _ _ _ _ _ _ => le_rfl, T₀Low_ge := fun _ _ _ _ _ _ _ => le_rfl,
      tailLow_ge := fun _ _ _ _ _ _ _ => le_rfl }
  cuspUp_le := fun _ _ _ _ _ => le_rfl
  cuspRadii_ge := fun _ _ _ _ _ _ => le_rfl
  productUp_le := fun _ _ _ _ _ _ _ => le_rfl
  tailLow_ge := fun _ _ _ _ _ _ _ _ => le_rfl
  fixed_subset := subset_rfl

end DifferentialGeometry.Geometry.Collapse
