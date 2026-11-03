module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterProvenance
public import DifferentialGeometry.Geometry.Collapse.ClosedStaticRegisterConstruction
public import DifferentialGeometry.Geometry.Fibration.StageCloudBudgetInterior
public import DifferentialGeometry.Geometry.Fibration.StageMeanShared
import all Mathlib.Geometry.Manifold.Submersion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

def sharedRange (k K : ℕ) : ℝ := Classical.choose (shared_modulus k K)

def sharedModulus (k K : ℕ) : ℝ → ℝ :=
  Classical.choose (Classical.choose_spec (shared_modulus k K)).2

theorem sharedRange_pos (k K : ℕ) : 0 < sharedRange k K :=
  (Classical.choose_spec (shared_modulus k K)).1

theorem sharedModulus_tendsto (k K : ℕ) :
    Tendsto (sharedModulus k K) (𝓝[>] 0) (𝓝 0) :=
  (Classical.choose_spec (Classical.choose_spec (shared_modulus k K)).2).1

theorem sharedModulus_on_range (k K : ℕ) {Γ : ℝ} (hΓ : 0 < Γ)
    (hΓ1 : Γ < sharedRange k K) :
    (∃ m : ℕ, sharedModulus k K Γ = (1 / 2 : ℝ) ^ (m + 4)) ∧
      smoothingModulusAt k K (5 / 3) (sharedModulus k K) Γ ∧
      Γ * ((80 * (5 / 3) + 31) * (sharedModulus k K Γ)⁻¹ + 2) < 1 :=
  let h := (Classical.choose_spec (Classical.choose_spec
    (shared_modulus k K)).2).2 Γ hΓ hΓ1
  ⟨h.1, h.2.1, h.2.2.1⟩

def modulusShared (K : ℕ) (j : Fin 3) (Γ : ℝ) : ℝ :=
  if Γ < sharedRange (gafStageDim j) K then sharedModulus (gafStageDim j) K Γ else 1

theorem modulusShared_smoothing_modulus_at (K : ℕ) (j : Fin 3) {Γ : ℝ} (hΓ : 0 < Γ)
    (hΓ1 : Γ < sharedRange (gafStageDim j) K) :
    smoothingModulusAt (gafStageDim j) K (5 / 3) (modulusShared K j) Γ :=
  smoothing_modulus_at_congr (by simp only [modulusShared, hΓ1, ↓reduceIte])
    (sharedModulus_on_range _ K hΓ hΓ1).2.1

theorem modulusShared_pos (K : ℕ) (j : Fin 3) {Γ : ℝ} (hΓ : 0 < Γ) :
    0 < modulusShared K j Γ := by
  by_cases h : Γ < sharedRange (gafStageDim j) K
  · obtain ⟨m, hm⟩ := (sharedModulus_on_range _ K hΓ h).1
    simp only [modulusShared, h, ↓reduceIte, hm]
    positivity
  · simp only [modulusShared, h, ↓reduceIte]
    exact one_pos

theorem modulusShared_tendsto (K : ℕ) (j : Fin 3) :
    Tendsto (modulusShared K j) (𝓝[>] 0) (𝓝 0) := by
  refine (sharedModulus_tendsto (gafStageDim j) K).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sharedRange_pos (gafStageDim j) K))]
    with Γ hΓ
  have hΓ' : Γ < sharedRange (gafStageDim j) K := hΓ
  simp only [modulusShared, hΓ', ↓reduceIte]

def earlyDataShared (K : ℕ) : ClosedEarlyData where
  N := gafMultiplicity
  P := max 1 (max cgpProfileBound (max sgpProfileBound zeroProfileBound))
  one_le_P := le_max_left _ _
  C := gafGraphConst
  C_pos := gafGraphConst_pos
  L₀ := max 1 gafDerivativeBound
  one_le_L₀ := le_max_left _ _
  Ξ := modulusShared K
  Ξ_pos := fun j _ hΓ => modulusShared_pos K j hΓ
  Ξ_tendsto := modulusShared_tendsto K

theorem ClosedStage.Γ_lt_sharedRange {K : ℕ} (st : ClosedStage (earlyDataShared K))
    (j : Fin 3) : st.Γ j < sharedRange (gafStageDim j) K := by
  by_contra h
  have hlt := st.Ξ_lt j
  have hb : closedAccuracyBound (earlyDataShared K) (st.c j) ≤ 1 / 10 := min_le_left _ _
  have h1 : (earlyDataShared K).Ξ j (st.Γ j) = 1 := by
    change modulusShared K j (st.Γ j) = 1
    simp only [modulusShared, h, ↓reduceIte]
  rw [h1] at hlt
  linarith

theorem earlyDataShared_Ξ_eq {K : ℕ} (st : ClosedStage (earlyDataShared K))
    (j : Fin 3) :
    (earlyDataShared K).Ξ j (st.Γ j) = sharedModulus (gafStageDim j) K (st.Γ j) := by
  change modulusShared K j (st.Γ j) = _
  simp only [modulusShared, st.Γ_lt_sharedRange j, ↓reduceIte]

theorem earlyDataShared_fields (K : ℕ) :
    gafMultiplicity ≤ (earlyDataShared K).N ∧ cgpProfileBound ≤ (earlyDataShared K).P ∧
      sgpProfileBound ≤ (earlyDataShared K).P ∧
      zeroProfileBound ≤ (earlyDataShared K).P ∧
      gafDerivativeBound ≤ (earlyDataShared K).L₀ ∧
      (∀ j, isSmoothingModulus (gafStageDim j) K (5 / 3) ((earlyDataShared K).Ξ j)) ∧
      (∀ (st : ClosedStage (earlyDataShared K)) j,
        smoothingModulusAt (gafStageDim j) K (5 / 3) ((earlyDataShared K).Ξ j) (st.Γ j)) ∧
      ∀ j, gafGraphConst j ≤ (earlyDataShared K).C j := by
  refine ⟨le_rfl, (le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _), le_max_right _ _,
    fun j => ?_, fun st j => modulusShared_smoothing_modulus_at K j (st.Γ_pos j)
      (st.Γ_lt_sharedRange j), fun j => le_rfl⟩
  exact ⟨_, sharedRange_pos (gafStageDim j) K, modulusShared_tendsto K j,
    fun Γ hΓ hΓ1 => modulusShared_smoothing_modulus_at K j hΓ hΓ1⟩

theorem earlyDataShared_stage_mean {K : ℕ} (st : ClosedStage (earlyDataShared K))
    (j : Fin 3) :
    st.Γ j * ((80 * (5 / 3) + 31) * ((earlyDataShared K).Ξ j (st.Γ j))⁻¹ + 2) < 1 ∧
    ∃ cw : ℝ, 0 ≤ cw ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
      (S T : Set H), S ⊆ T → TotallyBounded S →
      ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
      (∀ x ∈ S, Module.finrank ℝ (P x) = gafStageDim j) →
      ∀ rmin R : ℝ, 0 < rmin → (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
      (∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * ((earlyDataShared K).Ξ j (st.Γ j))⁻¹ * max (r y)
          (r x) →
        r x / (5 / 3) ≤ r y ∧ r y ≤ (5 / 3) * r x) →
      (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / st.Γ j))
        ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / st.Γ j)) ≤
          ENNReal.ofReal (st.Γ j * r x)) →
      ∃ a : H → H, ContDiffOn ℝ ∞ a (⋃ x ∈ S, ball x (r x)) ∧
        ∀ x ∈ S, ∀ z ∈ ball x (r x),
          ‖a z - (x + (P x).starProjection (z - x))‖ ≤ ((earlyDataShared K).Ξ j (st.Γ j)) *
              r x ∧
          DifferentiableAt ℝ a z ∧
          ‖fderiv ℝ a z - (P x).starProjection‖ ≤ ((earlyDataShared K).Ξ j (st.Γ j)) ∧
          (∀ (Kk : Submodule ℝ H) (c : H),
            (∀ i ∈ S, (closedBall i (80 * ((earlyDataShared K).Ξ j (st.Γ j))⁻¹ * r i) ∩
                ball x (8 * ((earlyDataShared K).Ξ j (st.Γ j))⁻¹ * r x)).Nonempty →
              Kk.starProjection i = c ∧ P i ≤ Kkᗮ) →
            Kk.starProjection (a z) = c) ∧
          ∀ ℓ : H →L[ℝ] ℝ,
            (∀ i ∈ S, (closedBall i (80 * ((earlyDataShared K).Ξ j (st.Γ j))⁻¹ * r i) ∩
                ball x (8 * ((earlyDataShared K).Ξ j (st.Γ j))⁻¹ * r x)).Nonempty →
              P i ≤ LinearMap.ker (ℓ : H →ₗ[ℝ] ℝ)) →
            ∀ R₀ β : ℝ,
            (∀ i ∈ S, (closedBall i (80 * ((earlyDataShared K).Ξ j (st.Γ j))⁻¹ * r i) ∩
                ball x (8 * ((earlyDataShared K).Ξ j (st.Γ j))⁻¹ * r x)).Nonempty → |ℓ i -
                    R₀| ≤ β) →
            |ℓ (a z) - R₀| ≤ β ∧ ‖ℓ.comp (fderiv ℝ a z)‖ ≤ 2 * cw * β / r x := by
  have h := (Classical.choose_spec (Classical.choose_spec
    (shared_modulus (gafStageDim j) K)).2).2 (st.Γ j) (st.Γ_pos j)
    (st.Γ_lt_sharedRange j)
  rw [earlyDataShared_Ξ_eq st j]
  exact h.2.2

def stageBuffer {D : ClosedEarlyData} (st : ClosedStage D) : ℝ := (D.Ξ 0 (st.Γ 0))⁻¹

theorem ClosedStage.one_le_stageBuffer {D : ClosedEarlyData} (st : ClosedStage D) :
    1 ≤ stageBuffer st := by
  have hpos := D.Ξ_pos 0 (st.Γ 0) (st.Γ_pos 0)
  have hlt : D.Ξ 0 (st.Γ 0) < 1 / 10 := (st.Ξ_lt 0).trans_le (min_le_left _ _)
  exact one_le_inv₀ hpos |>.mpr (by linarith)

def sharedNb {D : ClosedEarlyData} (st : ClosedStage D) : ℝ :=
  (⌈(1 + 2 * (5 / 3) * 165 * stageBuffer st) ^ gafStageDim 0⌉₊ : ℝ)

def sharedCw {D : ClosedEarlyData} (st : ClosedStage D) : ℝ :=
  Classical.choose nb_cw_stage_selection 0 (stageBuffer st)

theorem sharedCw_nonneg {D : ClosedEarlyData} (st : ClosedStage D) :
    0 ≤ sharedCw st :=
  (Classical.choose_spec nb_cw_stage_selection 0 (stageBuffer st)
    st.one_le_stageBuffer).1

theorem ClosedStage.interior_stageBuffer {K : ℕ} (st : ClosedStage (earlyDataShared K)) :
    st.Γ 0 * ((80 * (5 / 3) + 31) * stageBuffer st + 2) < 1 :=
  (earlyDataShared_stage_mean st 0).1

def sharedClosedThresholds (K : ℕ) : ClosedStaticThresholds (earlyDataShared K) where
  Nb := sharedNb
  Nb_nonneg := fun _ => Nat.cast_nonneg _
  cw := sharedCw
  cw_nonneg := sharedCw_nonneg
  threeSplittingExclusionBound := 1
  threeSplittingExclusionBound_pos := one_pos
  circleUp := fun _ _ _ _ _ => 1
  circleUp_pos := fun _ _ _ _ _ => one_pos
  β₂Up := fun _ _ _ => 1
  β₂Up_pos := fun _ _ _ => one_pos
  ΔLow := fun _ _ _ _ => 0
  errorsUp := fun _ _ _ => 1
  errorsUp_pos := fun _ _ _ => one_pos
  sectionUp := fun _ _ _ _ => 1
  sectionUp_pos := fun _ _ _ _ => one_pos
  coarseBorderBound := fun _ _ _ _ _ => 1
  coarseBorderBound_pos := fun _ _ _ _ _ => one_pos
  endpointUp := fun _ _ _ _ _ _ => 1
  endpointUp_pos := fun _ _ _ _ _ _ => one_pos
  σcolUp := fun _ _ _ _ _ _ _ => 1
  σcolUp_pos := fun _ _ _ _ _ _ _ => one_pos
  I₁ := 1
  I₁_pos := one_pos
  scaleUp := fun _ _ _ _ => 1
  scaleUp_pos := fun _ _ _ _ => one_pos
  wUp := fun _ _ _ _ _ => 1
  wUp_pos := fun _ _ _ _ _ => one_pos
  splitUp := fun _ _ _ _ _ => 1
  splitUp_pos := fun _ _ _ _ _ => one_pos
  β₁Up := fun _ _ _ _ _ _ => 1
  β₁Up_pos := fun _ _ _ _ _ _ => one_pos
  T₀Low := fun _ _ _ _ _ _ _ => 0
  volumeScale := fun _ _ _ _ _ _ _ T₀ => T₀
  T₀_le_lpa02V := fun _ _ _ _ _ _ _ _ => le_rfl
  LmaxLow := fun _ _ _ _ _ _ => 0
  tailLow := fun _ _ _ _ _ _ _ => 0
  H := fun α => (α : ℝ)
  H_tendsto := tendsto_natCast_atTop_atTop

theorem shared_closedRegister_facts (K : ℕ) :
    ∃ R : ClosedStaticRegister (earlyDataShared K) (sharedClosedThresholds K),
      smoothingModulusAt (gafStageDim 0) K (5 / 3) ((earlyDataShared K).Ξ 0) (R.stage.Γ 0) ∧
      1 ≤ stageBuffer R.stage ∧
      R.stage.Γ 0 * ((80 * (5 / 3) + 31) * stageBuffer R.stage + 2) < 1 ∧
      (sharedClosedThresholds K).Nb R.stage =
        (⌈(1 + 2 * (5 / 3) * 165 * stageBuffer R.stage) ^ gafStageDim 0⌉₊ : ℝ) ∧
      0 ≤ (sharedClosedThresholds K).cw R.stage := by
  obtain ⟨R⟩ := exists_closedStaticRegister (earlyDataShared K) (sharedClosedThresholds K)
  exact ⟨R, (earlyDataShared_fields K).2.2.2.2.2.2.1 R.stage 0,
    R.stage.one_le_stageBuffer, R.stage.interior_stageBuffer, rfl,
    sharedCw_nonneg R.stage⟩

end DifferentialGeometry.Geometry.Collapse
