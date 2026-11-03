module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRows
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterSharedModulus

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

theorem relaxed_constant : (2 * (5 / 3) * 165 : ℝ) = 550 := by norm_num

theorem relaxed_radius : (80 * (5 / 3) + 31 : ℝ) < 165 := by norm_num

theorem sharp_le_relaxed {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    (1 + 2 * (5 / 3) * (80 * (5 / 3) + 31) * b) ^ k ≤ (1 + 2 * (5 / 3) * 165 * b) ^ k := by
  apply pow_le_pow_left₀ (by positivity)
  nlinarith

def stageBufferAt {D : ClosedEarlyData} (st : ClosedStage D) (j : Fin 3) : ℝ :=
  (D.Ξ j (st.Γ j))⁻¹

theorem ClosedStage.one_le_stageBufferAt {D : ClosedEarlyData} (st : ClosedStage D)
    (j : Fin 3) : 1 ≤ stageBufferAt st j := by
  have hpos := D.Ξ_pos j (st.Γ j) (st.Γ_pos j)
  have hlt : D.Ξ j (st.Γ j) < 1 / 10 := (st.Ξ_lt j).trans_le (min_le_left _ _)
  exact one_le_inv₀ hpos |>.mpr (by linarith)

def stageNbAt {D : ClosedEarlyData} (st : ClosedStage D) (j : Fin 3) : ℝ :=
  (⌈(1 + 2 * (5 / 3) * 165 * stageBufferAt st j) ^ gafStageDim j⌉₊ : ℝ)

def stageCwAt {D : ClosedEarlyData} (st : ClosedStage D) (j : Fin 3) : ℝ :=
  Classical.choose nb_cw_stage_selection j (stageBufferAt st j)

theorem stageCwAt_nonneg {D : ClosedEarlyData} (st : ClosedStage D) (j : Fin 3) :
    0 ≤ stageCwAt st j :=
  (Classical.choose_spec nb_cw_stage_selection j (stageBufferAt st j)
    (st.one_le_stageBufferAt j)).1

def maxNb {D : ClosedEarlyData} (st : ClosedStage D) : ℝ :=
  max (stageNbAt st 0) (max (stageNbAt st 1) (stageNbAt st 2))

def maxCw {D : ClosedEarlyData} (st : ClosedStage D) : ℝ :=
  max (stageCwAt st 0) (max (stageCwAt st 1) (stageCwAt st 2))

theorem stageNbAt_le_max {D : ClosedEarlyData} (st : ClosedStage D) (j : Fin 3) :
    stageNbAt st j ≤ maxNb st := by
  unfold maxNb
  fin_cases j
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem stageCwAt_le_max {D : ClosedEarlyData} (st : ClosedStage D) (j : Fin 3) :
    stageCwAt st j ≤ maxCw st := by
  unfold maxCw
  fin_cases j
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem maxNb_nonneg {D : ClosedEarlyData} (st : ClosedStage D) : 0 ≤ maxNb st :=
  (Nat.cast_nonneg _).trans (stageNbAt_le_max st 0)

theorem maxCw_nonneg {D : ClosedEarlyData} (st : ClosedStage D) : 0 ≤ maxCw st :=
  (stageCwAt_nonneg st 0).trans (stageCwAt_le_max st 0)

theorem stageNbAt_zero {D : ClosedEarlyData} (st : ClosedStage D) :
    stageNbAt st 0 = sharedNb st ∧ stageCwAt st 0 = sharedCw st :=
  ⟨rfl, rfl⟩

theorem ClosedStage.interior_stageBufferAt {K : ℕ} (st : ClosedStage (earlyDataShared K))
    (j : Fin 3) : st.Γ j * ((80 * (5 / 3) + 31) * stageBufferAt st j + 2) < 1 :=
  (earlyDataShared_stage_mean st j).1

theorem nb_cw_slots_max {D : ClosedEarlyData} (S : ClosedStage D) (j : Fin 3) :
    ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
      (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
      (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
      (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
      (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
        εr e T V vs ζ Λz),
      0 ≤ Λ → 1 ≤ Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → e ≤ 1 / 8 →
      1000000 * Δ * Λ < 1 / 100000 →
      ∀ sel : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
      (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero j,
        cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero j)
          (sel x) = x) →
      ∀ sg : ℝ, 0 < sg → 128 * stageBufferAt S j * sg ≤ 1 / 5 →
      ∀ Γ : ℝ, 0 < Γ → Γ * ((80 * (5 / 3) + 31) * stageBufferAt S j + 2) < 1 →
      ∀ plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
        Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      (∀ x ∈ gafCloud P.toLocalChartFamily P.zero j,
        Module.finrank ℝ (plane x) = gafStageDim j) →
      (∀ x ∈ gafCloud P.toLocalChartFamily P.zero j,
        hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero j ∩
            ball x (sg * ρ (sel x) / Γ))
          ((AffineSubspace.mk' x (plane x) :
              Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
            ball x (sg * ρ (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (sel x)))) →
      ∀ (I : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (hI : I.Finite), I ⊆ gafCloud P.toLocalChartFamily P.zero j →
        I.PairwiseDisjoint (fun i => ball i (sg * ρ (sel i))) →
        (∀ x ∈ gafCloud P.toLocalChartFamily P.zero j,
          ((I ∩ {i | (closedBall i (80 * stageBufferAt S j * (sg * ρ (sel i))) ∩
              ball x (30 * stageBufferAt S j * (sg * ρ (sel x)))).Nonempty}).ncard : ℝ) ≤
            maxNb S ∧
          ∀ i ∈ I, (closedBall i (80 * stageBufferAt S j * (sg * ρ (sel i))) ∩
              ball x (30 * stageBufferAt S j * (sg * ρ (sel x)))).Nonempty →
            sg * ρ (sel x) / (5 / 3) ≤ sg * ρ (sel i) ∧
            sg * ρ (sel i) ≤ (5 / 3) * (sg * ρ (sel x)) ∧
            dist i x < 165 * stageBufferAt S j * (sg * ρ (sel x))) ∧
        ((⋃ x ∈ gafCloud P.toLocalChartFamily P.zero j,
            ball x (8 * stageBufferAt S j * (sg * ρ (sel x)))) ⊆
          ⋃ i ∈ I, ball i (20 * stageBufferAt S j * (sg * ρ (sel i))) →
          ∀ x ∈ gafCloud P.toLocalChartFamily P.zero j,
          ∀ y ∈ ball x (8 * stageBufferAt S j * (sg * ρ (sel x))),
            (∑ i ∈ hI.toFinset, ‖fderiv ℝ (fun y' => ballCutoff i
                (40 * stageBufferAt S j * (sg * ρ (sel i)))
                (2 * (40 * stageBufferAt S j * (sg * ρ (sel i)))) y' /
                (∑ a ∈ hI.toFinset, ballCutoff a (40 * stageBufferAt S j * (sg * ρ (sel a)))
                  (2 * (40 * stageBufferAt S j * (sg * ρ (sel a)))) y')) y‖) ≤
              maxCw S / (sg * ρ (sel x))) := by
  intro X _ _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hΛ hΔ hμ hτ he hLΛ sel hsel sg hsg hbsg Γ hΓ hint plane hdim hcloud I hI hIc hId
  have h := (Classical.choose_spec nb_cw_stage_selection j (stageBufferAt S j)
    (S.one_le_stageBufferAt j)).2 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ
    δ εr e T V vs ζ Λz P hΛ hΔ hμ hτ he hLΛ sel hsel sg hsg hbsg Γ hΓ hint plane hdim hcloud I hI
    hIc hId
  refine ⟨fun x hx => ?_, fun hcov x hx y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := h.1 x hx
    exact ⟨h1.trans (stageNbAt_le_max S j), h2⟩
  · refine (h.2 hcov x hx y hy).trans ?_
    have hr : 0 < sg * ρ (sel x) := mul_pos hsg (hρ (sel x))
    exact div_le_div_of_nonneg_right (stageCwAt_le_max S j) hr.le

def rowsStrategyNbMaxC (D : ClosedEarlyData) : ClosedStaticThresholds D :=
  { rowsStrategy D with
    Nb := maxNb
    Nb_nonneg := maxNb_nonneg
    cw := maxCw
    cw_nonneg := maxCw_nonneg }

theorem rowsStrategyNbMaxC_below (D : ClosedEarlyData) :
    ClosedStrategyBelow (rowsStrategyNbMaxC D) (rowsStrategy D) where
  threshold_le_threeSplittingExclusionThreshold := le_rfl
  circleUp_le := fun _ _ _ _ _ => le_rfl
  β₂Up_le := fun _ _ _ => le_rfl
  ΔLow_ge := fun _ _ _ _ => le_rfl
  errorsUp_le := fun _ _ _ => le_rfl
  sectionUp_le := fun _ _ _ _ => le_rfl
  coarseBorderScale_le := fun _ _ _ _ _ => le_rfl
  endpointUp_le := fun _ _ _ _ _ _ => le_rfl
  σcolUp_le := fun _ _ _ _ _ _ _ => le_rfl
  scaleUp_le := fun _ _ _ _ => le_rfl
  wUp_le := fun _ _ _ _ _ => le_rfl
  splitUp_le := fun _ _ _ _ _ => le_rfl
  β₁Up_le := fun _ _ _ _ _ _ => le_rfl
  T₀Low_ge := fun _ _ _ _ _ _ _ => le_rfl
  LmaxLow_ge := fun _ _ _ _ _ _ => le_rfl
  tailLow_ge := fun _ _ _ _ _ _ _ => le_rfl

theorem ClosedStaticRegister.scaleConstant_maxNb {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) (R : ClosedStaticRegister D T) :
    closedStaticScaleConstant D T R.stage = 100 * (D.L₀ + 1) *
      (1 + D.bcut + maxNb R.stage * maxCw R.stage / R.stage.Sig 0) ∧
    (∀ j, stageNbAt R.stage j ≤ T.Nb R.stage ∧ stageCwAt R.stage j ≤ T.cw R.stage) ∧
    100 * (D.L₀ + 1) * (1 + D.bcut + maxNb R.stage * maxCw R.stage / R.stage.Sig 0) *
      R.later.excl.Δ * R.later.scale.Λ < 1 / 10 ^ 6 := by
  have hC : closedStaticScaleConstant D T R.stage = 100 * (D.L₀ + 1) *
      (1 + D.bcut + maxNb R.stage * maxCw R.stage / R.stage.Sig 0) := by
    unfold closedStaticScaleConstant
    rw [hNb, hcw]
  refine ⟨hC, fun j => ⟨hNb ▸ stageNbAt_le_max R.stage j,
    hcw ▸ stageCwAt_le_max R.stage j⟩, ?_⟩
  rw [← hC]
  exact R.later.regScale_Cρ

theorem ClosedStaticThresholds.inf_constants {D : ClosedEarlyData} (U₁ U₂ : ClosedStaticThresholds D) :
    (U₁.inf U₂).Nb = U₁.Nb ∧ (U₁.inf U₂).cw = U₁.cw ∧ (U₁.inf U₂).I₁ = U₁.I₁ ∧
      (U₁.inf U₂).volumeScale = U₁.volumeScale ∧ (U₁.inf U₂).H = U₁.H :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem closedScaleConstant_inf_ge_right {D : ClosedEarlyData} {U₁ U₂ : ClosedStaticThresholds D}
    (hNb : ∀ st, U₂.Nb st ≤ U₁.Nb st) (hcw : ∀ st, U₂.cw st ≤ U₁.cw st) (st : ClosedStage D) :
    closedStaticScaleConstant D U₂ st ≤ closedStaticScaleConstant D (U₁.inf U₂) st := by
  unfold closedStaticScaleConstant
  have hL : 0 ≤ 100 * (D.L₀ + 1) := by have := D.one_le_L₀; positivity
  apply mul_le_mul_of_nonneg_left _ hL
  have hS := st.Sig_pos 0
  have hm : U₂.Nb st * U₂.cw st ≤ (U₁.inf U₂).Nb st * (U₁.inf U₂).cw st :=
    mul_le_mul (hNb st) (hcw st) (U₂.cw_nonneg st) (U₁.Nb_nonneg st)
  have := div_le_div_of_nonneg_right hm hS.le
  linarith

theorem regScale_Cρ_of_le {D : ClosedEarlyData} {T U : ClosedStaticThresholds D}
    (R : ClosedStaticRegister D T) (h : closedStaticScaleConstant D U R.stage ≤
      closedStaticScaleConstant D T R.stage) :
    closedStaticScaleConstant D U R.stage * R.later.excl.Δ * R.later.scale.Λ < 1 / 10 ^ 6 := by
  have hΔ := R.later.Δ_pos
  have hΛ := R.later.Λ_pos
  have hDL : 0 < R.later.excl.Δ * R.later.scale.Λ := mul_pos hΔ hΛ
  have h1 := mul_le_mul_of_nonneg_right h hDL.le
  have h2 := R.later.regScale_Cρ
  rw [mul_assoc] at h2 ⊢
  linarith

theorem rowsStrategy_constants (D : ClosedEarlyData) :
    (rowsStrategy D).Nb = (scaleStrategy D).Nb ∧
      (rowsStrategy D).Nb = (staticPartialRowsStrategy D).Nb ∧
      (rowsStrategy D).Nb = (circleRowsStrategy D).Nb ∧
      (rowsStrategy D).cw = (staticPartialRowsStrategy D).cw ∧
      (rowsStrategy D).cw = (circleRowsStrategy D).cw ∧
      (rowsStrategy D).volumeScale = (staticPartialRowsStrategy D).volumeScale ∧
      (rowsStrategy D).volumeScale = (circleRowsStrategy D).volumeScale ∧
      (rowsStrategy D).H = (staticPartialRowsStrategy D).H ∧
      (rowsStrategy D).H = (circleRowsStrategy D).H ∧
      (rowsStrategy D).I₁ = ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 ∧
      (staticPartialRowsStrategy D).I₁ = 1 ∧ (circleRowsStrategy D).I₁ = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DifferentialGeometry.Geometry.Collapse
