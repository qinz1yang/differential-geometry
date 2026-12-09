module

public import DifferentialGeometry.Analysis.Asymptotics.ExponentialBounds
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.FirstScaleEverywhere
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.StandingSequence
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterPartialRowsStrategy
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterBranchOuts
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRowOuts
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterThresholdValidity
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageClouds
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterValidityCore
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyParameterRefinement
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

def circleRowThreeSigma (θ ν : ℝ) : ℝ :=
  if h : 0 < θ ∧ θ < 1 ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (circle_zero_row_out h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 1

def circleRowThreeEtaTwo (θ ν : ℝ) : ℝ :=
  if h : 0 < θ ∧ θ < 1 ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (Classical.choose_spec (circle_zero_row_out h.1 h.2.1 h.2.2.1 h.2.2.2)).2.2
  else 1

def circleRowThreeGammaZero (θ ν : ℝ) : ℝ :=
  if h : 0 < θ ∧ θ < 1 ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (Classical.choose_spec (Classical.choose_spec
      (circle_zero_row_out h.1 h.2.1 h.2.2.1 h.2.2.2)).2.2).2
  else 1

def circleRowThreeEtaOne (θ ν : ℝ) : ℝ :=
  if h : 0 < θ ∧ θ < 1 ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (circle_zero_row_out h.1 h.2.1 h.2.2.1 h.2.2.2)).2.2).2).2
  else 1

def circleSmoothingSigma (θ ν : ℝ) : ℝ :=
  if h : 0 < θ ∧ θ < 1 ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (circle_height_row_out h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 1

def circleSmoothingBetaTwoThreshold (θ ν : ℝ) : ℝ :=
  if h : 0 < θ ∧ θ < 1 ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (Classical.choose_spec (circle_height_row_out h.1 h.2.1 h.2.2.1 h.2.2.2)).2.2
  else 1

def circleSmoothingGammaThreshold (θ ν : ℝ) : ℝ :=
  if h : 0 < θ ∧ θ < 1 ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (Classical.choose_spec (Classical.choose_spec
      (circle_height_row_out h.1 h.2.1 h.2.2.1 h.2.2.2)).2.2).2
  else 1

def circleSmoothingBetaCThreshold (θ ν : ℝ) : ℝ :=
  if h : 0 < θ ∧ θ < 1 ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (circle_height_row_out h.1 h.2.1 h.2.2.1 h.2.2.2)).2.2).2).2
  else 1

def circleGraphApproximationSigma (eg ν : ℝ) : ℝ :=
  if h : 0 < eg ∧ eg < 1 / 100 ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (exists_circle_graph_approximation h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 1

def circleGraphApproximationBetaTwoThreshold (eg ν : ℝ) : ℝ :=
  if h : 0 < eg ∧ eg < 1 / 100 ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (Classical.choose_spec (exists_circle_graph_approximation h.1 h.2.1 h.2.2.1 h.2.2.2)).2.2
  else 1

def circleGraphApproximationGammaThreshold (eg ν : ℝ) : ℝ :=
  if h : 0 < eg ∧ eg < 1 / 100 ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (Classical.choose_spec (Classical.choose_spec
      (exists_circle_graph_approximation h.1 h.2.1 h.2.2.1 h.2.2.2)).2.2)
  else 1

def circleGraphApproximationBetaCThreshold (eg ν : ℝ) : ℝ :=
  if h : 0 < eg ∧ eg < 1 / 100 ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (exists_circle_graph_approximation h.1 h.2.1 h.2.2.1 h.2.2.2)).2.2))
  else 1

def circleGraphApproximationTheta (eg ν : ℝ) : ℝ :=
  if h : 0 < eg ∧ eg < 1 / 100 ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (exists_circle_graph_approximation h.1 h.2.1 h.2.2.1 h.2.2.2)).2.2)))
  else 1

def circleGraphApproximationBetaOneThreshold (eg ν Δ : ℝ) : ℝ :=
  if h : 0 < eg ∧ eg < 1 / 100 ∧ 0 < ν ∧ ν < 1 ∧ 1200 ≤ Δ then
    Classical.choose ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec
        (exists_circle_graph_approximation h.1 h.2.1 h.2.2.1 h.2.2.2.1)).2.2)))).2.2.2.2.2 Δ h.2.2.2.2)
  else 1

def circlePlaneApproximationSigma (Γ sg eg ν : ℝ) : ℝ :=
  if h : 0 < Γ ∧ Γ < 1 ∧ 0 < sg ∧ sg < Γ / 200 ∧ sg < Γ ^ 3 / (100 * tcpGraphConst) ∧
      0 < eg ∧ eg < 1 / 100 ∧ eg < Γ * sg / 100 ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (exists_circle_plane_approximation h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1
        h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2)
  else 1

def circlePlaneApproximationBetaTwoThreshold (Γ sg eg ν : ℝ) : ℝ :=
  if h : 0 < Γ ∧ Γ < 1 ∧ 0 < sg ∧ sg < Γ / 200 ∧ sg < Γ ^ 3 / (100 * tcpGraphConst) ∧
      0 < eg ∧ eg < 1 / 100 ∧ eg < Γ * sg / 100 ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (Classical.choose_spec (exists_circle_plane_approximation h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
        h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2)).2.2
  else 1

def circlePlaneApproximationGammaThreshold (Γ sg eg ν : ℝ) : ℝ :=
  if h : 0 < Γ ∧ Γ < 1 ∧ 0 < sg ∧ sg < Γ / 200 ∧ sg < Γ ^ 3 / (100 * tcpGraphConst) ∧
      0 < eg ∧ eg < 1 / 100 ∧ eg < Γ * sg / 100 ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_circle_plane_approximation h.1 h.2.1
      h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
        h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2)).2.2)
  else 1

def circlePlaneApproximationBetaCThreshold (Γ sg eg ν : ℝ) : ℝ :=
  if h : 0 < Γ ∧ Γ < 1 ∧ 0 < sg ∧ sg < Γ / 200 ∧ sg < Γ ^ 3 / (100 * tcpGraphConst) ∧
      0 < eg ∧ eg < 1 / 100 ∧ eg < Γ * sg / 100 ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (exists_circle_plane_approximation h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
        h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2)).2.2))
  else 1

def circlePlaneApproximationTheta (Γ sg eg ν : ℝ) : ℝ :=
  if h : 0 < Γ ∧ Γ < 1 ∧ 0 < sg ∧ sg < Γ / 200 ∧ sg < Γ ^ 3 / (100 * tcpGraphConst) ∧
      0 < eg ∧ eg < 1 / 100 ∧ eg < Γ * sg / 100 ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (exists_circle_plane_approximation h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
        h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
        h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2)).2.2)))
  else 1

def circlePlaneApproximationBetaOneThreshold (Γ sg eg ν Δ : ℝ) : ℝ :=
  if h : 0 < Γ ∧ Γ < 1 ∧ 0 < sg ∧ sg < Γ / 200 ∧ sg < Γ ^ 3 / (100 * tcpGraphConst) ∧
      0 < eg ∧ eg < 1 / 100 ∧ eg < Γ * sg / 100 ∧ 0 < ν ∧ ν < 1 ∧ 1200 ≤ Δ then
    Classical.choose ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec
      (exists_circle_plane_approximation h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
          h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1)).2.2)))).2.2.2.2.2 Δ
            h.2.2.2.2.2.2.2.2.2.2)
  else 1

def circleRowsStrategy (D : ClosedEarlyData) : ClosedStaticThresholds D where
  Nb := fun _ => 0
  Nb_nonneg := fun _ => le_rfl
  cw := fun _ => 0
  cw_nonneg := fun _ => le_rfl
  threeSplittingExclusionBound := 1 / 2
  threeSplittingExclusionBound_pos := by norm_num
  circleUp := fun st β₃ _ _ θ₂ => min (posOr (circleRowThreeGammaZero θ₂ (β₃ / 3)))
    (min (posOr (circleSmoothingGammaThreshold θ₂ (β₃ / 3)))
    (min (posOr (circleSmoothingBetaCThreshold θ₂ (β₃ / 3)))
    (min (posOr (circleGraphApproximationGammaThreshold (st.e 0) (β₃ / 3)))
    (min (posOr (circleGraphApproximationBetaCThreshold (st.e 0) (β₃ / 3)))
    (min (posOr (circlePlaneApproximationGammaThreshold (st.Γ 0) (st.Sig 0) (st.e 0) (β₃ / 3)))
      (posOr (circlePlaneApproximationBetaCThreshold (st.Γ 0) (st.Sig 0) (st.e 0) (β₃ / 3))))))))
  circleUp_pos := fun _ _ _ _ _ => by simp only [lt_min_iff, posOr_pos, and_self]
  β₂Up := fun st ci β₃ => min (posOr (circleRowThreeSigma ci.θ₂ (β₃ / 3)) / 3)
    (min (posOr (circleRowThreeEtaTwo ci.θ₂ (β₃ / 3)))
    (min (posOr (circleSmoothingSigma ci.θ₂ (β₃ / 3)) / 3)
    (min (posOr (circleSmoothingBetaTwoThreshold ci.θ₂ (β₃ / 3)))
    (min (posOr (circleGraphApproximationSigma (st.e 0) (β₃ / 3)) / 3)
    (min (posOr (circleGraphApproximationBetaTwoThreshold (st.e 0) (β₃ / 3)))
    (min (posOr (circlePlaneApproximationSigma (st.Γ 0) (st.Sig 0) (st.e 0) (β₃ / 3)) / 3)
      (posOr (circlePlaneApproximationBetaTwoThreshold (st.Γ 0) (st.Sig 0) (st.e 0) (β₃ / 3)))))))))
  β₂Up_pos := fun _ _ _ => by
    simp only [lt_min_iff, posOr_pos, and_self, div_pos (posOr_pos _) three_pos]
  ΔLow := fun _ _ _ _ => 0
  errorsUp := fun st ci ex => min (posOr (ci.θ₂ ^ 2 / 1000))
    (min (posOr (ci.θ₂ / 100))
    (min (posOr (circleGraphApproximationTheta (st.e 0) (ex.β₃ / 3) ^ 2 / 1000))
    (min (posOr (circleGraphApproximationTheta (st.e 0) (ex.β₃ / 3) / 100))
    (min (posOr (circlePlaneApproximationTheta (st.Γ 0) (st.Sig 0) (st.e 0) (ex.β₃ / 3) ^ 2 / 1000))
    (min (posOr (circlePlaneApproximationTheta (st.Γ 0) (st.Sig 0) (st.e 0) (ex.β₃ / 3) / 100)) 1)))))
  errorsUp_pos := fun _ _ _ => by simp only [lt_min_iff, posOr_pos, and_self, zero_lt_one]
  sectionUp := fun st _ ex _ => min (posOr (circleGraphApproximationTheta (st.e 0) (ex.β₃ / 3) / 100 / ex.Δ))
    (posOr (circlePlaneApproximationTheta (st.Γ 0) (st.Sig 0) (st.e 0) (ex.β₃ / 3) / 100 / ex.Δ))
  sectionUp_pos := fun _ _ _ _ => by simp only [lt_min_iff, posOr_pos, and_self]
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
  splitUp := fun st _ ex _ _ => min (posOr (circleGraphApproximationBetaOneThreshold (st.e 0) (ex.β₃ / 3) ex.Δ))
    (posOr (circlePlaneApproximationBetaOneThreshold (st.Γ 0) (st.Sig 0) (st.e 0) (ex.β₃ / 3) ex.Δ))
  splitUp_pos := fun _ _ _ _ _ => by simp only [lt_min_iff, posOr_pos, and_self]
  β₁Up := fun st ci ex _ _ _ => min (posOr (circleRowThreeEtaOne ci.θ₂ (ex.β₃ / 3)))
    (min (posOr (circleGraphApproximationBetaOneThreshold (st.e 0) (ex.β₃ / 3) ex.Δ))
      (posOr (circlePlaneApproximationBetaOneThreshold (st.Γ 0) (st.Sig 0) (st.e 0) (ex.β₃ / 3) ex.Δ)))
  β₁Up_pos := fun _ _ _ _ _ _ => by simp only [lt_min_iff, posOr_pos, and_self]
  T₀Low := fun _ _ _ _ _ _ _ => 0
  volumeScale := fun _ _ _ _ _ _ _ T₀ => T₀
  T₀_le_volumeScale := fun _ _ _ _ _ _ _ _ => le_rfl
  LmaxLow := fun st ci ex _ _ _ => max (4 * (10 + 2 * (2000000 * ex.Δ) + ex.Δ / 3))
    (max (circleRowThreeSigma ci.θ₂ (ex.β₃ / 3))⁻¹
    (max (circleSmoothingSigma ci.θ₂ (ex.β₃ / 3))⁻¹
    (max (circleGraphApproximationSigma (st.e 0) (ex.β₃ / 3))⁻¹
      (circlePlaneApproximationSigma (st.Γ 0) (st.Sig 0) (st.e 0) (ex.β₃ / 3))⁻¹)))
  tailLow := fun _ _ _ _ _ _ _ => 0
  H := fun m => (m : ℝ)
  H_tendsto := tendsto_natCast_atTop_atTop

private theorem circle_row03_of_below_VAL6 {D : ClosedEarlyData} (hC : ∀ j, gafGraphConst j ≤ D.C j)
    {T : ClosedStaticThresholds D} (hTU : ClosedStrategyBelow T (circleRowsStrategy D))
    (R : ClosedStaticRegister D T) {K : ℕ} {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {δ εr Λz : ℝ} (hεr : εr < R.later.err.co.ε₀)
    (hΛz : 20 * Λz ≤ R.later.split.T₀)
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ R.later.scale.Λ R.β R.later.excl.Δ
      R.later.err.co.qs K R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
      R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
      R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz) :
    circleZeroCoisometricComparison P.toLocalChartAtlasWithZeroShell R.later.circle.θ₂ := by
  have hΔ1 : 1 ≤ R.later.excl.Δ :=
    ((by norm_num : (1 : ℝ) < 100).trans R.later.hundred_lt_Δ).le
  have hβ₃0 := R.later.β₃_pos
  have hβ₃ : R.later.excl.β₃ < 1 / 2 := R.later.β₃_lt.trans_le hTU.threshold_le_threeSplittingExclusionThreshold
  have hΛ0 : 0 ≤ R.later.scale.Λ := R.later.Λ_pos.le
  have hLΛ : 1000000 * R.later.excl.Δ * R.later.scale.Λ < 1 / 100000 := by
    have h := R.later.regScale_L
    unfold closedLongLength at h
    linarith only [h]
  have hT1600 : 1600 * (1000000 * R.later.excl.Δ) ≤ R.later.split.T₀ := by
    have h := (le_max_left _ _).trans R.later.T₀_ge
    unfold closedLongLength at h
    linarith only [h]
  have he40 : R.later.err.co.e₀ < 1 / 40 := R.later.e₀_lt_fortieth
  have hζ0 := R.later.ζ_pos
  have hrange0 := R.stage.stage_zero_range hC
  have hθ₂0 := R.later.θ₂_pos
  have hθ₂1 : R.later.circle.θ₂ < 1 := by
    have h := R.later.θ₂_lt
    have hC0 : 1 ≤ D.C 0 := one_le_tcpGraphConst.trans (hC 0)
    have he0 : R.stage.e 0 < 1 / 100 := hrange0.2.2.2.2.2.2.1
    have hD : 100 ≤ 100 * D.C 0 ^ 2 := by nlinarith only [hC0]
    calc R.later.circle.θ₂ < R.stage.e 0 / (100 * D.C 0 ^ 2) := h
      _ < 1 := by
        rw [div_lt_one (by linarith only [hD])]
        linarith only [he0, hD]
  have hν0 : 0 < R.later.excl.β₃ / 3 := div_pos hβ₃0 three_pos
  have hν1 : R.later.excl.β₃ / 3 < 1 := by linarith only [hβ₃]
  have hν3 : 3 * (R.later.excl.β₃ / 3) ≤ R.β 3 := by
    rw [R.β_three]
    linarith only []
  have hβ3 : R.β 3 < 1 := by
    rw [R.β_three]
    linarith only [hβ₃]
  have hγU := (R.later.γ_lt.trans_le (min_le_right _ _)).trans_le (hTU.circleUp_le _ _ _ _ _)
  simp only [circleRowsStrategy, lt_min_iff] at hγU
  obtain ⟨hγ3, -, -, -, -, -, -⟩ := hγU
  have hβ₂U := (R.later.β₂_lt.trans_le (min_le_left _ _)).trans_le (hTU.β₂Up_le _ _ _)
  simp only [circleRowsStrategy, ClosedCircleParameters.toPrefix, lt_min_iff] at hβ₂U
  obtain ⟨hσ3, hη3, -, -, -, -, -, -⟩ := hβ₂U
  have hζU := R.later.ζ_lt.trans_le (hTU.errorsUp_le _ _ _)
  have hε₀U := (R.later.ε₀_lt.trans_le (min_le_right _ _)).trans_le (hTU.errorsUp_le _ _ _)
  simp only [circleRowsStrategy, lt_min_iff] at hζU hε₀U
  obtain ⟨hζ3, -, -, -, -, -, -⟩ := hζU
  obtain ⟨-, hε₀3, -, -, -, -, -⟩ := hε₀U
  have hβ₁U := (R.later.β₁_lt.trans_le (min_le_left _ _)).trans_le (hTU.β₁Up_le _ _ _ _ _ _)
  simp only [circleRowsStrategy, lt_min_iff] at hβ₁U
  obtain ⟨h1η3, -, -⟩ := hβ₁U
  have hLU := (hTU.LmaxLow_ge _ _ _ _ _ _).trans_lt ((le_max_right _ _).trans_lt R.later.Lmax_gt)
  simp only [circleRowsStrategy, max_lt_iff] at hLU
  obtain ⟨-, hLσ3, -, -, -⟩ := hLU
  have hp : ∀ {x y : ℝ}, 0 < y → x < posOr y → x < y := fun hy h =>
    h.trans_eq (posOr_eq hy)
  have hc : 0 < R.later.circle.θ₂ ∧ R.later.circle.θ₂ < 1 ∧ 0 < R.later.excl.β₃ / 3 ∧
      R.later.excl.β₃ / 3 < 1 := ⟨hθ₂0, hθ₂1, hν0, hν1⟩
  obtain ⟨sσ, -, s2⟩ :=
    Classical.choose_spec (circle_zero_row_out hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
  have s3 := Classical.choose_spec s2
  have s4 := Classical.choose_spec s3.2
  have s5 := Classical.choose_spec s4.2
  have hσ : 3 * R.later.excl.β₂ <
      Classical.choose (circle_zero_row_out hc.1 hc.2.1 hc.2.2.1 hc.2.2.2) :=
    lt_of_lt_posOr_dite hc sσ ((lt_div_iff₀' three_pos).mp hσ3)
  have hθ2 : 0 < R.later.circle.θ₂ ^ 2 / 1000 :=
    div_pos (sq_pos_of_pos hθ₂0) (by norm_num)
  exact s5.2 P.toLocalChartAtlasWithZeroShell hΛ0 hΔ1 hLΛ he40 hT1600 hν3 hβ3 (R.β_two ▸ hσ.le)
    (R.β_two ▸ (lt_of_lt_posOr_dite hc s3.1 hη3).le)
    (lt_of_lt_posOr_dite hc s4.1 hγ3).le
    (R.β_one.trans_le (lt_of_lt_posOr_dite hc s5.1 h1η3).le) hζ0
    (hp hθ2 hζ3).le (hεr.trans (hp (div_pos hθ₂0 (by norm_num)) hε₀3)).le hΛz
    (inv_le_of_dite_le hc hLσ3.le)

private theorem circle_row04_of_below_VAL6 {D : ClosedEarlyData} (hC : ∀ j, gafGraphConst j ≤ D.C j)
    {T : ClosedStaticThresholds D} (hTU : ClosedStrategyBelow T (circleRowsStrategy D))
    (R : ClosedStaticRegister D T) {K : ℕ} {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {δ εr Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ R.later.scale.Λ R.β R.later.excl.Δ
      R.later.err.co.qs K R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
      R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
      R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz) :
    circleEdgeSmoothingDichotomy P.toLocalChartAtlas R.later.circle.θ₂ := by
  have hΔ12 : 1200 ≤ R.later.excl.Δ := R.later.twelve_hundred_le_Δ
  have hβ₃0 := R.later.β₃_pos
  have hβ₃ : R.later.excl.β₃ < 1 / 2 := R.later.β₃_lt.trans_le hTU.threshold_le_threeSplittingExclusionThreshold
  have hΛ0 : 0 ≤ R.later.scale.Λ := R.later.Λ_pos.le
  have hLΛ : 1000000 * R.later.excl.Δ * R.later.scale.Λ < 1 / 100000 := by
    have h := R.later.regScale_L
    unfold closedLongLength at h
    linarith only [h]
  have hT1600 : 1600 * (1000000 * R.later.excl.Δ) ≤ R.later.split.T₀ := by
    have h := (le_max_left _ _).trans R.later.T₀_ge
    unfold closedLongLength at h
    linarith only [h]
  have he40 : R.later.err.co.e₀ < 1 / 40 := R.later.e₀_lt_fortieth
  have hμ : R.later.err.bd.μ ≤ 1 / 100 := (R.later.μ_lt_hundred_millionth.trans (by norm_num)).le
  have hτ : R.later.err.bd.τ ≤ 1 / 100 := (R.later.τ_lt_hundred_millionth.trans (by norm_num)).le
  have hqe0 := R.later.qe_pos
  have hε0 := R.later.ε_pos
  have hγc0 := R.later.γc_pos
  have hrange0 := R.stage.stage_zero_range hC
  have hθ₂0 := R.later.θ₂_pos
  have hθ₂1 : R.later.circle.θ₂ < 1 := by
    have h := R.later.θ₂_lt
    have hC0 : 1 ≤ D.C 0 := one_le_tcpGraphConst.trans (hC 0)
    have he0 : R.stage.e 0 < 1 / 100 := hrange0.2.2.2.2.2.2.1
    have hD : 100 ≤ 100 * D.C 0 ^ 2 := by nlinarith only [hC0]
    calc R.later.circle.θ₂ < R.stage.e 0 / (100 * D.C 0 ^ 2) := h
      _ < 1 := by
        rw [div_lt_one (by linarith only [hD])]
        linarith only [he0, hD]
  have hν0 : 0 < R.later.excl.β₃ / 3 := div_pos hβ₃0 three_pos
  have hν1 : R.later.excl.β₃ / 3 < 1 := by linarith only [hβ₃]
  have hν3 : 3 * (R.later.excl.β₃ / 3) ≤ R.β 3 := by
    rw [R.β_three]
    linarith only []
  have hβ3 : R.β 3 < 1 := by
    rw [R.β_three]
    linarith only [hβ₃]
  have hγU := (R.later.γ_lt.trans_le (min_le_right _ _)).trans_le (hTU.circleUp_le _ _ _ _ _)
  have hγcU := R.later.γc_lt.trans_le (hTU.circleUp_le _ _ _ _ _)
  have hβcU := R.later.βc_lt_circleUp.trans_le (hTU.circleUp_le _ _ _ _ _)
  simp only [circleRowsStrategy, lt_min_iff] at hγU hγcU hβcU
  obtain ⟨-, hγ4, -, -, -, -, -⟩ := hγU
  obtain ⟨-, hγc4, -, -, -, -, -⟩ := hγcU
  obtain ⟨-, -, hβc4, -, -, -, -⟩ := hβcU
  have hβ₂U := (R.later.β₂_lt.trans_le (min_le_left _ _)).trans_le (hTU.β₂Up_le _ _ _)
  simp only [circleRowsStrategy, ClosedCircleParameters.toPrefix, lt_min_iff] at hβ₂U
  obtain ⟨-, -, hσ4, hη4, -, -, -, -⟩ := hβ₂U
  have hεU := R.later.ε_lt.trans_le (hTU.errorsUp_le _ _ _)
  simp only [circleRowsStrategy, lt_min_iff] at hεU
  obtain ⟨-, -, -, -, -, -, hε1⟩ := hεU
  have hLU := (hTU.LmaxLow_ge _ _ _ _ _ _).trans_lt ((le_max_right _ _).trans_lt R.later.Lmax_gt)
  simp only [circleRowsStrategy, max_lt_iff] at hLU
  obtain ⟨hL4, -, hLσ4, -, -⟩ := hLU
  have hc : 0 < R.later.circle.θ₂ ∧ R.later.circle.θ₂ < 1 ∧ 0 < R.later.excl.β₃ / 3 ∧
      R.later.excl.β₃ / 3 < 1 := ⟨hθ₂0, hθ₂1, hν0, hν1⟩
  obtain ⟨sσ, -, s2⟩ := Classical.choose_spec (circle_height_row_out hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
  have s3 := Classical.choose_spec s2
  have s4 := Classical.choose_spec s3.2
  have s5 := Classical.choose_spec s4.2
  have hσ : 3 * R.later.excl.β₂ <
      Classical.choose (circle_height_row_out hc.1 hc.2.1 hc.2.2.1 hc.2.2.2) :=
    lt_of_lt_posOr_dite hc sσ ((lt_div_iff₀' three_pos).mp hσ4)
  exact s5.2 P.toLocalChartAtlas hΛ0 hΔ12 hμ hτ hLΛ hL4.le he40 hT1600 hε0.le hε1.le hqe0.le
    R.later.qe_lt_one.le hν3 hβ3 (R.β_two ▸ hσ.le)
    (R.β_two ▸ (lt_of_lt_posOr_dite hc s3.1 hη4).le)
    (lt_of_lt_posOr_dite hc s4.1 hγ4).le hγc0 (lt_of_lt_posOr_dite hc s4.1 hγc4).le
    (lt_of_lt_posOr_dite hc s5.1 hβc4).le (inv_le_of_dite_le hc hLσ4.le)

private theorem circle_row05_of_below_VAL6 {D : ClosedEarlyData} (hC : ∀ j, gafGraphConst j ≤ D.C j)
    {T : ClosedStaticThresholds D} (hTU : ClosedStrategyBelow T (circleRowsStrategy D))
    (R : ClosedStaticRegister D T) {K : ℕ} {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {δ εr Λz : ℝ} (hεr : εr < R.later.err.co.ε₀)
    (hΛz : 20 * Λz ≤ R.later.split.T₀)
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ R.later.scale.Λ R.β R.later.excl.Δ
      R.later.err.co.qs K R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
      R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
      R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz) :
    circleGraphApproximation P (R.stage.e 0) := by
  have hΔ0 : 0 < R.later.excl.Δ := R.later.Δ_pos
  have hΔ12 : 1200 ≤ R.later.excl.Δ := R.later.twelve_hundred_le_Δ
  have hβ₃0 := R.later.β₃_pos
  have hβ₃ : R.later.excl.β₃ < 1 / 2 := R.later.β₃_lt.trans_le hTU.threshold_le_threeSplittingExclusionThreshold
  have hΛ0 : 0 ≤ R.later.scale.Λ := R.later.Λ_pos.le
  have hLΛ : 1000000 * R.later.excl.Δ * R.later.scale.Λ < 1 / 100000 := by
    have h := R.later.regScale_L
    unfold closedLongLength at h
    linarith only [h]
  have hT1600 : 1600 * (1000000 * R.later.excl.Δ) ≤ R.later.split.T₀ := by
    have h := (le_max_left _ _).trans R.later.T₀_ge
    unfold closedLongLength at h
    linarith only [h]
  have he40 : R.later.err.co.e₀ < 1 / 40 := R.later.e₀_lt_fortieth
  have hμ : R.later.err.bd.μ ≤ 1 / 100 := (R.later.μ_lt_hundred_millionth.trans (by norm_num)).le
  have hτ : R.later.err.bd.τ ≤ 1 / 100 := (R.later.τ_lt_hundred_millionth.trans (by norm_num)).le
  have hσs0 := R.later.qs_pos
  have hζ0 := R.later.ζ_pos
  have hqe0 := R.later.qe_pos
  have hε0 := R.later.ε_pos
  have hγc0 := R.later.γc_pos
  have hrange0 := R.stage.stage_zero_range hC
  have hν0 : 0 < R.later.excl.β₃ / 3 := div_pos hβ₃0 three_pos
  have hν1 : R.later.excl.β₃ / 3 < 1 := by linarith only [hβ₃]
  have hν3 : 3 * (R.later.excl.β₃ / 3) ≤ R.β 3 := by
    rw [R.β_three]
    linarith only []
  have hβ3 : R.β 3 < 1 := by
    rw [R.β_three]
    linarith only [hβ₃]
  have hscale := R.tcp_scale_budget hC
  have hγU := (R.later.γ_lt.trans_le (min_le_right _ _)).trans_le (hTU.circleUp_le _ _ _ _ _)
  have hγcU := R.later.γc_lt.trans_le (hTU.circleUp_le _ _ _ _ _)
  have hβcU := R.later.βc_lt_circleUp.trans_le (hTU.circleUp_le _ _ _ _ _)
  simp only [circleRowsStrategy, lt_min_iff] at hγU hγcU hβcU
  obtain ⟨-, -, -, hγ5, -, -, -⟩ := hγU
  obtain ⟨-, -, -, hγc5, -, -, -⟩ := hγcU
  obtain ⟨-, -, -, -, hβc5, -, -⟩ := hβcU
  have hβ₂U := (R.later.β₂_lt.trans_le (min_le_left _ _)).trans_le (hTU.β₂Up_le _ _ _)
  simp only [circleRowsStrategy, ClosedCircleParameters.toPrefix, lt_min_iff] at hβ₂U
  obtain ⟨-, -, -, -, hσ5, hη5, -, -⟩ := hβ₂U
  have hζU := R.later.ζ_lt.trans_le (hTU.errorsUp_le _ _ _)
  have hqsU := (R.later.qs_lt.trans_le (min_le_right _ _)).trans_le (hTU.errorsUp_le _ _ _)
  have hqeU := (R.later.qe_lt.trans_le (min_le_right _ _)).trans_le (hTU.errorsUp_le _ _ _)
  have hveU := (R.later.ve_lt.trans_le (min_le_right _ _)).trans_le (hTU.errorsUp_le _ _ _)
  have hε₀U := (R.later.ε₀_lt.trans_le (min_le_right _ _)).trans_le (hTU.errorsUp_le _ _ _)
  have hεU := R.later.ε_lt.trans_le (hTU.errorsUp_le _ _ _)
  simp only [circleRowsStrategy, lt_min_iff] at hζU hqsU hqeU hveU hε₀U hεU
  obtain ⟨-, -, hζ5, -, -, -, -⟩ := hζU
  obtain ⟨-, -, hqs5, -, -, -, -⟩ := hqsU
  obtain ⟨-, -, hqe5, -, -, -, -⟩ := hqeU
  obtain ⟨-, -, -, hve5, -, -, -⟩ := hveU
  obtain ⟨-, -, -, hε₀5, -, -, -⟩ := hε₀U
  obtain ⟨-, -, -, -, -, -, hε1⟩ := hεU
  have hμU := (R.later.μ_lt.trans_le (min_le_right _ _)).trans_le (hTU.sectionUp_le _ _ _ _)
  simp only [circleRowsStrategy, lt_min_iff] at hμU
  obtain ⟨hμ5, -⟩ := hμU
  have hbU := (R.later.b_lt.trans_le (min_le_left _ _)).trans_le (hTU.splitUp_le _ _ _ _ _)
  simp only [circleRowsStrategy, lt_min_iff] at hbU
  obtain ⟨hb5, -⟩ := hbU
  have hβ₁U := (R.later.β₁_lt.trans_le (min_le_left _ _)).trans_le (hTU.β₁Up_le _ _ _ _ _ _)
  simp only [circleRowsStrategy, lt_min_iff] at hβ₁U
  obtain ⟨-, h1η5, -⟩ := hβ₁U
  have hLU := (hTU.LmaxLow_ge _ _ _ _ _ _).trans_lt ((le_max_right _ _).trans_lt R.later.Lmax_gt)
  simp only [circleRowsStrategy, max_lt_iff] at hLU
  obtain ⟨hL4, -, -, hLσ5, -⟩ := hLU
  have hp : ∀ {x y : ℝ}, 0 < y → x < posOr y → x < y := fun hy h =>
    h.trans_eq (posOr_eq hy)
  have hc : 0 < R.stage.e 0 ∧ R.stage.e 0 < 1 / 100 ∧ 0 < R.later.excl.β₃ / 3 ∧
      R.later.excl.β₃ / 3 < 1 := ⟨hrange0.2.2.2.2.2.1, hrange0.2.2.2.2.2.2.1, hν0, hν1⟩
  have A := Classical.choose_spec (exists_circle_graph_approximation hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
  have B := Classical.choose_spec A.2.2
  have C := Classical.choose_spec B
  have E4 := Classical.choose_spec C
  obtain ⟨sη, sγ, sηc, sθ, -, s7⟩ := Classical.choose_spec E4
  have hc1 : 0 < R.stage.e 0 ∧ R.stage.e 0 < 1 / 100 ∧ 0 < R.later.excl.β₃ / 3 ∧
      R.later.excl.β₃ / 3 < 1 ∧ 1200 ≤ R.later.excl.Δ := ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hΔ12⟩
  have F := Classical.choose_spec (s7 _ hΔ12)
  have e : circleGraphApproximationTheta (R.stage.e 0) (R.later.excl.β₃ / 3) = Classical.choose E4 :=
    dite_eq_left hc
  rw [e] at hζ5 hqs5 hqe5 hve5 hε₀5 hμ5
  have hσ : 3 * R.later.excl.β₂ <
      Classical.choose (exists_circle_graph_approximation hc.1 hc.2.1 hc.2.2.1 hc.2.2.2) :=
    lt_of_lt_posOr_dite hc A.1 ((lt_div_iff₀' three_pos).mp hσ5)
  have hθ2 : 0 < Classical.choose E4 ^ 2 / 1000 :=
    div_pos (sq_pos_of_pos sθ) (by norm_num)
  have hθ1 : 0 < Classical.choose E4 / 100 := div_pos sθ (by norm_num)
  exact F.2 P hΛ0 hμ hτ hLΛ hL4.le he40 hT1600 hε0.le hε1.le hqe0.le (hp hθ2 hqe5).le
    ((lt_div_iff₀ hΔ0).mp (hp (div_pos hθ1 hΔ0) hμ5)).le hν3 hβ3 (R.β_two ▸ hσ.le)
    (R.β_two ▸ (lt_of_lt_posOr_dite hc sη hη5).le)
    (lt_of_lt_posOr_dite hc sγ hγ5).le hγc0 (lt_of_lt_posOr_dite hc sγ hγc5).le
    (lt_of_lt_posOr_dite hc sηc hβc5).le (lt_of_lt_posOr_dite hc1 F.1 hb5).le
    (R.β_one.trans_le (lt_of_lt_posOr_dite hc1 F.1 h1η5).le) hσs0 (hp hθ2 hqs5).le
    (hp hθ1 hve5).le hζ0 (hp hθ2 hζ5).le (hεr.trans (hp hθ1 hε₀5)).le hΛz
    (inv_le_of_dite_le hc hLσ5.le) hscale

private theorem circle_row06_of_below_VAL6 {D : ClosedEarlyData} (hC : ∀ j, gafGraphConst j ≤ D.C j)
    {T : ClosedStaticThresholds D} (hTU : ClosedStrategyBelow T (circleRowsStrategy D))
    (R : ClosedStaticRegister D T) {K : ℕ} {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {δ εr Λz : ℝ} (hεr : εr < R.later.err.co.ε₀)
    (hΛz : 20 * Λz ≤ R.later.split.T₀)
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ R.later.scale.Λ R.β R.later.excl.Δ
      R.later.err.co.qs K R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
      R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
      R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz) :
    circlePlaneApproximation P (R.stage.Γ 0) (R.stage.Sig 0) (R.stage.e 0) := by
  have hΔ0 : 0 < R.later.excl.Δ := R.later.Δ_pos
  have hΔ12 : 1200 ≤ R.later.excl.Δ := R.later.twelve_hundred_le_Δ
  have hβ₃0 := R.later.β₃_pos
  have hβ₃ : R.later.excl.β₃ < 1 / 2 := R.later.β₃_lt.trans_le hTU.threshold_le_threeSplittingExclusionThreshold
  have hΛ0 : 0 ≤ R.later.scale.Λ := R.later.Λ_pos.le
  have hLΛ : 1000000 * R.later.excl.Δ * R.later.scale.Λ < 1 / 100000 := by
    have h := R.later.regScale_L
    unfold closedLongLength at h
    linarith only [h]
  have hT1600 : 1600 * (1000000 * R.later.excl.Δ) ≤ R.later.split.T₀ := by
    have h := (le_max_left _ _).trans R.later.T₀_ge
    unfold closedLongLength at h
    linarith only [h]
  have he40 : R.later.err.co.e₀ < 1 / 40 := R.later.e₀_lt_fortieth
  have hμ : R.later.err.bd.μ ≤ 1 / 100 := (R.later.μ_lt_hundred_millionth.trans (by norm_num)).le
  have hτ : R.later.err.bd.τ ≤ 1 / 100 := (R.later.τ_lt_hundred_millionth.trans (by norm_num)).le
  have hσs0 := R.later.qs_pos
  have hζ0 := R.later.ζ_pos
  have hqe0 := R.later.qe_pos
  have hε0 := R.later.ε_pos
  have hγc0 := R.later.γc_pos
  have hrange0 := R.stage.stage_zero_range hC
  have hν0 : 0 < R.later.excl.β₃ / 3 := div_pos hβ₃0 three_pos
  have hν1 : R.later.excl.β₃ / 3 < 1 := by linarith only [hβ₃]
  have hν3 : 3 * (R.later.excl.β₃ / 3) ≤ R.β 3 := by
    rw [R.β_three]
    linarith only []
  have hβ3 : R.β 3 < 1 := by
    rw [R.β_three]
    linarith only [hβ₃]
  have hscale := R.tcp_scale_budget hC
  have hγU := (R.later.γ_lt.trans_le (min_le_right _ _)).trans_le (hTU.circleUp_le _ _ _ _ _)
  have hγcU := R.later.γc_lt.trans_le (hTU.circleUp_le _ _ _ _ _)
  have hβcU := R.later.βc_lt_circleUp.trans_le (hTU.circleUp_le _ _ _ _ _)
  simp only [circleRowsStrategy, lt_min_iff] at hγU hγcU hβcU
  obtain ⟨-, -, -, -, -, hγ6, -⟩ := hγU
  obtain ⟨-, -, -, -, -, hγc6, -⟩ := hγcU
  obtain ⟨-, -, -, -, -, -, hβc6⟩ := hβcU
  have hβ₂U := (R.later.β₂_lt.trans_le (min_le_left _ _)).trans_le (hTU.β₂Up_le _ _ _)
  simp only [circleRowsStrategy, ClosedCircleParameters.toPrefix, lt_min_iff] at hβ₂U
  obtain ⟨-, -, -, -, -, -, hσ6, hη6⟩ := hβ₂U
  have hζU := R.later.ζ_lt.trans_le (hTU.errorsUp_le _ _ _)
  have hqsU := (R.later.qs_lt.trans_le (min_le_right _ _)).trans_le (hTU.errorsUp_le _ _ _)
  have hqeU := (R.later.qe_lt.trans_le (min_le_right _ _)).trans_le (hTU.errorsUp_le _ _ _)
  have hveU := (R.later.ve_lt.trans_le (min_le_right _ _)).trans_le (hTU.errorsUp_le _ _ _)
  have hε₀U := (R.later.ε₀_lt.trans_le (min_le_right _ _)).trans_le (hTU.errorsUp_le _ _ _)
  have hεU := R.later.ε_lt.trans_le (hTU.errorsUp_le _ _ _)
  simp only [circleRowsStrategy, lt_min_iff] at hζU hqsU hqeU hveU hε₀U hεU
  obtain ⟨-, -, -, -, hζ6, -, -⟩ := hζU
  obtain ⟨-, -, -, -, hqs6, -, -⟩ := hqsU
  obtain ⟨-, -, -, -, hqe6, -, -⟩ := hqeU
  obtain ⟨-, -, -, -, -, hve6, -⟩ := hveU
  obtain ⟨-, -, -, -, -, hε₀6, -⟩ := hε₀U
  obtain ⟨-, -, -, -, -, -, hε1⟩ := hεU
  have hμU := (R.later.μ_lt.trans_le (min_le_right _ _)).trans_le (hTU.sectionUp_le _ _ _ _)
  simp only [circleRowsStrategy, lt_min_iff] at hμU
  obtain ⟨-, hμ6⟩ := hμU
  have hbU := (R.later.b_lt.trans_le (min_le_left _ _)).trans_le (hTU.splitUp_le _ _ _ _ _)
  simp only [circleRowsStrategy, lt_min_iff] at hbU
  obtain ⟨-, hb6⟩ := hbU
  have hβ₁U := (R.later.β₁_lt.trans_le (min_le_left _ _)).trans_le (hTU.β₁Up_le _ _ _ _ _ _)
  simp only [circleRowsStrategy, lt_min_iff] at hβ₁U
  obtain ⟨-, -, h1η6⟩ := hβ₁U
  have hLU := (hTU.LmaxLow_ge _ _ _ _ _ _).trans_lt ((le_max_right _ _).trans_lt R.later.Lmax_gt)
  simp only [circleRowsStrategy, max_lt_iff] at hLU
  obtain ⟨hL4, -, -, -, hLσ6⟩ := hLU
  have hp : ∀ {x y : ℝ}, 0 < y → x < posOr y → x < y := fun hy h =>
    h.trans_eq (posOr_eq hy)
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hrange0
  have hc : 0 < R.stage.Γ 0 ∧ R.stage.Γ 0 < 1 ∧ 0 < R.stage.Sig 0 ∧
      R.stage.Sig 0 < R.stage.Γ 0 / 200 ∧
      R.stage.Sig 0 < R.stage.Γ 0 ^ 3 / (100 * tcpGraphConst) ∧ 0 < R.stage.e 0 ∧
      R.stage.e 0 < 1 / 100 ∧ R.stage.e 0 < R.stage.Γ 0 * R.stage.Sig 0 / 100 ∧
      0 < R.later.excl.β₃ / 3 ∧ R.later.excl.β₃ / 3 < 1 :=
    ⟨r1, r2, r3, r4, r5, r6, r7, r8, hν0, hν1⟩
  have hrow := exists_circle_plane_approximation hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
    hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.1
    hc.2.2.2.2.2.2.2.2.2
  have A := Classical.choose_spec hrow
  have B := Classical.choose_spec A.2.2
  have C := Classical.choose_spec B
  have E4 := Classical.choose_spec C
  obtain ⟨sη, sγ, sηc, sθ, -, s7⟩ := Classical.choose_spec E4
  have hc1 : 0 < R.stage.Γ 0 ∧ R.stage.Γ 0 < 1 ∧ 0 < R.stage.Sig 0 ∧
      R.stage.Sig 0 < R.stage.Γ 0 / 200 ∧
      R.stage.Sig 0 < R.stage.Γ 0 ^ 3 / (100 * tcpGraphConst) ∧ 0 < R.stage.e 0 ∧
      R.stage.e 0 < 1 / 100 ∧ R.stage.e 0 < R.stage.Γ 0 * R.stage.Sig 0 / 100 ∧
      0 < R.later.excl.β₃ / 3 ∧ R.later.excl.β₃ / 3 < 1 ∧ 1200 ≤ R.later.excl.Δ :=
    ⟨r1, r2, r3, r4, r5, r6, r7, r8, hν0, hν1, hΔ12⟩
  have F := Classical.choose_spec (s7 _ hΔ12)
  have e : circlePlaneApproximationTheta (R.stage.Γ 0) (R.stage.Sig 0) (R.stage.e 0) (R.later.excl.β₃ / 3) =
      Classical.choose E4 := dite_eq_left hc
  rw [e] at hζ6 hqs6 hqe6 hve6 hε₀6 hμ6
  have hσ : 3 * R.later.excl.β₂ < Classical.choose hrow :=
    lt_of_lt_posOr_dite hc A.1 ((lt_div_iff₀' three_pos).mp hσ6)
  have hθ2 : 0 < Classical.choose E4 ^ 2 / 1000 :=
    div_pos (sq_pos_of_pos sθ) (by norm_num)
  have hθ1 : 0 < Classical.choose E4 / 100 := div_pos sθ (by norm_num)
  exact F.2 P hΛ0 hμ hτ hLΛ hL4.le he40 hT1600 hε0.le hε1.le hqe0.le (hp hθ2 hqe6).le
    ((lt_div_iff₀ hΔ0).mp (hp (div_pos hθ1 hΔ0) hμ6)).le hν3 hβ3 (R.β_two ▸ hσ.le)
    (R.β_two ▸ (lt_of_lt_posOr_dite hc sη hη6).le)
    (lt_of_lt_posOr_dite hc sγ hγ6).le hγc0 (lt_of_lt_posOr_dite hc sγ hγc6).le
    (lt_of_lt_posOr_dite hc sηc hβc6).le (lt_of_lt_posOr_dite hc1 F.1 hb6).le
    (R.β_one.trans_le (lt_of_lt_posOr_dite hc1 F.1 h1η6).le) hσs0 (hp hθ2 hqs6).le
    (hp hθ1 hve6).le hζ0 (hp hθ2 hζ6).le (hεr.trans (hp hθ1 hε₀6)).le hΛz
    (inv_le_of_dite_le hc hLσ6.le) hscale

theorem circleRowOuts_of_below {D : ClosedEarlyData} (hC : ∀ j, gafGraphConst j ≤ D.C j)
    {T : ClosedStaticThresholds D} (hTU : ClosedStrategyBelow T (circleRowsStrategy D))
    (R : ClosedStaticRegister D T) {K : ℕ} {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {δ εr Λz : ℝ} (hεr : εr < R.later.err.co.ε₀)
    (hΛz : 20 * Λz ≤ R.later.split.T₀)
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ R.later.scale.Λ R.β R.later.excl.Δ
      R.later.err.co.qs K R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
      R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
      R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz) :
    circleZeroCoisometricComparison P.toLocalChartAtlasWithZeroShell R.later.circle.θ₂ ∧
    circleEdgeSmoothingDichotomy P.toLocalChartAtlas R.later.circle.θ₂ ∧
    circleGraphApproximation P (R.stage.e 0) ∧
    circlePlaneApproximation P (R.stage.Γ 0) (R.stage.Sig 0) (R.stage.e 0) := by
  exact ⟨circle_row03_of_below_VAL6 hC hTU R hεr hΛz P,
    circle_row04_of_below_VAL6 hC hTU R P,
    circle_row05_of_below_VAL6 hC hTU R hεr hΛz P,
    circle_row06_of_below_VAL6 hC hTU R hεr hΛz P⟩

def scaleStrategy (D : ClosedEarlyData) : ClosedStaticThresholds D where
  Nb := fun _ => 0
  Nb_nonneg := fun _ => le_rfl
  cw := fun _ => 0
  cw_nonneg := fun _ => le_rfl
  threeSplittingExclusionBound := 1
  threeSplittingExclusionBound_pos := one_pos
  circleUp := fun _ _ _ _ _ => 1
  circleUp_pos := fun _ _ _ _ _ => one_pos
  β₂Up := fun _ _ _ => 1
  β₂Up_pos := fun _ _ _ => one_pos
  ΔLow := fun _ ci _ _ => 504000 * (4000 / ci.γc) ^ 2
  errorsUp := fun _ ci _ => posOr (ci.γc / 8000)
  errorsUp_pos := fun _ _ _ => posOr_pos _
  sectionUp := fun _ ci _ _ => posOr ((ci.γc / 4000) ^ 2 / 3780)
  sectionUp_pos := fun _ _ _ _ => posOr_pos _
  coarseBorderBound := fun _ _ _ _ _ => 1
  coarseBorderBound_pos := fun _ _ _ _ _ => one_pos
  endpointUp := fun _ _ _ _ _ _ => 1
  endpointUp_pos := fun _ _ _ _ _ _ => one_pos
  σcolUp := fun _ _ _ _ _ _ _ => 1
  σcolUp_pos := fun _ _ _ _ _ _ _ => one_pos
  I₁ := ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2
  I₁_pos := (by norm_num : (0 : ℝ) < 1 / 3).trans_le one_third_le_integral_sinh_sq
  scaleUp := fun _ ci ex _ => posOr (ci.γc / (1200000 * ex.Δ))
  scaleUp_pos := fun _ _ _ _ => posOr_pos _
  wUp := fun _ _ _ _ _ => 1
  wUp_pos := fun _ _ _ _ _ => one_pos
  splitUp := fun _ _ _ _ _ => 1
  splitUp_pos := fun _ _ _ _ _ => one_pos
  β₁Up := fun _ _ _ _ _ _ => 1
  β₁Up_pos := fun _ _ _ _ _ _ => one_pos
  T₀Low := fun _ _ _ _ _ _ _ => 0
  volumeScale := fun _ _ _ _ _ _ _ T₀ => T₀
  T₀_le_volumeScale := fun _ _ _ _ _ _ _ _ => le_rfl
  LmaxLow := fun _ _ _ _ _ _ => 0
  tailLow := fun _ _ _ _ _ _ _ => 0
  H := fun m => (m : ℝ)
  H_tendsto := tendsto_natCast_atTop_atTop

theorem closedScaleBudget_of_below {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    (hTU : ClosedStrategyBelow T (scaleStrategy D)) (R : ClosedStaticRegister D T) :
    closedScaleBudget R := by
  have hΔ0 : 0 < R.later.excl.Δ := R.later.Δ_pos
  have hγc0 : 0 < R.later.circle.γc := R.later.γc_pos
  have hτ0 : 0 < R.later.err.bd.τ := R.later.τ_pos
  have hεU := R.later.ε_lt.trans_le (hTU.errorsUp_le _ _ _)
  have hε : R.later.err.co.ε < R.later.circle.γc / 8000 :=
    hεU.trans_eq (posOr_eq (by positivity))
  have hroot : 504000 * (4000 / R.later.circle.γc) ^ 2 < R.later.excl.Δ :=
    ((hTU.ΔLow_ge _ _ _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt
      R.later.Δ_gt
  have hΛU := R.later.Λ_lt.trans_le (hTU.scaleUp_le _ _ _ _)
  have hΛ : R.later.scale.Λ < R.later.circle.γc / (1200000 * R.later.excl.Δ) :=
    hΛU.trans_eq (posOr_eq (by positivity))
  have hτU := (R.later.τ_lt.trans_le (min_le_right _ _)).trans_le (hTU.sectionUp_le _ _ _ _)
  have hτ : R.later.err.bd.τ < (R.later.circle.γc / 4000) ^ 2 / 3780 :=
    hτU.trans_eq (posOr_eq (by positivity))
  have hL := R.later.regScale_L
  unfold closedLongLength at hL
  have h2 := R.later.regScale_two
  have h100 := R.later.hundred_mul_Δ_mul_scale_lt
  refine ⟨by linarith only [h2], ?_, (h100.trans (by norm_num)).le,
    c14_staged_budget hγc0 hε hroot hΛ hτ0.le hτ,
    R.later.scale_lt_s'.trans_eq (by norm_num), h100.le⟩
  rw [lt_div_iff₀ (by positivity)]
  linarith only [hL]

def rowsStrategy (D : ClosedEarlyData) : ClosedStaticThresholds D :=
  ((scaleStrategy D).inf (staticPartialRowsStrategy D)).inf (circleRowsStrategy D)

theorem rowOuts_of_below {D : ClosedEarlyData} (hC : ∀ j, gafGraphConst j ≤ D.C j)
    {T : ClosedStaticThresholds D} (hTU : ClosedStrategyBelow T (rowsStrategy D))
    (R : ClosedStaticRegister D T) {K : ℕ} {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {δ εr Λz : ℝ} (hεr : εr < R.later.err.co.ε₀)
    (hΛz : 20 * Λz ≤ R.later.split.T₀)
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ R.later.scale.Λ R.β R.later.excl.Δ
      R.later.err.co.qs K R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
      R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
      R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz) :
    circleCoordDifferentialAlmostIsometry P.toLocalChartAtlas ∧
    circleRawAlignment P.toLocalChartAtlas R.later.circle.E ∧
    circleZeroCoisometricComparison P.toLocalChartAtlasWithZeroShell R.later.circle.θ₂ ∧
    circleEdgeSmoothingDichotomy P.toLocalChartAtlas R.later.circle.θ₂ ∧
    circleGraphApproximation P (R.stage.e 0) ∧
    circlePlaneApproximation P (R.stage.Γ 0) (R.stage.Sig 0) (R.stage.e 0) ∧
    edgeRawSignAlignment P.toLocalChartFamilyE R.later.circle.E ∧
    edgeCoordinateComparison P.toLocalChartAtlasWithSlimValueAndZeroShell R.later.circle.θe ∧
    edgeGraphApproximation P.toLocalChartAtlasWithSlimValueAndZeroShell (R.stage.e 1) ∧
    edgePlaneApproximation P (R.stage.Γ 1) (R.stage.Sig 1) (R.stage.e 1) ∧
    slimComparison P.toLocalChartAtlasWithResidual ∧
    slimRawSignAlignment P.toLocalChartFamilyQ R.later.circle.E ∧
    slimZeroComparison P.toLocalChartAtlasWithSlimValueAndZeroShell R.later.circle.θs
      (R.later.circle.θs ^ 2 / (2 * 10 ^ 6)) ∧
    slimGraphApproximation P.toLocalChartAtlasWithSlimValueAndZeroShell (R.stage.e 2) ∧
    slimPlaneApproximation P (R.stage.Γ 2) (R.stage.Sig 2) (R.stage.e 2) := by
  have h11 : ClosedStrategyBelow T (staticPartialRowsStrategy D) :=
    hTU.transitive ((ClosedStaticThresholds.inf_below_left _ _).transitive
      (ClosedStaticThresholds.inf_below_right _ _))
  have h4 : ClosedStrategyBelow T (circleRowsStrategy D) :=
    hTU.transitive (ClosedStaticThresholds.inf_below_right _ _)
  obtain ⟨t1, t2, e3, e4, e6, e7, s1, s2, s3, s4, s6⟩ :=
    partialRowOuts_of_below hC h11 R hεr hΛz P
  obtain ⟨t3, t4, t5, t6⟩ := circleRowOuts_of_below hC h4 R hεr hΛz P
  exact ⟨t1, t2, t3, t4, t5, t6, e3, e4, e6, e7, s1, s2, s3, s4, s6⟩

theorem closedRowOuts_of_below {K : ℕ} {D : ClosedEarlyData}
    (hC : ∀ j, gafGraphConst j ≤ D.C j) {T : ClosedStaticThresholds D}
    (hTU : ClosedStrategyBelow T (rowsStrategy D)) {R : ClosedStaticRegister D T}
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g}
    {δ εr Λz : ℝ} (F : ClosedFamilyInstanceAtRegister K R M δ εr Λz) (hεr : εr < R.later.err.co.ε₀)
    (hΛz : 20 * Λz ≤ R.later.split.T₀) : closedRowConclusions F := by
  unfold closedRowConclusions
  exact rowOuts_of_below hC hTU R hεr hΛz F.family

end DifferentialGeometry.Geometry.Collapse
