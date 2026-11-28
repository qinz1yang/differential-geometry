module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRowsStrategy
public import DifferentialGeometry.Geometry.Collapse.ClosedFamilyDensity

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

def ClosedStaticThresholds.inf {D : ClosedEarlyData} (U₁ U₂ : ClosedStaticThresholds D) :
    ClosedStaticThresholds D where
  Nb := U₁.Nb
  Nb_nonneg := U₁.Nb_nonneg
  cw := U₁.cw
  cw_nonneg := U₁.cw_nonneg
  threeSplittingExclusionBound := min U₁.threeSplittingExclusionBound U₂.threeSplittingExclusionBound
  threeSplittingExclusionBound_pos := lt_min U₁.threeSplittingExclusionBound_pos U₂.threeSplittingExclusionBound_pos
  circleUp := fun st β₃ θs θe θ₂ => min (U₁.circleUp st β₃ θs θe θ₂) (U₂.circleUp st β₃ θs θe θ₂)
  circleUp_pos := fun st β₃ θs θe θ₂ =>
    lt_min (U₁.circleUp_pos st β₃ θs θe θ₂) (U₂.circleUp_pos st β₃ θs θe θ₂)
  β₂Up := fun st ci β₃ => min (U₁.β₂Up st ci β₃) (U₂.β₂Up st ci β₃)
  β₂Up_pos := fun st ci β₃ => lt_min (U₁.β₂Up_pos st ci β₃) (U₂.β₂Up_pos st ci β₃)
  ΔLow := fun st ci β₃ β₂ => max (U₁.ΔLow st ci β₃ β₂) (U₂.ΔLow st ci β₃ β₂)
  errorsUp := fun st ci ex => min (U₁.errorsUp st ci ex) (U₂.errorsUp st ci ex)
  errorsUp_pos := fun st ci ex => lt_min (U₁.errorsUp_pos st ci ex) (U₂.errorsUp_pos st ci ex)
  sectionUp := fun st ci ex co => min (U₁.sectionUp st ci ex co) (U₂.sectionUp st ci ex co)
  sectionUp_pos := fun st ci ex co =>
    lt_min (U₁.sectionUp_pos st ci ex co) (U₂.sectionUp_pos st ci ex co)
  coarseBorderBound := fun st ci ex co bd => min (U₁.coarseBorderBound st ci ex co bd) (U₂.coarseBorderBound st ci ex co bd)
  coarseBorderBound_pos := fun st ci ex co bd =>
    lt_min (U₁.coarseBorderBound_pos st ci ex co bd) (U₂.coarseBorderBound_pos st ci ex co bd)
  endpointUp := fun st ci ex co bd wk =>
    min (U₁.endpointUp st ci ex co bd wk) (U₂.endpointUp st ci ex co bd wk)
  endpointUp_pos := fun st ci ex co bd wk =>
    lt_min (U₁.endpointUp_pos st ci ex co bd wk) (U₂.endpointUp_pos st ci ex co bd wk)
  σcolUp := fun st ci ex co bd wk s =>
    min (U₁.σcolUp st ci ex co bd wk s) (U₂.σcolUp st ci ex co bd wk s)
  σcolUp_pos := fun st ci ex co bd wk s =>
    lt_min (U₁.σcolUp_pos st ci ex co bd wk s) (U₂.σcolUp_pos st ci ex co bd wk s)
  I₁ := U₁.I₁
  I₁_pos := U₁.I₁_pos
  scaleUp := fun st ci ex er => min (U₁.scaleUp st ci ex er) (U₂.scaleUp st ci ex er)
  scaleUp_pos := fun st ci ex er => lt_min (U₁.scaleUp_pos st ci ex er) (U₂.scaleUp_pos st ci ex er)
  wUp := fun st ci ex er Λ => min (U₁.wUp st ci ex er Λ) (U₂.wUp st ci ex er Λ)
  wUp_pos := fun st ci ex er Λ => lt_min (U₁.wUp_pos st ci ex er Λ) (U₂.wUp_pos st ci ex er Λ)
  splitUp := fun st ci ex er sc => min (U₁.splitUp st ci ex er sc) (U₂.splitUp st ci ex er sc)
  splitUp_pos := fun st ci ex er sc =>
    lt_min (U₁.splitUp_pos st ci ex er sc) (U₂.splitUp_pos st ci ex er sc)
  β₁Up := fun st ci ex er sc b => min (U₁.β₁Up st ci ex er sc b) (U₂.β₁Up st ci ex er sc b)
  β₁Up_pos := fun st ci ex er sc b =>
    lt_min (U₁.β₁Up_pos st ci ex er sc b) (U₂.β₁Up_pos st ci ex er sc b)
  T₀Low := fun st ci ex er sc b β₁ =>
    max (U₁.T₀Low st ci ex er sc b β₁) (U₂.T₀Low st ci ex er sc b β₁)
  volumeScale := U₁.volumeScale
  T₀_le_volumeScale := U₁.T₀_le_volumeScale
  LmaxLow := fun st ci ex er sc sp =>
    max (U₁.LmaxLow st ci ex er sc sp) (U₂.LmaxLow st ci ex er sc sp)
  tailLow := fun st ci ex er sc sp Lmax =>
    max (U₁.tailLow st ci ex er sc sp Lmax) (U₂.tailLow st ci ex er sc sp Lmax)
  H := U₁.H
  H_tendsto := U₁.H_tendsto

structure ClosedStrategyBelow {D : ClosedEarlyData} (T U : ClosedStaticThresholds D) : Prop where
  threshold_le_threeSplittingExclusionThreshold : T.threeSplittingExclusionBound ≤ U.threeSplittingExclusionBound
  circleUp_le : ∀ st β₃ θs θe θ₂, T.circleUp st β₃ θs θe θ₂ ≤ U.circleUp st β₃ θs θe θ₂
  β₂Up_le : ∀ st ci β₃, T.β₂Up st ci β₃ ≤ U.β₂Up st ci β₃
  ΔLow_ge : ∀ st ci β₃ β₂, U.ΔLow st ci β₃ β₂ ≤ T.ΔLow st ci β₃ β₂
  errorsUp_le : ∀ st ci ex, T.errorsUp st ci ex ≤ U.errorsUp st ci ex
  sectionUp_le : ∀ st ci ex co, T.sectionUp st ci ex co ≤ U.sectionUp st ci ex co
  coarseBorderScale_le : ∀ st ci ex co bd, T.coarseBorderBound st ci ex co bd ≤ U.coarseBorderBound st ci ex co bd
  endpointUp_le : ∀ st ci ex co bd wk,
    T.endpointUp st ci ex co bd wk ≤ U.endpointUp st ci ex co bd wk
  σcolUp_le : ∀ st ci ex co bd wk s, T.σcolUp st ci ex co bd wk s ≤ U.σcolUp st ci ex co bd wk s
  scaleUp_le : ∀ st ci ex er, T.scaleUp st ci ex er ≤ U.scaleUp st ci ex er
  wUp_le : ∀ st ci ex er Λ, T.wUp st ci ex er Λ ≤ U.wUp st ci ex er Λ
  splitUp_le : ∀ st ci ex er sc, T.splitUp st ci ex er sc ≤ U.splitUp st ci ex er sc
  β₁Up_le : ∀ st ci ex er sc b, T.β₁Up st ci ex er sc b ≤ U.β₁Up st ci ex er sc b
  T₀Low_ge : ∀ st ci ex er sc b β₁, U.T₀Low st ci ex er sc b β₁ ≤ T.T₀Low st ci ex er sc b β₁
  LmaxLow_ge : ∀ st ci ex er sc sp, U.LmaxLow st ci ex er sc sp ≤ T.LmaxLow st ci ex er sc sp
  tailLow_ge : ∀ st ci ex er sc sp Lmax,
    U.tailLow st ci ex er sc sp Lmax ≤ T.tailLow st ci ex er sc sp Lmax

theorem ClosedStaticStrategyRefines.below {D : ClosedEarlyData} {T U : ClosedStaticThresholds D}
    (h : ClosedStaticStrategyRefines T U) : ClosedStrategyBelow T U where
  threshold_le_threeSplittingExclusionThreshold := h.threshold_le_threeSplittingExclusionThreshold
  circleUp_le := h.circleUp_le
  β₂Up_le := h.β₂Up_le
  ΔLow_ge := h.ΔLow_ge
  errorsUp_le := h.errorsUp_le
  sectionUp_le := h.sectionUp_le
  coarseBorderScale_le := h.coarseBorderBound_le
  endpointUp_le := fun _ _ _ _ _ _ => h.endpointUp_eq ▸ le_rfl
  σcolUp_le := h.σcolUp_le
  scaleUp_le := h.scaleUp_le
  wUp_le := h.wUp_le
  splitUp_le := h.splitUp_le
  β₁Up_le := h.β₁Up_le
  T₀Low_ge := h.T₀Low_ge
  LmaxLow_ge := fun _ _ _ _ _ _ => h.LmaxLow_eq ▸ le_rfl
  tailLow_ge := h.tailLow_ge

theorem ClosedStrategyBelow.transitive {D : ClosedEarlyData} {T U W : ClosedStaticThresholds D}
    (h₁ : ClosedStrategyBelow T U) (h₂ : ClosedStrategyBelow U W) :
    ClosedStrategyBelow T W where
  threshold_le_threeSplittingExclusionThreshold := h₁.threshold_le_threeSplittingExclusionThreshold.trans h₂.threshold_le_threeSplittingExclusionThreshold
  circleUp_le := fun _ _ _ _ _ => (h₁.circleUp_le _ _ _ _ _).trans (h₂.circleUp_le _ _ _ _ _)
  β₂Up_le := fun _ _ _ => (h₁.β₂Up_le _ _ _).trans (h₂.β₂Up_le _ _ _)
  ΔLow_ge := fun _ _ _ _ => (h₂.ΔLow_ge _ _ _ _).trans (h₁.ΔLow_ge _ _ _ _)
  errorsUp_le := fun _ _ _ => (h₁.errorsUp_le _ _ _).trans (h₂.errorsUp_le _ _ _)
  sectionUp_le := fun _ _ _ _ => (h₁.sectionUp_le _ _ _ _).trans (h₂.sectionUp_le _ _ _ _)
  coarseBorderScale_le := fun _ _ _ _ _ => (h₁.coarseBorderScale_le _ _ _ _ _).trans (h₂.coarseBorderScale_le _ _ _ _ _)
  endpointUp_le := fun _ _ _ _ _ _ =>
    (h₁.endpointUp_le _ _ _ _ _ _).trans (h₂.endpointUp_le _ _ _ _ _ _)
  σcolUp_le := fun _ _ _ _ _ _ _ =>
    (h₁.σcolUp_le _ _ _ _ _ _ _).trans (h₂.σcolUp_le _ _ _ _ _ _ _)
  scaleUp_le := fun _ _ _ _ => (h₁.scaleUp_le _ _ _ _).trans (h₂.scaleUp_le _ _ _ _)
  wUp_le := fun _ _ _ _ _ => (h₁.wUp_le _ _ _ _ _).trans (h₂.wUp_le _ _ _ _ _)
  splitUp_le := fun _ _ _ _ _ => (h₁.splitUp_le _ _ _ _ _).trans (h₂.splitUp_le _ _ _ _ _)
  β₁Up_le := fun _ _ _ _ _ _ => (h₁.β₁Up_le _ _ _ _ _ _).trans (h₂.β₁Up_le _ _ _ _ _ _)
  T₀Low_ge := fun _ _ _ _ _ _ _ => (h₂.T₀Low_ge _ _ _ _ _ _ _).trans (h₁.T₀Low_ge _ _ _ _ _ _ _)
  LmaxLow_ge := fun _ _ _ _ _ _ => (h₂.LmaxLow_ge _ _ _ _ _ _).trans (h₁.LmaxLow_ge _ _ _ _ _ _)
  tailLow_ge := fun _ _ _ _ _ _ _ =>
    (h₂.tailLow_ge _ _ _ _ _ _ _).trans (h₁.tailLow_ge _ _ _ _ _ _ _)

theorem ClosedStaticThresholds.inf_below_left {D : ClosedEarlyData}
    (U₁ U₂ : ClosedStaticThresholds D) : ClosedStrategyBelow (U₁.inf U₂) U₁ where
  threshold_le_threeSplittingExclusionThreshold := min_le_left _ _
  circleUp_le := fun _ _ _ _ _ => min_le_left _ _
  β₂Up_le := fun _ _ _ => min_le_left _ _
  ΔLow_ge := fun _ _ _ _ => le_max_left _ _
  errorsUp_le := fun _ _ _ => min_le_left _ _
  sectionUp_le := fun _ _ _ _ => min_le_left _ _
  coarseBorderScale_le := fun _ _ _ _ _ => min_le_left _ _
  endpointUp_le := fun _ _ _ _ _ _ => min_le_left _ _
  σcolUp_le := fun _ _ _ _ _ _ _ => min_le_left _ _
  scaleUp_le := fun _ _ _ _ => min_le_left _ _
  wUp_le := fun _ _ _ _ _ => min_le_left _ _
  splitUp_le := fun _ _ _ _ _ => min_le_left _ _
  β₁Up_le := fun _ _ _ _ _ _ => min_le_left _ _
  T₀Low_ge := fun _ _ _ _ _ _ _ => le_max_left _ _
  LmaxLow_ge := fun _ _ _ _ _ _ => le_max_left _ _
  tailLow_ge := fun _ _ _ _ _ _ _ => le_max_left _ _

theorem ClosedStaticThresholds.inf_below_right {D : ClosedEarlyData}
    (U₁ U₂ : ClosedStaticThresholds D) : ClosedStrategyBelow (U₁.inf U₂) U₂ where
  threshold_le_threeSplittingExclusionThreshold := min_le_right _ _
  circleUp_le := fun _ _ _ _ _ => min_le_right _ _
  β₂Up_le := fun _ _ _ => min_le_right _ _
  ΔLow_ge := fun _ _ _ _ => le_max_right _ _
  errorsUp_le := fun _ _ _ => min_le_right _ _
  sectionUp_le := fun _ _ _ _ => min_le_right _ _
  coarseBorderScale_le := fun _ _ _ _ _ => min_le_right _ _
  endpointUp_le := fun _ _ _ _ _ _ => min_le_right _ _
  σcolUp_le := fun _ _ _ _ _ _ _ => min_le_right _ _
  scaleUp_le := fun _ _ _ _ => min_le_right _ _
  wUp_le := fun _ _ _ _ _ => min_le_right _ _
  splitUp_le := fun _ _ _ _ _ => min_le_right _ _
  β₁Up_le := fun _ _ _ _ _ _ => min_le_right _ _
  T₀Low_ge := fun _ _ _ _ _ _ _ => le_max_right _ _
  LmaxLow_ge := fun _ _ _ _ _ _ => le_max_right _ _
  tailLow_ge := fun _ _ _ _ _ _ _ => le_max_right _ _

def staticPartialRowsStrategy (D : ClosedEarlyData) : ClosedStaticThresholds D where
  Nb := fun _ => 0
  Nb_nonneg := fun _ => le_rfl
  cw := fun _ => 0
  cw_nonneg := fun _ => le_rfl
  threeSplittingExclusionBound := 1 / 2
  threeSplittingExclusionBound_pos := by norm_num
  circleUp := fun _ _ _ _ _ => 1
  circleUp_pos := fun _ _ _ _ _ => one_pos
  β₂Up := fun _ ci β₃ => min (1 / 10000000) (min (posOr (circleRawAlignmentBetaTwoScale ci.E (β₃ / 3)) / 3)
    (posOr (circleRawAlignmentBetaTwoThreshold ci.E (β₃ / 3))))
  β₂Up_pos := fun _ _ _ =>
    lt_min (by norm_num) (lt_min (div_pos (posOr_pos _) (by norm_num)) (posOr_pos _))
  ΔLow := fun _ _ _ _ => 0
  errorsUp := fun st ci ex => min (posOr (ci.θe ^ 2 / 10 ^ 8))
    (min (posOr (1 / (1000 * (1000000 * ex.Δ))))
    (min (posOr (1 / (100 * (1000000 * ex.Δ))))
    (min (posOr (ci.θe / (100 * (1000000 * ex.Δ))))
    (min (posOr (ci.θs ^ 2 / 10 ^ 6))
    (min (posOr (ci.θs / 100))
    (min (posOr (ci.θs / (100 * (1000000 * ex.Δ))))
    (min (posOr (slimGraphApproximationTheta ex.Δ ex.β₂ (st.e 2) ^ 2 / 10 ^ 6))
    (min (posOr (slimGraphApproximationTheta ex.Δ ex.β₂ (st.e 2) / 100))
    (min (posOr (slimGraphApproximationTheta ex.Δ ex.β₂ (st.e 2) / (100 * (1000000 * ex.Δ))))
    (min (posOr (slimPlaneApproximationTheta ex.Δ ex.β₂ (st.Γ 2) (st.Sig 2) (st.e 2) ^ 2 / 10 ^ 6))
    (min (posOr (slimPlaneApproximationTheta ex.Δ ex.β₂ (st.Γ 2) (st.Sig 2) (st.e 2) / 100))
    (min (posOr (slimPlaneApproximationTheta ex.Δ ex.β₂ (st.Γ 2) (st.Sig 2) (st.e 2) /
      (100 * (1000000 * ex.Δ))))
    (min (posOr ((st.e 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8))
    (min (posOr (st.e 1 / (20 * egpGraphConst) / 100))
      (posOr (st.e 1 / (20 * egpGraphConst) / (100 * (1000000 * ex.Δ))))))))))))))))))
  errorsUp_pos := fun _ _ _ => by simp only [lt_min_iff, posOr_pos, and_self]
  sectionUp := fun st ci ex _ => min (posOr (ci.θe / 100 / ex.Δ))
    (posOr (st.e 1 / (20 * egpGraphConst) / 100 / ex.Δ))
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
  splitUp := fun st ci ex _ _ => min (posOr (circleRawAlignmentBetaOneThreshold ci.E (ex.β₃ / 3) ex.Δ))
    (min (posOr (edgeRawSignAlignmentThreshold ex.Δ ex.β₂ ci.E))
    (min (posOr (edgeCoordinateComparisonThreshold ex.Δ ex.β₂ ci.θe))
    (min (posOr (edgeGraphApproximationThreshold ex.Δ ex.β₂ (st.e 1)))
      (posOr (edgeLineFieldApproximationThreshold ex.Δ ex.β₂ (st.Γ 1) (st.Sig 1) (st.e 1))))))
  splitUp_pos := fun _ _ _ _ _ => by simp only [lt_min_iff, posOr_pos, and_self]
  β₁Up := fun st ci ex _ _ _ => min (posOr (circleRawAlignmentBetaOneThreshold ci.E (ex.β₃ / 3) ex.Δ))
    (min (posOr (edgeRawSignAlignmentThreshold ex.Δ ex.β₂ ci.E))
    (min (posOr (edgeCoordinateComparisonThreshold ex.Δ ex.β₂ ci.θe))
    (min (posOr (edgeGraphApproximationThreshold ex.Δ ex.β₂ (st.e 1)))
    (min (posOr (edgeLineFieldApproximationThreshold ex.Δ ex.β₂ (st.Γ 1) (st.Sig 1) (st.e 1)))
    (min (posOr (slimRawAlignmentThreshold ex.Δ ex.β₂ ci.E))
    (min (posOr (slimZeroComparisonThreshold ex.Δ ex.β₂ ci.θs (ci.θs ^ 2 / (2 * 10 ^ 6))))
    (min (posOr (slimGraphApproximationThreshold ex.Δ ex.β₂ (st.e 2)))
      (posOr (slimPlaneApproximationThreshold ex.Δ ex.β₂ (st.Γ 2) (st.Sig 2) (st.e 2))))))))))
  β₁Up_pos := fun _ _ _ _ _ _ => by simp only [lt_min_iff, posOr_pos, and_self]
  T₀Low := fun _ _ _ _ _ _ _ => 0
  volumeScale := fun _ _ _ _ _ _ _ T₀ => T₀
  T₀_le_volumeScale := fun _ _ _ _ _ _ _ _ => le_rfl
  LmaxLow := fun st ci ex _ _ _ => max (4 * (10 + 2 * (2000000 * ex.Δ) + ex.Δ / 3))
    (max (circleRawAlignmentBetaTwoScale ci.E (ex.β₃ / 3))⁻¹
    (max (edgeRawSignAlignmentLmaxLowerBound ex.Δ ex.β₂ ci.E)
    (max (edgeComparisonConstant ex.Δ ex.β₂ ci.θe)
    (max (edgeGraphApproximationLmaxLowerBound ex.Δ ex.β₂ (st.e 1))
    (max (edgeLineFieldApproximationLmaxLowerBound ex.Δ ex.β₂ (st.Γ 1) (st.Sig 1) (st.e 1))
    (max (slimRawAlignmentLmaxLowerBound ex.Δ ex.β₂ ci.E)
    (max (zeroDerivativeComparisonConstant ex.Δ ex.β₂ ci.θs (ci.θs ^ 2 / (2 * 10 ^ 6)))
    (max (slimGraphApproximationLmaxLowerBound ex.Δ ex.β₂ (st.e 2))
      (slimPlaneApproximationLmaxLowerBound ex.Δ ex.β₂ (st.Γ 2) (st.Sig 2) (st.e 2))))))))))
  tailLow := fun _ _ _ _ _ _ _ => 0
  H := fun m => (m : ℝ)
  H_tendsto := tendsto_natCast_atTop_atTop

theorem partialRowOuts_of_below {D : ClosedEarlyData} (hC : ∀ j, gafGraphConst j ≤ D.C j)
    {T : ClosedStaticThresholds D} (hTU : ClosedStrategyBelow T (staticPartialRowsStrategy D))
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
    edgeRawSignAlignment P.toLocalChartFamilyE R.later.circle.E ∧
    edgeCoordinateComparison P.toLocalChartAtlasWithSlimValueAndZeroShell R.later.circle.θe ∧
    edgeGraphApproximation P.toLocalChartAtlasWithSlimValueAndZeroShell (R.stage.e 1) ∧
    edgePlaneApproximation P (R.stage.Γ 1) (R.stage.Sig 1) (R.stage.e 1) ∧
    slimComparison P.toLocalChartAtlasWithResidual ∧
    slimRawSignAlignment P.toLocalChartFamilyQ R.later.circle.E ∧
    slimZeroComparison P.toLocalChartAtlasWithSlimValueAndZeroShell R.later.circle.θs
      (R.later.circle.θs ^ 2 / (2 * 10 ^ 6)) ∧
    slimGraphApproximation P.toLocalChartAtlasWithSlimValueAndZeroShell (R.stage.e 2) ∧
    slimPlaneApproximation P (R.stage.Γ 2) (R.stage.Sig 2) (R.stage.e 2)
    := by
  have hΔ0 : 0 < R.later.excl.Δ := R.later.Δ_pos
  have hΔ1 : 1 ≤ R.later.excl.Δ :=
    ((by norm_num : (1 : ℝ) < 100).trans R.later.hundred_lt_Δ).le
  have hβ₂0 := R.later.β₂_pos
  have hβ₂6 : R.later.excl.β₂ < 1 / 1000000 := R.later.β₂_lt_audit.trans_eq (by norm_num)
  have hβ₂1 : R.later.excl.β₂ < 1 := hβ₂6.trans (by norm_num)
  have hβ₃0 := R.later.β₃_pos
  have hβ₃ : R.later.excl.β₃ < 1 / 2 := R.later.β₃_lt.trans_le hTU.threshold_le_threeSplittingExclusionThreshold
  have hΛ0 : 0 ≤ R.later.scale.Λ := R.later.Λ_pos.le
  have hLΛ : 1000000 * R.later.excl.Δ * R.later.scale.Λ < 1 / 100000 := by
    have h := R.later.regScale_L
    unfold closedLongLength at h
    linarith
  have hT1600 : 1600 * (1000000 * R.later.excl.Δ) ≤ R.later.split.T₀ := by
    have h := (le_max_left _ _).trans R.later.T₀_ge
    unfold closedLongLength at h
    linarith
  have he40 : R.later.err.co.e₀ < 1 / 40 := R.later.e₀_lt_fortieth
  have hμ : R.later.err.bd.μ ≤ 1 / 100 := (R.later.μ_lt_hundred_millionth.trans (by norm_num)).le
  have hτ : R.later.err.bd.τ ≤ 1 / 100 := (R.later.τ_lt_hundred_millionth.trans (by norm_num)).le
  have hs6 : R.later.err.s < 1 / 1000000 := R.later.s_lt_audit.trans_eq (by norm_num)
  have hσs0 := R.later.qs_pos
  have hζ0 := R.later.ζ_pos
  have hE0 := R.later.E_pos
  have hθe0 := R.later.θe_pos
  have hθe1 : R.later.circle.θe < 1 := R.later.θe_lt_hundredth.trans (by norm_num)
  have hθs0 := R.later.θs_pos
  have hrange2 := R.stage.stage_range hC 2
  have hrange1 := R.stage.stage_range hC 1
  have hθs1 : R.later.circle.θs < 1 := by
    have h := R.later.θs_lt
    have hC2 : sgpGraphBound ≤ D.C 2 := hC 2
    have h4 := four_le_sgpGraphBound
    have he2 := hrange2.2.2.2.2.2.2.1
    have hD : 0 < 10 * D.C 2 := by linarith
    calc R.later.circle.θs < R.stage.e 2 / (10 * D.C 2) := h
      _ < 1 := by rw [div_lt_one hD]; linarith
  have hκ : 0 < R.stage.e 1 / (20 * egpGraphConst) :=
    div_pos hrange1.2.2.2.2.2.1 (mul_pos (by norm_num) edgeGraphBound_pos)
  have hβ₂U : R.later.excl.β₂ < (staticPartialRowsStrategy D).β₂Up R.stage R.later.circle.toPrefix
      R.later.excl.β₃ := (R.later.β₂_lt.trans_le (min_le_left _ _)).trans_le (hTU.β₂Up_le _ _ _)
  simp only [staticPartialRowsStrategy, ClosedCircleParameters.toPrefix, lt_min_iff] at hβ₂U
  obtain ⟨hβ₂7, hβ₂σ, hβ₂η⟩ := hβ₂U
  have hζU := R.later.ζ_lt.trans_le (hTU.errorsUp_le _ _ _)
  have hqsU := (R.later.qs_lt.trans_le (min_le_right _ _)).trans_le (hTU.errorsUp_le _ _ _)
  have hqeU := (R.later.qe_lt.trans_le (min_le_right _ _)).trans_le (hTU.errorsUp_le _ _ _)
  have hveU := (R.later.ve_lt.trans_le (min_le_right _ _)).trans_le (hTU.errorsUp_le _ _ _)
  have hε₀U := (R.later.ε₀_lt.trans_le (min_le_right _ _)).trans_le (hTU.errorsUp_le _ _ _)
  have hve := R.later.ve_lt.trans_le (min_le_left _ _)
  simp only [staticPartialRowsStrategy, lt_min_iff] at hζU hqsU hqeU hveU hε₀U
  obtain ⟨hζA1, hζA2, hζA2b, -, hζB1, -, -, hζC1, -, -, hζD1, -, -, hζK1, -, -⟩ := hζU
  obtain ⟨hqsA1, -, -, -, hqsB1, -, -, hqsC1, -, -, hqsD1, -, -, hqsK1, -, -⟩ := hqsU
  obtain ⟨hqeA1, -, -, -, -, -, -, -, -, -, -, -, -, hqeK1, -, -⟩ := hqeU
  obtain ⟨-, -, -, -, -, hveB2, -, -, hveC2, -, -, hveD2, -, -, hveK2, -⟩ := hveU
  obtain ⟨-, -, -, hε₀A3, -, -, hε₀B3, -, -, hε₀C3, -, -, hε₀D3, -, -, hε₀K3⟩ := hε₀U
  have hμU := (R.later.μ_lt.trans_le (min_le_right _ _)).trans_le (hTU.sectionUp_le _ _ _ _)
  simp only [staticPartialRowsStrategy, lt_min_iff] at hμU
  obtain ⟨hμA, hμK⟩ := hμU
  have hbU := (R.later.b_lt.trans_le (min_le_left _ _)).trans_le (hTU.splitUp_le _ _ _ _ _)
  simp only [staticPartialRowsStrategy, lt_min_iff] at hbU
  obtain ⟨hbT2, hbE3, hbE4, hbE6, hbE7⟩ := hbU
  have hβ₁U := (R.later.β₁_lt.trans_le (min_le_left _ _)).trans_le (hTU.β₁Up_le _ _ _ _ _ _)
  simp only [staticPartialRowsStrategy, lt_min_iff] at hβ₁U
  obtain ⟨h1T2, h1E3, h1E4, h1E6, h1E7, h1S2, h1S3, h1S4, h1S6⟩ := hβ₁U
  have hLU := (hTU.LmaxLow_ge _ _ _ _ _ _).trans_lt ((le_max_right _ _).trans_lt R.later.Lmax_gt)
  simp only [staticPartialRowsStrategy, max_lt_iff] at hLU
  obtain ⟨hL4, hLσ, hLE3, hLE4, hLE6, hLE7, hLS2, hLS3, hLS4, hLS6⟩ := hLU
  have hp : ∀ {x y : ℝ}, 0 < y → x < posOr y → x < y := fun hy h =>
    h.trans_eq (posOr_eq hy)
  have hΔL : 0 < 1000000 * R.later.excl.Δ := by positivity
  refine ⟨gram_out P.toLocalChartAtlas R.later.γ_pos.le
    (R.β_two.trans_le hβ₂7.le), ?_, ?_, ?_, ?_, ?_,
    slim_comparison_row_out P.toLocalChartAtlasWithResidual hΛ0 hΔ1 hLΛ he40 hT1600 hσs0.le
      R.later.qs_le_hundredth, ?_, ?_, ?_, ?_⟩
  · have hc : 0 < R.later.circle.E ∧ 0 < R.later.excl.β₃ / 3 ∧ R.later.excl.β₃ / 3 < 1 :=
      ⟨hE0, by positivity, by linarith only [hβ₃]⟩
    obtain ⟨sσ, -, s2⟩ := Classical.choose_spec (circle_row_out hc.1 hc.2.1 hc.2.2)
    have s2' := Classical.choose_spec s2
    have s3 := Classical.choose_spec (s2'.2 _ hΔ1)
    have hc1 : 0 < R.later.circle.E ∧ 0 < R.later.excl.β₃ / 3 ∧ R.later.excl.β₃ / 3 < 1 ∧
        1 ≤ R.later.excl.Δ := ⟨hc.1, hc.2.1, hc.2.2, hΔ1⟩
    have hν3 : 3 * (R.later.excl.β₃ / 3) ≤ R.β 3 := by
      rw [R.β_three]
      linarith only []
    have hβ3 : R.β 3 < 1 := by
      rw [R.β_three]
      linarith only [hβ₃]
    have h3σ : 3 * R.later.excl.β₂ < posOr (circleRawAlignmentBetaTwoScale R.later.circle.E
        (R.later.excl.β₃ / 3)) := (lt_div_iff₀' three_pos).mp hβ₂σ
    have hσ : 3 * R.later.excl.β₂ <
        Classical.choose (circle_row_out hc.1 hc.2.1 hc.2.2) :=
      lt_of_lt_posOr_dite hc sσ h3σ
    have hη : R.later.excl.β₂ < Classical.choose s2 := lt_of_lt_posOr_dite hc s2'.1 hβ₂η
    have hη1 : R.later.split.β₁ < Classical.choose (s2'.2 _ hΔ1) :=
      lt_of_lt_posOr_dite hc1 s3.1 h1T2
    have hb1 : R.later.split.b < Classical.choose (s2'.2 _ hΔ1) :=
      lt_of_lt_posOr_dite hc1 s3.1 hbT2
    have hσL : (Classical.choose (circle_row_out hc.1 hc.2.1 hc.2.2))⁻¹ ≤ R.later.Lmax :=
      inv_le_of_dite_le hc hLσ.le
    exact s3.2 P.toLocalChartAtlas hΛ0 hμ hτ hLΛ hL4.le he40 hT1600 hν3 hβ3
      (R.β_two ▸ hσ.le) (R.β_two ▸ hη.le) (R.β_one.trans_le hη1.le) hb1.le hσL
  · have hc : 1 ≤ R.later.excl.Δ ∧ 0 < R.later.excl.β₂ ∧ R.later.excl.β₂ < 1 / 1000000 ∧
        0 < R.later.circle.E := ⟨hΔ1, hβ₂0, hβ₂6, hE0⟩
    have s := choose₂_spec (row_out hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
    exact s.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      P.toLocalChartFamilyE (lt_of_lt_posOr_dite hc s.2.1 hbE3).le hs6
      (R.β_one.trans_le (lt_of_lt_posOr_dite hc s.2.1 h1E3).le)
      (le_of_dite_le hc hLE3.le) hΛ0 hLΛ hμ hτ
  · have hc : 1 ≤ R.later.excl.Δ ∧ 0 < R.later.excl.β₂ ∧ R.later.excl.β₂ < 1 / 1000000 ∧
        0 < R.later.circle.θe ∧ R.later.circle.θe < 1 := ⟨hΔ1, hβ₂0, hβ₂6, hθe0, hθe1⟩
    have s := choose₂_spec (exists_edge_coordinate_comparison_parameters hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
      hc.2.2.2.2)
    have hA1 : 0 < R.later.circle.θe ^ 2 / 10 ^ 8 := by positivity
    exact s.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      P.toLocalChartAtlasWithSlimValueAndZeroShell (lt_of_lt_posOr_dite hc s.2.1 hbE4).le hs6
      (R.β_one.trans_le (lt_of_lt_posOr_dite hc s.2.1 h1E4).le)
      (le_of_dite_le hc hLE4.le) hΛ0 hLΛ hμ hτ (hp hA1 hqeA1).le
      ((lt_div_iff₀ hΔ0).mp (hp (by positivity) hμA)) hσs0 (hp hA1 hqsA1).le hve he40 hT1600
      hΛz hζ0 (hp hA1 hζA1).le (hp (by positivity) hζA2).le
      (hεr.trans (hp (by positivity) hε₀A3))
  · have hc : 1 ≤ R.later.excl.Δ ∧ 0 < R.later.excl.β₂ ∧ R.later.excl.β₂ < 1 / 1000000 ∧
        0 < R.stage.e 1 ∧ R.stage.e 1 < 1 / 100 :=
      ⟨hΔ1, hβ₂0, hβ₂6, hrange1.2.2.2.2.2.1, hrange1.2.2.2.2.2.2.1⟩
    have s := choose₂_spec (exists_edge_graph_approximation hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2)
    have hK1 : 0 < (R.stage.e 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 := by positivity
    exact s.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      P.toLocalChartAtlasWithSlimValueAndZeroShell (lt_of_lt_posOr_dite hc s.2.1 hbE6).le hs6
      (R.β_one.trans_le (lt_of_lt_posOr_dite hc s.2.1 h1E6).le)
      (le_of_dite_le hc hLE6.le) hΛ0 hLΛ hμ hτ (hp hK1 hqeK1).le
      ((lt_div_iff₀ hΔ0).mp (hp (by positivity) hμK)) hσs0 (hp hK1 hqsK1).le
      (hp (by positivity) hveK2) he40 hT1600 hΛz hζ0 (hp hK1 hζK1).le
      (hp (by positivity) hζA2).le (hεr.trans (hp (by positivity) hε₀K3))
  · have hc : 1 ≤ R.later.excl.Δ ∧ 0 < R.later.excl.β₂ ∧ R.later.excl.β₂ < 1 / 1000000 ∧
        R.stage.Γ 1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < R.stage.Sig 1 ∧
        R.stage.Sig 1 < min (R.stage.Γ 1 / 200) (R.stage.Γ 1 ^ 3 / (100 * egpGraphConst)) ∧
        0 < R.stage.e 1 ∧
        R.stage.e 1 < min (1 / 100) (min (R.stage.Γ 1 * R.stage.Sig 1 / 100)
          (R.stage.Sig 1 / 1000)) := ⟨hΔ1, hβ₂0, hβ₂6, R.stage.range hC⟩
    have s := choose₂_spec (edge_plane_approximation hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
      hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2)
    have hK1 : 0 < (R.stage.e 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 := by positivity
    exact s.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      P (lt_of_lt_posOr_dite hc s.2.1 hbE7).le hs6
      (R.β_one.trans_le (lt_of_lt_posOr_dite hc s.2.1 h1E7).le)
      (le_of_dite_le hc hLE7.le) hΛ0 hLΛ hμ hτ (hp hK1 hqeK1).le
      ((lt_div_iff₀ hΔ0).mp (hp (by positivity) hμK)) hσs0 (hp hK1 hqsK1).le
      (hp (by positivity) hveK2) he40 hT1600 hΛz hζ0 (hp hK1 hζK1).le
      (hp (by positivity) hζA2).le (hεr.trans (hp (by positivity) hε₀K3))
  · have hc : 1 ≤ R.later.excl.Δ ∧ 0 < R.later.excl.β₂ ∧ R.later.excl.β₂ < 1 ∧
        0 < R.later.circle.E := ⟨hΔ1, hβ₂0, hβ₂1, hE0⟩
    have s := choose₂_spec (slim_raw_alignment_row_out hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
    exact s.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      P.toLocalChartFamilyQ R.β_two
      (R.β_one.trans_le (lt_of_lt_posOr_dite hc s.2.1 h1S2).le)
      (le_of_dite_le hc hLS2.le) hΛ0 hLΛ
  · have hθ2 : 0 < R.later.circle.θs ^ 2 := by positivity
    have hc : 1 ≤ R.later.excl.Δ ∧ 0 < R.later.excl.β₂ ∧ R.later.excl.β₂ < 1 ∧
        0 < R.later.circle.θs ∧ R.later.circle.θs < 1 ∧
        0 < R.later.circle.θs ^ 2 / (2 * 10 ^ 6) ∧
        R.later.circle.θs ^ 2 / (2 * 10 ^ 6) < R.later.circle.θs ^ 2 / 10 ^ 6 :=
      ⟨hΔ1, hβ₂0, hβ₂1, hθs0, hθs1, by positivity, by linarith only [hθ2]⟩
    have s := choose₂_spec (zero_row_out hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
      hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2)
    have hB1 : 0 < R.later.circle.θs ^ 2 / 10 ^ 6 := by positivity
    exact s.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      P.toLocalChartAtlasWithSlimValueAndZeroShell R.β_two
      (R.β_one.trans_le (lt_of_lt_posOr_dite hc s.2.1 h1S3).le)
      (le_of_dite_le hc hLS3.le) hΛ0 hLΛ he40 hT1600 hΛz hσs0 (hp hB1 hqsB1)
      (hp (by positivity) hveB2) hζ0 (hp hB1 hζB1) (hp (by positivity) hζA2b)
      (hεr.trans (hp (by positivity) hε₀B3))
  · have hc : 1 ≤ R.later.excl.Δ ∧ 0 < R.later.excl.β₂ ∧ R.later.excl.β₂ < 1 ∧
        0 < R.stage.e 2 ∧ R.stage.e 2 < 1 / 100 :=
      ⟨hΔ1, hβ₂0, hβ₂1, hrange2.2.2.2.2.2.1, hrange2.2.2.2.2.2.2.1⟩
    have s := Classical.choose_spec (exists_slim_graph_approximation hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
      hc.2.2.2.2)
    have s' := choose₂_spec s.2.2
    have e : slimGraphApproximationTheta R.later.excl.Δ R.later.excl.β₂ (R.stage.e 2) =
        Classical.choose (exists_slim_graph_approximation hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2) :=
      dite_eq_left hc
    rw [e] at hqsC1 hveC2 hζC1 hε₀C3
    have hC1 : 0 < Classical.choose (exists_slim_graph_approximation hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
        hc.2.2.2.2) ^ 2 / 10 ^ 6 := by have := s.1; positivity
    exact s'.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      P.toLocalChartAtlasWithSlimValueAndZeroShell R.β_two
      (R.β_one.trans_le (lt_of_lt_posOr_dite hc s'.2.1 h1S4).le)
      (le_of_dite_le hc hLS4.le) hΛ0 hLΛ he40 hT1600 hΛz hσs0 (hp hC1 hqsC1)
      (hp (by have := s.1; positivity) hveC2) hζ0 (hp hC1 hζC1) (hp (by positivity) hζA2b)
      (hεr.trans (hp (by have := s.1; positivity) hε₀C3))
  · have hc : 1 ≤ R.later.excl.Δ ∧ 0 < R.later.excl.β₂ ∧ R.later.excl.β₂ < 1 ∧
        0 < R.stage.Γ 2 ∧ R.stage.Γ 2 < 1 ∧ 0 < R.stage.Sig 2 ∧
        R.stage.Sig 2 < R.stage.Γ 2 / 200 ∧
        R.stage.Sig 2 < R.stage.Γ 2 ^ 3 / (100 * sgpGraphBound) ∧ 0 < R.stage.e 2 ∧
        R.stage.e 2 < 1 / 100 ∧ R.stage.e 2 < R.stage.Γ 2 * R.stage.Sig 2 / 100 :=
      ⟨hΔ1, hβ₂0, hβ₂1, R.stage.stage_two_range hC⟩
    have s := Classical.choose_spec (exists_slim_plane_approximation hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
      hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2)
    have s' := choose₂_spec s.2.2
    have e : slimPlaneApproximationTheta R.later.excl.Δ R.later.excl.β₂ (R.stage.Γ 2) (R.stage.Sig 2)
        (R.stage.e 2) = Classical.choose (exists_slim_plane_approximation hc.1 hc.2.1 hc.2.2.1
          hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1
          hc.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2) :=
      dite_eq_left hc
    rw [e] at hqsD1 hveD2 hζD1 hε₀D3
    have hD1 := s.1
    exact s'.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      P R.β_two
      (R.β_one.trans_le (lt_of_lt_posOr_dite hc s'.2.1 h1S6).le)
      (le_of_dite_le hc hLS6.le) hΛ0 hLΛ he40 hT1600 hΛz hσs0 (hp (by positivity) hqsD1)
      (hp (by positivity) hveD2) hζ0 (hp (by positivity) hζD1) (hp (by positivity) hζA2b)
      (hεr.trans (hp (by positivity) hε₀D3))

end DifferentialGeometry.Geometry.Collapse

section

namespace DifferentialGeometry.Geometry.Collapse

def ClosedStaticThresholds.withFdcCaps {D : ClosedEarlyData} (U : ClosedStaticThresholds D)
    (Lcf η₀f w₀f : ℝ → ℝ → ℝ → ℝ) : ClosedStaticThresholds D :=
  { U with
    sectionUp := fun st ci ex co => min (U.sectionUp st ci ex co)
      (posOr (1 / (10 ^ 4 * ex.Δ)))
    sectionUp_pos := fun st ci ex co => lt_min (U.sectionUp_pos st ci ex co) (posOr_pos _)
    wUp := fun st ci ex er Λ => min (U.wUp st ci ex er Λ) (posOr (w₀f ex.Δ ex.β₂ Λ))
    wUp_pos := fun st ci ex er Λ => lt_min (U.wUp_pos st ci ex er Λ) (posOr_pos _)
    splitUp := fun st ci ex er sc => min (U.splitUp st ci ex er sc)
      (posOr (η₀f ex.Δ ex.β₂ sc.Λ))
    splitUp_pos := fun st ci ex er sc => lt_min (U.splitUp_pos st ci ex er sc) (posOr_pos _)
    β₁Up := fun st ci ex er sc b => min (U.β₁Up st ci ex er sc b)
      (posOr (η₀f ex.Δ ex.β₂ sc.Λ))
    β₁Up_pos := fun st ci ex er sc b => lt_min (U.β₁Up_pos st ci ex er sc b) (posOr_pos _)
    T₀Low := fun st ci ex er sc b β₁ => max (U.T₀Low st ci ex er sc b β₁)
      (Lcf ex.Δ ex.β₂ sc.Λ) }

theorem ClosedStaticThresholds.withFdcCaps_refines {D : ClosedEarlyData}
    (U : ClosedStaticThresholds D) (Lcf η₀f w₀f : ℝ → ℝ → ℝ → ℝ) :
    ClosedStaticStrategyRefines (U.withFdcCaps Lcf η₀f w₀f) U where
  Nb_eq := rfl
  cw_eq := rfl
  I₁_eq := rfl
  LmaxLow_eq := rfl
  endpointUp_eq := rfl
  circleUp_le := fun _ _ _ _ _ => le_rfl
  threshold_le_threeSplittingExclusionThreshold := le_rfl
  β₂Up_le := fun _ _ _ => le_rfl
  ΔLow_ge := fun _ _ _ _ => le_rfl
  errorsUp_le := fun _ _ _ => le_rfl
  sectionUp_le := fun _ _ _ _ => min_le_left _ _
  coarseBorderBound_le := fun _ _ _ _ _ => le_rfl
  σcolUp_le := fun _ _ _ _ _ _ _ => le_rfl
  scaleUp_le := fun _ _ _ _ => le_rfl
  wUp_le := fun _ _ _ _ _ => min_le_left _ _
  splitUp_le := fun _ _ _ _ _ => min_le_left _ _
  β₁Up_le := fun _ _ _ _ _ _ => min_le_left _ _
  T₀Low_ge := fun _ _ _ _ _ _ _ => le_max_left _ _
  tailLow_ge := fun _ _ _ _ _ _ _ => le_rfl

theorem ClosedStaticRegister.fdcCaps {D : ClosedEarlyData} {U T : ClosedStaticThresholds D}
    {Lcf η₀f w₀f : ℝ → ℝ → ℝ → ℝ}
    (h : ClosedStrategyBelow T (U.withFdcCaps Lcf η₀f w₀f)) (R : ClosedStaticRegister D T)
    (hη₀ : 0 < η₀f R.later.excl.Δ R.later.excl.β₂ R.later.scale.Λ)
    (hw₀ : 0 < w₀f R.later.excl.Δ R.later.excl.β₂ R.later.scale.Λ) :
    R.later.err.bd.μ * R.later.excl.Δ < 1 / 10 ^ 4 ∧
      R.later.scale.w < w₀f R.later.excl.Δ R.later.excl.β₂ R.later.scale.Λ ∧
      R.later.split.b < η₀f R.later.excl.Δ R.later.excl.β₂ R.later.scale.Λ ∧
      R.later.split.β₁ < η₀f R.later.excl.Δ R.later.excl.β₂ R.later.scale.Λ ∧
      Lcf R.later.excl.Δ R.later.excl.β₂ R.later.scale.Λ ≤ R.later.split.T₀ := by
  have hΔ := R.later.Δ_pos
  have hsu := h.sectionUp_le R.stage R.later.circle R.later.excl R.later.err.co
  change _ ≤ min _ (posOr _) at hsu
  rw [posOr_eq (div_pos zero_lt_one
    (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 10) 4) hΔ))] at hsu
  have hμ : R.later.err.bd.μ < 1 / (10 ^ 4 * R.later.excl.Δ) :=
    (R.later.μ_lt.trans_le (min_le_right _ _)).trans_le (hsu.trans (min_le_right _ _))
  have hμΔ : R.later.err.bd.μ * R.later.excl.Δ < 1 / 10 ^ 4 :=
    (lt_div_iff₀ hΔ).mp (by simpa only [div_mul_eq_div_div] using hμ)
  have hwu := h.wUp_le R.stage R.later.circle R.later.excl R.later.err R.later.scale.Λ
  change _ ≤ min _ (posOr _) at hwu
  rw [posOr_eq hw₀] at hwu
  have hpu := h.splitUp_le R.stage R.later.circle R.later.excl R.later.err R.later.scale
  change _ ≤ min _ (posOr _) at hpu
  rw [posOr_eq hη₀] at hpu
  have hqu := h.β₁Up_le R.stage R.later.circle R.later.excl R.later.err R.later.scale
    R.later.split.b
  change _ ≤ min _ (posOr _) at hqu
  rw [posOr_eq hη₀] at hqu
  have htu := h.T₀Low_ge R.stage R.later.circle R.later.excl R.later.err R.later.scale
    R.later.split.b R.later.split.β₁
  change max _ _ ≤ _ at htu
  have hT₀ : T.T₀Low R.stage R.later.circle R.later.excl R.later.err R.later.scale
      R.later.split.b R.later.split.β₁ ≤ R.later.split.T₀ := (le_max_right _ _).trans R.later.T₀_ge
  exact ⟨hμΔ, (R.later.w_lt.trans_le (min_le_left _ _)).trans_le (hwu.trans (min_le_right _ _)),
    (R.later.b_lt.trans_le (min_le_left _ _)).trans_le (hpu.trans (min_le_right _ _)),
    (R.later.β₁_lt.trans_le (min_le_left _ _)).trans_le (hqu.trans (min_le_right _ _)),
    ((le_max_right _ _).trans htu).trans hT₀⟩

end DifferentialGeometry.Geometry.Collapse
end
