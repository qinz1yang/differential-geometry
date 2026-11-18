module

public import DifferentialGeometry.Analysis.Asymptotics.ExponentialBounds
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.VolumeLowerEverywhere
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRowsCircle
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyParameterRefinement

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
  T₀_le_lpa02V := fun _ _ _ _ _ _ _ _ => le_rfl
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
