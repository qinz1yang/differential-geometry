module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterPartialRowsStrategy
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

def klRawBufferC {X Y : Type*} {iX : MetricSpace X} {iY : MetricSpace Y}
    {p : X} {q : Y} {β : ℝ} (f : @KleinerLottApprox X Y iX iY p q β) (δ : ℝ) : Prop :=
  (∀ x ∈ ball p 5000, ∀ x' ∈ ball p 5000, |dist (f.toFun x) (f.toFun x') - dist x x'| < δ) ∧
    ∀ y : Y, dist y q < 5000 → ∃ x, dist x p < dist y q + δ ∧ dist (f.toFun x) y < δ

theorem kl_raw_buffer {X Y : Type*} {iX : MetricSpace X} {iY : MetricSpace Y}
    {p : X} {q : Y} {β δ : ℝ} (f : @KleinerLottApprox X Y iX iY p q β) (hβδ : 3 * β < δ)
    (hβs : β ≤ 1 / 10 ^ 6) : klRawBufferC f δ := by
  have hβ := f.error_pos
  have hβR : (5003 : ℝ) ≤ β⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hβ]
    exact hβs.trans (by norm_num)
  have hR : (5000 : ℝ) + β ≤ β⁻¹ := by linarith
  exact DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox.raw_buffer f hβδ hR

section Out

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

def circleChartsRawBuffer
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (δraw : ℝ) : Prop :=
  ∀ i (hi : i ∈ P.circle.centres), klRawBufferC (P.circleAdapted i hi).split δraw

theorem raw_buffer_of_β
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    {δraw : ℝ} (h3 : 3 * β 2 < δraw) (hβ : β 2 ≤ 1 / 10 ^ 6) : circleChartsRawBuffer P δraw := by
  intro i hi
  exact kl_raw_buffer (P.circleAdapted i hi).split h3 hβ

end Out

def ClosedStaticThresholds.withRawβ₂ {D : ClosedEarlyData} (U : ClosedStaticThresholds D) :
    ClosedStaticThresholds D :=
  { U with
    β₂Up := fun st cp β₃ => min (U.β₂Up st cp β₃) (posOr (cp.δ / 3))
    β₂Up_pos := fun st cp β₃ => lt_min (U.β₂Up_pos st cp β₃) (posOr_pos _) }

theorem ClosedStaticThresholds.withRawβ₂_below {D : ClosedEarlyData} (U : ClosedStaticThresholds D) :
    ClosedStrategyBelow U.withRawβ₂ U where
  threshold_le_threeSplittingExclusionThreshold := le_rfl
  circleUp_le := fun _ _ _ _ _ => le_rfl
  β₂Up_le := fun _ _ _ => min_le_left _ _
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

theorem ClosedStaticRegister.three_mul_β₂_lt_δ_of_below {D : ClosedEarlyData}
    {T U : ClosedStaticThresholds D} (h : ClosedStrategyBelow T U.withRawβ₂)
    (R : ClosedStaticRegister D T) : 3 * R.later.excl.β₂ < R.later.circle.δ := by
  have h1 := (R.later.β₂_lt.trans_le (min_le_left _ _)).trans_le (h.β₂Up_le _ _ _)
  have hδ := R.later.δ_pos
  have h2 : U.withRawβ₂.β₂Up R.stage R.later.circle.toPrefix R.later.excl.β₃ ≤
      R.later.circle.δ / 3 := by
    change min _ (posOr (R.later.circle.δ / 3)) ≤ _
    rw [posOr_eq (by positivity)]
    exact min_le_right _ _
  have := h1.trans_le h2
  linarith

theorem ClosedFamilyInstanceAtRegister.raw_buffer {K : ℕ} {D : ClosedEarlyData}
    {T U : ClosedStaticThresholds D} (h : ClosedStrategyBelow T U.withRawβ₂)
    {R : ClosedStaticRegister D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (F : ClosedFamilyInstanceAtRegister K R M δ εr Λz) :
    circleChartsRawBuffer F.family.toLocalChartAtlas R.later.circle.δ := by
  refine raw_buffer_of_β _ ?_ ?_
  · rw [R.β_two]
    exact R.three_mul_β₂_lt_δ_of_below h
  · rw [R.β_two]
    exact R.later.β₂_lt_audit.le

theorem ClosedFamilyInstanceDensity.raw_buffer {K : ℕ} {D : ClosedEarlyData}
    {T U : ClosedStaticThresholds D} (h : ClosedStrategyBelow T U.withRawβ₂)
    {R : ClosedStaticRegister D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (F : ClosedFamilyInstanceDensity K R M δ εr Λz) :
    circleChartsRawBuffer F.family.toLocalChartAtlas R.later.circle.δ :=
  F.toUnorientedInstance.raw_buffer h

theorem closedFamilyAtDensity.three_deltas {K : ℕ} {Wseq : ℕ → CompactCarrier.{u}}
    {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier} {D : ClosedEarlyData}
    {T U : ClosedStaticThresholds D} (hfam : closedFamilyAtDensity K Wseq gseq T)
    (h : ClosedStrategyBelow T U.withRawβ₂) (R : ClosedStaticRegister D T) :
    (0 < R.later.circle.δ ∧ R.later.circle.δ < R.later.circle.θ₂ ^ 2 / 10 ^ 8 ∧
      3 * R.later.excl.β₂ < R.later.circle.δ) ∧
    ∃ εr δ'cone Λz : ℝ, 0 < δ'cone ∧ 0 < εr ∧ εr < R.later.err.co.ε₀ ∧ 0 < Λz ∧
      ∃ δcone : ℝ, 0 < δcone ∧ δcone < δ'cone ∧ ∀ m, R.later.tail ≤ m →
        ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), ∃ F : ClosedFamilyInstanceDensity K R M δcone εr Λz,
          circleChartsRawBuffer F.family.toLocalChartAtlas R.later.circle.δ := by
  refine ⟨⟨R.later.δ_pos, R.later.δ_lt.trans_le (min_le_left _ _),
    R.three_mul_β₂_lt_δ_of_below h⟩, ?_⟩
  obtain ⟨εrF, δ'F, ΛzF, hF⟩ := hfam
  obtain ⟨hεr, -, hεr₀, hδ', hΛz, -, δc, hδc, hδcδ', ht⟩ := hF R
  refine ⟨_, _, _, hδ', hεr, hεr₀, hΛz, δc, hδc, hδcδ', fun m hm => ?_⟩
  obtain ⟨M, ⟨F⟩, -, -⟩ := ht m hm
  exact ⟨M, F, F.raw_buffer h⟩

end DifferentialGeometry.Geometry.Collapse
