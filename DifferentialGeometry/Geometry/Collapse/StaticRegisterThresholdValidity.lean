module

public import DifferentialGeometry.Geometry.Collapse.ClosedCollapseValidity
public import DifferentialGeometry.Geometry.Collapse.ClosedStaticRegisterConstruction
import all Mathlib.Geometry.Manifold.Submersion

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open Set Metric Filter Bundle Function
open DifferentialGeometry DifferentialGeometry.Analysis DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Calculus
open scoped BigOperators NNReal ContDiff Manifold Topology ENNReal

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.MetricGeometry

universe u

def noThreeSplittingOnScaleWindow {D : ClosedEarlyData} {T : ClosedStaticThresholds D} (R : ClosedStaticRegister D T)
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
    (M : Boundary.ClosedModel W g) : Prop :=
  ∀ (p : M.X) (ρ : ℝ) (hρ : 0 < ρ), firstVolumeScale M.gX p R.later.scale.w / 2 ≤ ρ →
    ρ ≤ 2 * firstVolumeScale M.gX p (closedWPrime R.later.scale) →
    ¬ @HasEuclideanSplitting.{0, 0} M.X (M.mX.rescale ρ⁻¹ (inv_pos.mpr hρ)) p 3
      R.later.excl.β₃

theorem no_three_splitting_on_scale_window_of_metric_model {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    (R : ClosedStaticRegister D T) {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : Boundary.ClosedModel W g)
    (hσ : R.later.err.σcol ≤ threeSplittingExclusionThreshold.{0, 0})
    (hβ : R.later.excl.β₃ ≤ threeSplittingExclusionThreshold.{0, 0})
    (h : hasTwoDimensionalLimitModel R.later.err.σcol R.later.scale.Λ R.later.scale.w M) :
    noThreeSplittingOnScaleWindow R M := by
  intro p ρ hρ h1 h2
  obtain ⟨Y, mY, q, hc, -, hdim, hcomp, hseg, ⟨f⟩⟩ := h p ρ hρ h1 h2
  let := M.mX.rescale ρ⁻¹ (inv_pos.mpr hρ)
  exact threeSplittingExclusionThreshold_excludes q hseg hdim hcomp hσ hβ f

structure ClosedFamilyInstanceAtRegister (K : ℕ) {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    (R : ClosedStaticRegister D T) {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ) where
  ρ : M.X → ℝ
  ρ_pos : ∀ p, 0 < ρ p
  ρ_bounds : ∀ p, firstVolumeScale M.gX p R.later.scale.w / 2 < ρ p ∧
    ρ p < 2 * firstVolumeScale M.gX p (closedWPrime R.later.scale)
  family : LocalChartFamilyWithZeroCurvatureAndEdgeSections M.X M.gX M.hmetric ρ ρ_pos R.later.scale.Λ R.β R.later.excl.Δ
    R.later.err.co.qs K R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
    R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
    R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
    R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz
  witness : radialConeWitness M.gX K R.later.scale.Λ R.later.scale.w εr R.later.err.co.e₀
    R.later.split.T₀ R.later.split.V δ
  selected : ∀ c (hc : c ∈ family.zero.centres), ∃ s ∈ Icc R.later.split.T₀ R.later.split.V,
    ∃ hs : 0 < s, (family.zero.zero c hc).radius = s * ρ c ∧
      radialConeWitnessAt M.gX K εr R.later.err.co.e₀ δ c (ρ c) s (ρ_pos c) hs

def closedFamilyOnTail (K : ℕ) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier) {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} (R : ClosedStaticRegister D T) (εr δ' Λz : ℝ) : Prop :=
  0 < εr ∧ εr < 1 / 4 ∧ εr < R.later.err.co.ε₀ ∧ 0 < δ' ∧ 0 < Λz ∧
    20 * Λz ≤ T.T₀Low R.stage R.later.circle R.later.excl R.later.err R.later.scale
      R.later.split.b R.later.split.β₁ ∧
    ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ m, R.later.tail ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
      Nonempty (ClosedFamilyInstanceAtRegister K R M δ εr Λz) ∧
        hasTwoDimensionalLimitModel R.later.err.σcol R.later.scale.Λ R.later.scale.w M ∧ noThreeSplittingOnScaleWindow R M

def closedFamilyAtRegisters (K : ℕ) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier) {D : ClosedEarlyData}
    (T : ClosedStaticThresholds D) : Prop :=
  ∃ εrF δ'F ΛzF : ClosedStage D → ClosedCircleParameters → ClosedExclusions → ClosedErrorParameters →
      ClosedScales → ℝ → ℝ → ℝ,
    ∀ R : ClosedStaticRegister D T,
      closedFamilyOnTail K Wseq gseq R
        (εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (δ'F R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (ΛzF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)

structure PartialClosedStaticThresholdValidity (K : ℕ) (A : ℝ → ℝ) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (D : ClosedEarlyData) (T : ClosedStaticThresholds D) : Prop where
  N_ge : gafMultiplicity ≤ D.N
  P_ge : cgpProfileBound ≤ D.P
  P_ge_sgp : sgpProfileBound ≤ D.P
  P_ge_zero : zeroProfileBound ≤ D.P
  L₀_ge : gafDerivativeBound ≤ D.L₀
  Ξ_isSmoothingModulus : ∀ j, isSmoothingModulus (gafStageDim j) K (5 / 3) (D.Ξ j)
  Ξ_range : ∀ (st : ClosedStage D) j, smoothingModulusAt (gafStageDim j) K (5 / 3) (D.Ξ j) (st.Γ j)
  threshold_le_threeSplittingExclusionThreshold : T.threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0}
  I₁_eq : T.I₁ = ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2
  standing : ∀ m (p : (Wseq m).Carrier),
    ENNReal.ofReal (T.H m * firstVolumeScale (gseq m) p (T.H m)⁻¹) ≤ curvatureRadius (gseq m) p ∧
    ∀ v, 0 < v → v < 4 * Real.pi / 3 → (T.H m)⁻¹ ≤ v → ∀ C, 0 < C → C < T.H m → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (gseq m) p (C * firstVolumeScale (gseq m) p v),
        curvatureDerivativeNorm (gseq m) k y ≤
          boundaryDerivativeConstant A K C v * (firstVolumeScale (gseq m) p v ^ (k + 2))⁻¹
  family : (∀ m, Boundary.ClosedMemberFacts (Wseq m)) → closedFamilyAtRegisters K Wseq gseq T

namespace PartialClosedStaticThresholdValidity

variable {K : ℕ} {A : ℝ → ℝ} {Wseq : ℕ → CompactCarrier.{u}}
  {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier}
  {D : ClosedEarlyData} {T : ClosedStaticThresholds D}

theorem exists_family_on_tail (hv : PartialClosedStaticThresholdValidity K A Wseq gseq D T)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m)) (R : ClosedStaticRegister D T) :
    ∃ N : ℕ, R.later.tail ≤ N ∧ ∃ δ εr Λz : ℝ, 20 * Λz ≤ R.later.split.T₀ ∧ ∀ m, N ≤ m →
      ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty (ClosedFamilyInstanceAtRegister K R M δ εr Λz) := by
  obtain ⟨εrF, δ'F, ΛzF, h⟩ := hv.family hf
  obtain ⟨-, -, -, -, -, hT, δ, -, -, ht⟩ := h R
  refine ⟨R.later.tail, le_rfl, δ, _, _, hT.trans ((le_max_right _ _).trans R.later.T₀_ge),
    fun m hm => (ht m hm).imp fun _ hM => hM.1⟩

theorem standing_on_model (hv : PartialClosedStaticThresholdValidity K A Wseq gseq D T)
    (m : ℕ) (M : Boundary.ClosedModel (Wseq m) (gseq m)) (p : M.X) :
    ENNReal.ofReal (T.H m * firstVolumeScale M.gX p (T.H m)⁻¹) ≤ curvatureRadius M.gX p ∧
    ∀ v, 0 < v → v < 4 * Real.pi / 3 → (T.H m)⁻¹ ≤ v → ∀ C, 0 < C → C < T.H m → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf M.gX p (C * firstVolumeScale M.gX p v),
        curvatureDerivativeNorm M.gX k y ≤
          boundaryDerivativeConstant A K C v * (firstVolumeScale M.gX p v ^ (k + 2))⁻¹ := by
  obtain ⟨h1, h2⟩ := hv.standing m (M.ψ p)
  refine ⟨by rw [M.firstVolumeScale_eq, M.curvatureRadius_eq]; exact h1, ?_⟩
  intro v hv0 hvc hvH C hC hCH k hk y hy
  rw [M.ball_eq_preimage, M.firstVolumeScale_eq] at hy
  rw [M.curvatureDerivativeNorm_eq, M.firstVolumeScale_eq]
  exact h2 v hv0 hvc hvH C hC hCH k hk (M.ψ y) hy

theorem β_three_le (hv : PartialClosedStaticThresholdValidity K A Wseq gseq D T)
    (R : ClosedStaticRegister D T) : R.β 3 ≤ threeSplittingExclusionThreshold.{0, 0} := by
  rw [ClosedStaticRegister.β_three]
  exact (R.later.β₃_lt.trans_le hv.threshold_le_threeSplittingExclusionThreshold).le

theorem Ξ_dyadic (hv : PartialClosedStaticThresholdValidity K A Wseq gseq D T)
    (st : ClosedStage D) (j : Fin 3) : ∃ n : ℕ, D.Ξ j (st.Γ j) = (1 / 2 : ℝ) ^ (n + 4) :=
  (hv.Ξ_range st j).1

theorem vStar_eq (hv : PartialClosedStaticThresholdValidity K A Wseq gseq D T)
    (R : ClosedStaticRegister D T) :
    closedStaticVStar T R.later.scale = R.later.scale.w / (2 * (1 + 2 * R.later.scale.Λ⁻¹) ^ 3) /
      (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) := by
  rw [closedStaticVStar, hv.I₁_eq, closedWPrime]

end PartialClosedStaticThresholdValidity

end DifferentialGeometry.Geometry.Collapse
