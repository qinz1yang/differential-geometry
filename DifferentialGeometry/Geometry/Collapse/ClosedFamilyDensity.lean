module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterThresholdValidity
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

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

structure ClosedStaticStrategyRefines {D : ClosedEarlyData} (T U : ClosedStaticThresholds D) : Prop where
  Nb_eq : T.Nb = U.Nb
  cw_eq : T.cw = U.cw
  I₁_eq : T.I₁ = U.I₁
  LmaxLow_eq : T.LmaxLow = U.LmaxLow
  endpointUp_eq : T.endpointUp = U.endpointUp
  circleUp_le : ∀ st β₃ θs θe θ₂, T.circleUp st β₃ θs θe θ₂ ≤ U.circleUp st β₃ θs θe θ₂
  threshold_le_threeSplittingExclusionThreshold : T.threeSplittingExclusionBound ≤ U.threeSplittingExclusionBound
  β₂Up_le : ∀ st ci β₃, T.β₂Up st ci β₃ ≤ U.β₂Up st ci β₃
  ΔLow_ge : ∀ st ci β₃ β₂, U.ΔLow st ci β₃ β₂ ≤ T.ΔLow st ci β₃ β₂
  errorsUp_le : ∀ st ci ex, T.errorsUp st ci ex ≤ U.errorsUp st ci ex
  sectionUp_le : ∀ st ci ex co, T.sectionUp st ci ex co ≤ U.sectionUp st ci ex co
  coarseBorderBound_le : ∀ st ci ex co bd, T.coarseBorderBound st ci ex co bd ≤ U.coarseBorderBound st ci ex co bd
  σcolUp_le : ∀ st ci ex co bd wk s, T.σcolUp st ci ex co bd wk s ≤ U.σcolUp st ci ex co bd wk s
  scaleUp_le : ∀ st ci ex er, T.scaleUp st ci ex er ≤ U.scaleUp st ci ex er
  wUp_le : ∀ st ci ex er Λ, T.wUp st ci ex er Λ ≤ U.wUp st ci ex er Λ
  splitUp_le : ∀ st ci ex er sc, T.splitUp st ci ex er sc ≤ U.splitUp st ci ex er sc
  β₁Up_le : ∀ st ci ex er sc b, T.β₁Up st ci ex er sc b ≤ U.β₁Up st ci ex er sc b
  T₀Low_ge : ∀ st ci ex er sc b β₁, U.T₀Low st ci ex er sc b β₁ ≤ T.T₀Low st ci ex er sc b β₁
  tailLow_ge : ∀ st ci ex er sc sp Lmax,
    U.tailLow st ci ex er sc sp Lmax ≤ T.tailLow st ci ex er sc sp Lmax

structure ClosedFamilyInstanceDensity (K : ℕ) {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    (R : ClosedStaticRegister D T) {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ) where
  ρ : M.X → ℝ
  ρ_pos : ∀ p, 0 < ρ p
  ρ_bounds : ∀ p, firstVolumeScale M.gX p R.later.scale.w / 2 < ρ p ∧
    ρ p < 2 * firstVolumeScale M.gX p (closedWPrime R.later.scale)
  family : LocalChartFamilyWithWeakEdgeDensity M.X M.gX M.hmetric ρ ρ_pos R.later.scale.Λ R.β R.later.excl.Δ
    R.later.err.co.qs K R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
    R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
    R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
    R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz
  witness : radialConeWitness M.gX K R.later.scale.Λ R.later.scale.w εr R.later.err.co.e₀
    R.later.split.T₀ R.later.split.V δ
  selected : ∀ c (hc : c ∈ family.zero.centres), ∃ s ∈ Icc R.later.split.T₀ R.later.split.V,
    ∃ hs : 0 < s, (family.zero.zero c hc).radius = s * ρ c ∧
      radialConeWitnessAt M.gX K εr R.later.err.co.e₀ δ c (ρ c) s (ρ_pos c) hs

def ClosedFamilyInstanceDensity.toUnorientedInstance {K : ℕ} {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} {R : ClosedStaticRegister D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (F : ClosedFamilyInstanceDensity K R M δ εr Λz) : ClosedFamilyInstanceAtRegister K R M δ εr Λz :=
  ⟨F.ρ, F.ρ_pos, F.ρ_bounds, F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections, F.witness, F.selected⟩

theorem nonempty_closedFamilyInstance {K : ℕ} {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} (R : ClosedStaticRegister D T) {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : Boundary.ClosedModel W g) {δ εr Λz V : ℝ}
    (hV : R.later.split.V = V) (ρ : M.X → ℝ) (ρ_pos : ∀ p, 0 < ρ p)
    (hwin : ∀ p, firstVolumeScale M.gX p R.later.scale.w / 2 < ρ p ∧
      ρ p < 2 * firstVolumeScale M.gX p (closedWPrime R.later.scale))
    (hwit : radialConeWitness M.gX K R.later.scale.Λ R.later.scale.w εr R.later.err.co.e₀
      R.later.split.T₀ V δ)
    (P : LocalChartFamilyWithWeakEdgeDensity M.X M.gX M.hmetric ρ ρ_pos R.later.scale.Λ R.β R.later.excl.Δ
      R.later.err.co.qs K R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
      R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
      V R.later.err.co.ve R.later.err.co.ζ Λz)
    (hsel : ∀ c (hc : c ∈ P.zero.centres), ∃ t ∈ Icc R.later.split.T₀ V, ∃ ht : 0 < t,
      (P.zero.zero c hc).radius = t * ρ c ∧
        radialConeWitnessAt M.gX K εr R.later.err.co.e₀ δ c (ρ c) t (ρ_pos c) ht) :
    Nonempty (ClosedFamilyInstanceDensity K R M δ εr Λz) := by
  subst hV
  exact ⟨⟨ρ, ρ_pos, hwin, P, hwit, hsel⟩⟩

def ClosedFamilyOnTail (K : ℕ) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier) {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} (R : ClosedStaticRegister D T) (εr δ' Λz : ℝ) : Prop :=
  0 < εr ∧ εr < 1 / 4 ∧ εr < R.later.err.co.ε₀ ∧ 0 < δ' ∧ 0 < Λz ∧
    20 * Λz ≤ T.T₀Low R.stage R.later.circle R.later.excl R.later.err R.later.scale
      R.later.split.b R.later.split.β₁ ∧
    ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ m, R.later.tail ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
      Nonempty (ClosedFamilyInstanceDensity K R M δ εr Λz) ∧
        hasTwoDimensionalLimitModel R.later.err.σcol R.later.scale.Λ R.later.scale.w M ∧ noThreeSplittingOnScaleWindow R M

def closedFamilyAtDensity (K : ℕ) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier) {D : ClosedEarlyData}
    (T : ClosedStaticThresholds D) : Prop :=
  ∃ εrF δ'F ΛzF : ClosedStage D → ClosedCircleParameters → ClosedExclusions → ClosedErrorParameters →
      ClosedScales → ℝ → ℝ → ℝ,
    ∀ R : ClosedStaticRegister D T,
      ClosedFamilyOnTail K Wseq gseq R
        (εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (δ'F R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (ΛzF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)

theorem closedFamilyAtDensity.toUnorientedFamily {K : ℕ} {Wseq : ℕ → CompactCarrier.{u}}
    {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier} {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} (h : closedFamilyAtDensity K Wseq gseq T) :
    closedFamilyAtRegisters K Wseq gseq T := by
  obtain ⟨εrF, δ'F, ΛzF, h⟩ := h
  refine ⟨εrF, δ'F, ΛzF, fun R => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, δ, hδ, hδδ', ht⟩ := h R
  exact ⟨h1, h2, h3, h4, h5, h6, δ, hδ, hδδ', fun m hm =>
    (ht m hm).imp fun _ hM => ⟨hM.1.map ClosedFamilyInstanceDensity.toUnorientedInstance, hM.2⟩⟩

end DifferentialGeometry.Geometry.Collapse
