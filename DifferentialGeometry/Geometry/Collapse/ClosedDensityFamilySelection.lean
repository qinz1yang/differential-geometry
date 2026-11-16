module

public import DifferentialGeometry.Geometry.Collapse.ClosedDensityFamilyRealization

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

structure ClosedDensityFamilyInstance (K : ℕ) {D : ClosedEarlyData} {T : ClosedCollapseThresholds D}
    (R : ClosedCollapseRegister D T) {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ)
    extends PartialClosedFamilyInstance K R M δ εr Λz where
  witness : radialConeWitness M.gX K R.later.scale.Λ R.later.scale.w εr R.later.err.co.e₀
    R.later.split.T₀ R.later.split.V δ
  selected : ∀ c (hc : c ∈ family.zero.centres), ∃ s ∈ Icc R.later.split.T₀ R.later.split.V,
    ∃ hs : 0 < s, (family.zero.zero c hc).radius = s * ρ c ∧
      radialConeWitnessAt M.gX K εr R.later.err.co.e₀ δ c (ρ c) s (ρ_pos c) hs

def ClosedDensityFamilyInstance.toWitnessedClosedFamilyInstance {K : ℕ} {D : ClosedEarlyData}
    {T : ClosedCollapseThresholds D} {R : ClosedCollapseRegister D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (F : ClosedDensityFamilyInstance K R M δ εr Λz) : WitnessedClosedFamilyInstance K R M δ εr Λz :=
  ⟨F.ρ, F.ρ_pos, F.ρ_bounds, F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections, F.witness, F.selected⟩

theorem nonempty_closedDensityFamilyInstance {K : ℕ} {D : ClosedEarlyData}
    {T : ClosedCollapseThresholds D} (R : ClosedCollapseRegister D T) {W : CompactCarrier.{u}}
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
    Nonempty (ClosedDensityFamilyInstance K R M δ εr Λz) := by
  subst hV
  exact ⟨⟨⟨ρ, ρ_pos, hwin, P⟩, hwit, hsel⟩⟩

def closedDensityFamilyOnTail (K : ℕ) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier) {D : ClosedEarlyData}
    {T : ClosedCollapseThresholds D} (R : ClosedCollapseRegister D T) (εr δ' Λz : ℝ) : Prop :=
  0 < εr ∧ εr < 1 / 4 ∧ εr < R.later.err.co.ε₀ ∧ 0 < δ' ∧ 0 < Λz ∧
    20 * Λz ≤ T.T₀Low R.stage R.later.circle R.later.excl R.later.err R.later.scale
      R.later.split.b R.later.split.β₁ ∧
    ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ m, R.later.tail ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
      Nonempty (ClosedDensityFamilyInstance K R M δ εr Λz) ∧
        hasTwoDimensionalLimitModel R.later.err.σcol R.later.scale.Λ R.later.scale.w M ∧ noThreeSplittingOnCollapseScaleWindow R M

def closedDensityFamilyAt (K : ℕ) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier) {D : ClosedEarlyData}
    (T : ClosedCollapseThresholds D) : Prop :=
  ∃ εrF δ'F ΛzF : ClosedStage D → ClosedCircleParameters → ClosedExclusions → ClosedErrorParameters →
      ClosedScales → ℝ → ℝ → ℝ,
    ∀ R : ClosedCollapseRegister D T,
      closedDensityFamilyOnTail K Wseq gseq R
        (εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (δ'F R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (ΛzF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)

theorem closedDensityFamilyAt.to_witnessedClosedFamilyAt {K : ℕ} {Wseq : ℕ → CompactCarrier.{u}}
    {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier} {D : ClosedEarlyData}
    {T : ClosedCollapseThresholds D} (h : closedDensityFamilyAt K Wseq gseq T) :
    witnessedClosedFamilyAt K Wseq gseq T := by
  obtain ⟨εrF, δ'F, ΛzF, h⟩ := h
  refine ⟨εrF, δ'F, ΛzF, fun R => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, δ, hδ, hδδ', ht⟩ := h R
  exact ⟨h1, h2, h3, h4, h5, h6, δ, hδ, hδδ', fun m hm =>
    (ht m hm).imp fun _ hM => ⟨hM.1.map ClosedDensityFamilyInstance.toWitnessedClosedFamilyInstance, hM.2⟩⟩

end DifferentialGeometry.Geometry.Collapse
