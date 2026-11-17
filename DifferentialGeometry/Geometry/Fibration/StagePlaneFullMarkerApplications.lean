module

public import DifferentialGeometry.Geometry.Fibration.StagePlaneFullMarker
public import DifferentialGeometry.Analysis.InnerProductSpace.Projection

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local instance instMetricNC14_PLNg {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14_PLNg {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14_PLNg {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

section C14

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem FirstStagePlanes.marker_contributor_input
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : FirstStagePlanes P Γ sg eg) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (heg0 : 0 ≤ eg) (heg : eg < 1 / 100) {εc σ : ℝ}
    (hε : 0 < εc) (hσ : 0 ≤ σ) (hσε : σ ≤ εc / 10000) (x₀ : X)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (200 * ρ i.1)) (hηp : ‖cgpCircleCoord P.toLocalChartFamily i.1
        ((Set.Finite.mem_toFinset _).mp i.2) p‖ ≤ 7)
    {x : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hpx : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) p =
      x) :
    ∀ y ∈ gafCloud P.toLocalChartFamily P.zero 0,
      (closedBall y (80 * εc⁻¹ * A.radius x₀ σ ρ y) ∩
        ball x (8 * εc⁻¹ * A.radius x₀ σ ρ x)).Nonempty →
      (LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) :
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
                BlockSpace
                    (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))ᗮ.starProjection y =
        (LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) :
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
                BlockSpace
                    (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))ᗮ.starProjection x ∧
      A.plane y ≤ (LinearMap.ker ((blockMarkerCLM (V
          := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) :
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
                BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))ᗮᗮ := by
  intro y hy hmeet
  obtain ⟨hvy, hpl⟩ := A.full_marker hΔ hΛ hLΛ heg0 heg hε hσ hσε x₀ i hpi hηp hpx hy hmeet
  have hcutp : P.circle.cutoff i.1 p = 1 :=
    circle_cutoff_eq_one_of_coord_le P.toLocalChartFamilyE.toLocalChartFamilyQ P.zero i hpi
      (le_trans hηp (by norm_num))
  have hvx : cgpMarker P.toLocalChartFamily P.zero (.inl i) x = ρ i.1 := by
    rw [← hpx, cgpMarker_projMap P.toLocalChartFamily P.zero
      (t := gafStageTags P.toLocalChartFamily P.zero 0) (Finset.mem_univ _)]
    change ρ i.1 * P.circle.cutoff i.1 p = ρ i.1
    rw [hcutp, mul_one]
  exact Submodule.starProjection_orthogonal_ker_eq_and_le_of_eq_of_le _ _ (hvy.trans hvx.symm) hpl

theorem EdgeStagePlanes.marker_contributor_input
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : EdgeStagePlanes P Γ sg eg) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (heg0 : 0 ≤ eg) (heg : eg < 1 / 100) {εc σ : ℝ}
    (hε : 0 < εc) (hσ : 0 ≤ σ) (hσε : σ ≤ εc / 10000) (x₀ : X)
    (i : P.toLocalChartFamily.edge.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (100 * Δ * ρ i.1)) (hηp : |P.edge.coord i.1 p| ≤ 7 * Δ)
    (htp : cgpHeight P.toLocalChartFamily p ≤ 7 * Δ) {x :
        BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hpx : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) p =
      x) :
    ∀ y ∈ gafCloud P.toLocalChartFamily P.zero 1,
      (closedBall y (80 * εc⁻¹ * A.radius x₀ σ ρ y) ∩
        ball x (8 * εc⁻¹ * A.radius x₀ σ ρ x)).Nonempty →
      (LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i))) :
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
                BlockSpace
                    (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))ᗮ.starProjection y =
        (LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i))) :
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
                BlockSpace
                    (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))ᗮ.starProjection x ∧
      A.plane y ≤ (LinearMap.ker ((blockMarkerCLM (V
          := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i))) :
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
                BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))ᗮᗮ := by
  intro y hy hmeet
  obtain ⟨hvy, hpl⟩ := A.full_marker hΔ hΛ hLΛ heg0 heg hε hσ hσε x₀ i hpi hηp htp hpx hy hmeet
  have hΔ0 : 0 < Δ := by linarith
  have hi := (Set.Finite.mem_toFinset _).mp i.2
  have hcutp : P.edge.cutoff i.1 p = 1 :=
    P.edge.cutoff_eq_one_of_le hΔ0 hi hpi (by linarith) (by unfold cgpHeight at htp; linarith)
  have hvx : cgpMarker P.toLocalChartFamily P.zero (.inr (.inr i)) x = ρ i.1 := by
    rw [← hpx, cgpMarker_projMap P.toLocalChartFamily P.zero
      (t := gafStageTags P.toLocalChartFamily P.zero 1)
      (edge_marker_mem_cgpEdgeProjectionTags P.toLocalChartFamily P.zero i)]
    change ρ i.1 * P.edge.cutoff i.1 p = ρ i.1
    rw [hcutp, mul_one]
  exact Submodule.starProjection_orthogonal_ker_eq_and_le_of_eq_of_le _ _ (hvy.trans hvx.symm) hpl

theorem SlimStagePlanes.marker_contributor_input
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : SlimStagePlanes P Γ sg eg) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (heg0 : 0 ≤ eg) (heg : eg < 1 / 100) {εc σ : ℝ}
    (hε : 0 < εc) (hσ : 0 ≤ σ) (hσε : σ ≤ εc / 10000) (x₀ : X)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1))
    (hηp : |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤ 7 * (10 ^ 5 * Δ))
    {x : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hpx : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) p =
      x) :
    ∀ y ∈ gafCloud P.toLocalChartFamily P.zero 2,
      (closedBall y (80 * εc⁻¹ * A.radius x₀ σ ρ y) ∩
        ball x (8 * εc⁻¹ * A.radius x₀ σ ρ x)).Nonempty →
      (LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i))) :
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
                BlockSpace
                    (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))ᗮ.starProjection y =
        (LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i))) :
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
                BlockSpace
                    (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))ᗮ.starProjection x ∧
      A.plane y ≤ (LinearMap.ker ((blockMarkerCLM (V
          := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i))) :
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
                BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))ᗮᗮ := by
  intro y hy hmeet
  obtain ⟨hvy, hpl⟩ := A.full_marker hΔ hΛ hLΛ heg0 heg hε hσ hσε x₀ i hpi hηp hpx hy hmeet
  have hi := (Set.Finite.mem_toFinset _).mp i.2
  have hcutp : P.slim.cutoff i.1 p = 1 := by
    rw [slimFamily_cutoff_eq P.toLocalChartFamily hi]
    exact SlimCentre.cutoff_eq_one_of_abs_coord_le _ hpi (by linarith)
  have hvx : cgpMarker P.toLocalChartFamily P.zero (.inr (.inl i)) x = ρ i.1 := by
    rw [← hpx, cgpMarker_projMap P.toLocalChartFamily P.zero
      (t := gafStageTags P.toLocalChartFamily P.zero 2)
      (slim_marker_mem_cgpSlimProjectionTags P.toLocalChartFamily P.zero i)]
    change ρ i.1 * P.slim.cutoff i.1 p = ρ i.1
    rw [hcutp, mul_one]
  exact Submodule.starProjection_orthogonal_ker_eq_and_le_of_eq_of_le _ _ (hvy.trans hvx.symm) hpl

end C14

end DifferentialGeometry.Geometry.Collapse
