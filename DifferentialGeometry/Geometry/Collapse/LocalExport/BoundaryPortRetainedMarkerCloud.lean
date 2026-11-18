module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortGlobalBlockMap
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSupportRows
public import DifferentialGeometry.Geometry.Fibration.RetainedMarkerCloud
public import DifferentialGeometry.Geometry.Metric.BlockMap
public import DifferentialGeometry.Topology.Support.Invariant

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

section Marker

variable {κ : Type*} {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]

end Marker

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

abbrev MarkerIndex (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂) :
    Type :=
  L.circle.finite_centres.toFinset ⊕ L.slim.finite_centres.toFinset ⊕
    L.edgeB.finite_centres.toFinset

def markerTag (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax
    τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) :
    MarkerIndex L → BlockTag L Z
  | .inl j => .inl j
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr j) => .inr (.inr (.inl j))

def markerCentre (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂) :
    MarkerIndex L → X
  | .inl j => j.1
  | .inr (.inl j) => j.1
  | .inr (.inr j) => j.1

def markerDomain (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂) :
    MarkerIndex L → ℝ
  | .inl _ => 200
  | .inr (.inl _) => 1000000 * Δ
  | .inr (.inr _) => 100 * Δ

def markerCutoff (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂) :
    MarkerIndex L → X → ℝ
  | .inl j => L.circle.cutoff j
  | .inr (.inl j) => L.slim.cutoff j
  | .inr (.inr j) => L.edgeB.cutoff j

def markerValue (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ
    γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (i : MarkerIndex L)
    (y : BlockSpace (fun _ : BlockTag L Z => ℝ²)) : ℝ :=
  (y (markerTag L Z i)).snd

theorem lipschitzWith_markerValue
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (i : MarkerIndex L)
        :
    LipschitzWith 1 (markerValue L Z i) :=
  lipschitzWith_blockSpace_snd (markerTag L Z i)

theorem mem_marker_ball_of_markerCutoff_ne_zero
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂) (hΔ : 0 < Δ)
    (i : MarkerIndex L) (p : X) (hp : markerCutoff L i p ≠ 0) :
    p ∈ ball (markerCentre L i) (markerDomain L i * ρ (markerCentre L
        i)) := by
  rcases i with j | j | j
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    have h1 : (ρ j.1)⁻¹ * dist p j.1 < 200 := (L.circle.coord_lt_of_cutoff_ne_zero j.1 hj p hp).1
    rw [inv_mul_lt_iff₀ (hρ j.1)] at h1
    change dist p j.1 < 200 * ρ j.1
    linarith
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    obtain ⟨h1, h2, h3, -⟩ := slim_support L hΔ hj
    have h := h3 (h2 (h1 (subset_tsupport _ hp)))
    change p ∈ ball j.1 (1000000 * Δ * ρ j.1)
    convert h using 2
    norm_num
  · obtain ⟨-, hball, -, -⟩ := L.edgeB.mem_of_cutoff_ne_zero hΔ hp
    rw [inv_mul_lt_iff₀ (hρ j.1)] at hball
    change dist p j.1 < 100 * Δ * ρ j.1
    linarith

theorem markerValue_globalBlockMap
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (hΔ : 0 < Δ)
    (i : MarkerIndex L) (p : X) :
    markerValue L Z i (globalBlockMap L Z p) = ρ (markerCentre L i) *
      (Subtype.val : ball (markerCentre L i)
        (markerDomain L i * ρ (markerCentre L i)) → X).extend
        (fun z => markerCutoff L i z.1) 0 p := by
  rw [DifferentialGeometry.Topology.extend_val_restrict_eq (mem_marker_ball_of_markerCutoff_ne_zero L hΔ i) p]
  rcases i with j | j | j <;> rfl

end DifferentialGeometry.Geometry.Collapse
