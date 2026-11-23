module

public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Thurston.FlatPrime
public import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedral
public import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CompactnessData
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusRefibration
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreTransport
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.SublevelTypesCore
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.ZeroModelFamilyWithCarrier
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Compactness

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric Function Manifold
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.VectorBundle

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

section
local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem isCompact_of_core_cases {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
    {Ns : Type} [TopologicalSpace Ns] [ChartedSpace E3 Ns] (u : Ns → ℝ)
    (hcases : ((CompactSpace Ns ∧ ∀ y, u y = 0) ∨
       (∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
          (_ : FiniteDimensional ℝ F) (V : (Fin 0 → ℝ) → Type)
          (_ : ∀ s, NormedAddCommGroup (V s)) (_ : ∀ s, InnerProductSpace ℝ (V s))
          (_ : TopologicalSpace (TotalSpace F V)) (_ : FiberBundle F V)
          (_ : VectorBundle ℝ F V) (_ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, Fin 0 → ℝ))
          (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin 0 → ℝ) ∞ F V)
          (D : Diffeomorph (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, F)) I3 (TotalSpace F V) Ns ∞),
          Module.finrank ℝ F = 3 ∧ ∀ x, u x = ‖(D.symm x).2‖) ∨
       (∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
          (_ : FiniteDimensional ℝ F) (V : AddCircle (1 : ℝ) → Type)
          (_ : ∀ s, NormedAddCommGroup (V s)) (_ : ∀ s, InnerProductSpace ℝ (V s))
          (_ : TopologicalSpace (TotalSpace F V)) (_ : FiberBundle F V)
          (_ : VectorBundle ℝ F V) (_ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℝ))
          (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ F V)
          (D : Diffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) I3 (TotalSpace F V) Ns ∞),
          Module.finrank ℝ F = 2 ∧ ∀ x, u x = ‖(D.symm x).2‖) ∨
       ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace E2 B)
          (_ : IsManifold (𝓡 2) ∞ B) (_ : CompactSpace B) (_ : T2Space B)
          (_ : ConnectedSpace B)
          (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
          (_ : FiniteDimensional ℝ F) (V : B → Type)
          (_ : ∀ s, NormedAddCommGroup (V s)) (_ : ∀ s, InnerProductSpace ℝ (V s))
          (_ : TopologicalSpace (TotalSpace F V)) (_ : FiberBundle F V)
          (_ : VectorBundle ℝ F V) (_ : ContMDiffVectorBundle ∞ F V (𝓡 2))
          (_ : IsContMDiffRiemannianBundle (𝓡 2) ∞ F V)
          (D : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, F)) I3 (TotalSpace F V) Ns ∞),
          Module.finrank ℝ F = 1 ∧ (∀ x, u x = ‖(D.symm x).2‖) ∧
          ∃ nB : ℕ∞ω, 2 ≤ nB ∧
            ∃ kB : ContMDiffRiemannianMetric (𝓡 2) nB E2 (TangentSpace (𝓡 2) : B → Type _),
              ∀ (x : B) (u₁ u₂ : TangentSpace (𝓡 2) x), 0 ≤ kB.sectionalCurvature x u₁ u₂))
    {A : Set Y} {T : ℝ} (Ψ : PartialDiffeomorph I3 I3 Y Ns ∞) (hA : A ⊆ Ψ.source)
    (hΨA : Ψ '' A = {y | u y ≤ T}) : IsCompact A := by
  have hcore : IsCompact {y | u y ≤ T} := by
    rcases hcases with h | h | h | h
    · obtain ⟨hc, hu⟩ := h
      exact (isClosed_le (continuous_const.congr fun y => (hu y).symm) continuous_const).isCompact
    · obtain ⟨F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, -, hu⟩ := h
      simpa only [hu] using isCompact_discCore D T
    · obtain ⟨F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, -, hu⟩ := h
      simpa only [hu] using isCompact_discCore D T
    · obtain ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, -, hu, -⟩ := h
      simpa only [hu] using isCompact_discCore D T
  exact DifferentialGeometry.Manifold.PartialDiffeomorph.isCompact_of_image Ψ hA (hΨA ▸ hcore)

theorem selected_sublevels_compact_withCarrier
    {β : ℕ → ℝ} (hβ : 0 < β 1) (hβone : β 1 < 1) {ζ : ℝ} (hβζ : β 1 < ζ) (hζone : ζ < 1) :
    ∃ ε δ' Λ' : ℝ, 0 < ε ∧ ε < 1 / 4 ∧ 0 < δ' ∧ 0 < Λ' ∧
    ∀ T : ℝ, 0 < T → 20 * Λ' ≤ T → ∀ e : ℝ, 0 < e → e < 1 / 40 →
    ∀ (X : ℕ → Type) [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
      [∀ i, IsManifold I3 ∞ (X i)] [∀ i, CompactSpace (X i)]
      (g : ∀ i, SmoothRiemannianMetric I3 (X i))
      (_ : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
      (α : ℕ → ℝ), Tendsto α atTop atTop →
      (∀ i (p : X i), ENNReal.ofReal (α i * firstVolumeScale (g i) p (α i)⁻¹) ≤
        curvatureRadius (g i) p) →
    ∀ (K : ℕ), 10 ≤ K → ∀ (A : ℝ → ℝ → ℝ),
      (∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v) →
      (∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
        ∀ C, 0 < C → C < α i → ∀ k ≤ K,
        ∀ y ∈ riemannianBallOf (g i) p (C * firstVolumeScale (g i) p v),
          curvatureDerivativeNorm (g i) k y ≤
            A C v * (firstVolumeScale (g i) p v ^ (k + 2))⁻¹) →
    ∀ (Λ w : ℝ), 0 < Λ → 0 < w → w < 4 * Real.pi / 3 →
    ∃ V : ℝ, T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ᶠ i in atTop,
      ∀ (ρ : X i → ℝ) (hρ : ∀ p, 0 < ρ p), Continuous ρ →
        (∀ p, ρ p ≤ 2 * firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) →
      ∃ (N C : X i → Type) (_ : ∀ b, MetricSpace (N b)) (_ : ∀ b, ChartedSpace E3 (N b))
        (_ : ∀ b, IsManifold I3 ∞ (N b)) (_ : ∀ b, MetricSpace (C b)) (o : ∀ b, C b),
        ∃ Z : ZeroModelFamily I3 (X i) (g i) ρ hρ β N C o δ ε e T V,
          ∀ c (hc : c ∈ Z.centres), ∀ ρ' ∈ Icc (1 / 5 : ℝ) 2,
            IsCompact {x | (Z.zero c hc).radial x ≤ ρ'} := by
  obtain ⟨ε, δ', Λ', hε, hε4, hδ', hΛ', h⟩ :=
    exists_uniform_zeroModelFamily_with_carrier hβ hβone hβζ hζone
  refine ⟨ε, δ', Λ', hε, hε4, hδ', hΛ', ?_⟩
  intro T hT hTΛ e he he1 X mX _ _ _ g hmetric α hα hstand K hK A hA hder Λ w hΛ hw hwc
  obtain ⟨V, hTV, δ, hδ0, hδδ', hW⟩ := h T hT hTΛ e he he1 X g hmetric α hα hstand K hK A hA hder
    Λ w hΛ hw hwc
  refine ⟨V, hTV, δ, hδ0, hδδ', ?_⟩
  refine hW.mono fun i hi ρ hρ hρc hρw => ?_
  obtain ⟨N, C, mN, cN, hMN, mC, o, u, hmodels, Z, hcore, -⟩ := hi ρ hρ hρc hρw
  refine ⟨N, C, mN, cN, hMN, mC, o, Z, fun c hc ρ' hρ' => ?_⟩
  obtain ⟨T₀, -, Ψ, hΨs, hΨi⟩ := hcore c hc ρ' hρ'
  exact isCompact_of_core_cases (u (Z.zero c hc).model)
    (hmodels (Z.zero c hc).model).2.2.2.2.1 Ψ hΨs hΨi

end

theorem isCompact_of_sublevel_types {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold I3 ∞ M] [CompactSpace M] {oM : ManifoldOrientation I3 M 3} {Nc : Type}
    [TopologicalSpace Nc] [ChartedSpace E3 Nc] {A : Set M}
    (h : CompactModelSublevel oM Nc A ∨ PointSoulCoreSublevel Nc A ∨ CircleSoulCoreSublevel Nc A ∨
      ProjectiveSoulCoreSublevel Nc A ∨ KleinSoulCoreSublevel Nc A) : IsCompact A := by
  rcases h with ⟨hA, -⟩ | ⟨F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ, hAs, hΨA, -⟩ |
      ⟨F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ, hAs, hΨA, -⟩ |
      ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ, hAs,
        hΨA, -⟩ |
      ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ, hAs,
        hΨA, -⟩
  · rw [hA]
    exact isCompact_univ
  · exact DifferentialGeometry.Manifold.PartialDiffeomorph.isCompact_of_image Ψ hAs (hΨA ▸ isCompact_discCore D T₀)
  · exact DifferentialGeometry.Manifold.PartialDiffeomorph.isCompact_of_image Ψ hAs (hΨA ▸ isCompact_discCore D T₀)
  · exact DifferentialGeometry.Manifold.PartialDiffeomorph.isCompact_of_image Ψ hAs (hΨA ▸ isCompact_discCore D T₀)
  · exact DifferentialGeometry.Manifold.PartialDiffeomorph.isCompact_of_image Ψ hAs (hΨA ▸ isCompact_discCore D T₀)

end DifferentialGeometry.Geometry.Collapse
