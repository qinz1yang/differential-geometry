module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstGraphModel
public import DifferentialGeometry.Geometry.Fibration.ModelMarkerPlanes
public import DifferentialGeometry.Analysis.Calculus.OrthogonalBlockDerivatives

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Generic

variable {κ : Type*} [Fintype κ] {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Generic

section Models

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem tcpModelGraph_fderiv_marker_block
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (i : X)
    (S : Finset (BlockTag L Z)) (Se : Finset L.edgeB.finite_centres.toFinset)
    (Ac : BlockTag L Z → ℝ² →L[ℝ] ℝ²) (cc : BlockTag L Z → ℝ²) (A1 : BlockTag L Z → ℝ²
        →L[ℝ] ℝ)
    (c1 : BlockTag L Z → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ) (j : L.circle.finite_centres.toFinset)
    (a : ℝ²)
    (hplat : (.inl j : BlockTag L Z) ∈ S → j.1 ≠ i →
      ‖(ρ j.1 / ρ i)⁻¹ • (Ac (.inl j) a + cc (.inl j))‖ < 8) (h : ℝ²) :
    blockMarkerCLM (.inl j : BlockTag L Z) (fderiv ℝ (blockModelGraph L Z i S Se Ac cc A1
        c1 Bτ cτ) a h)
      = 0 := by
  classical
  have hΦ : DifferentiableAt ℝ (blockModelGraph L Z i S Se Ac cc A1 c1 Bτ cτ) a :=
    ((contDiff_piLp' (p := 2) (contDiff_modelComponent L Z i S Se Ac cc A1 c1 Bτ cτ)).differentiable (by simp)) a
  have hval : ∀ y, blockModelGraph L Z i S Se Ac cc A1 c1 Bτ cτ y (.inl j) =
      modelComponent L Z i S Se Ac cc A1 c1 Bτ cτ (.inl j) y := fun _ => rfl
  by_cases hji : j.1 = i
  · refine blockMarkerCLM_fderiv_eq_zero (c := 1) _ hΦ (Eventually.of_forall fun y => ?_) h
    dsimp only
    rw [hval]
    simp only [modelComponent, hji, ite_true]
    rfl
  · by_cases hS : (.inl j : BlockTag L Z) ∈ S
    · refine blockMarkerCLM_fderiv_eq_zero (c := ρ j.1 / ρ i) _ hΦ ?_ h
      have hev := scaledCutoffBlock_snd_eventuallyEq_const (s := ρ j.1 / ρ i) (r := 8)
        (φ := (circleCutoffBump : ℝ² → ℝ))
        (fun z hz => circleCutoffBump.one_of_mem_closedBall (by
          rw [mem_closedBall, dist_zero_right]; exact hz))
        (u := fun y => Ac (.inl j) y + cc (.inl j))
        ((Ac (.inl j)).continuous.add continuous_const).continuousAt (hplat hS hji)
      filter_upwards [hev] with y hy
      rw [hval]
      simp only [modelComponent, hji, hS, ite_true, ite_false]
      exact hy
    · refine blockMarkerCLM_fderiv_eq_zero (c := 0) _ hΦ (Eventually.of_forall fun y => ?_) h
      dsimp only
      rw [hval]
      simp only [modelComponent, hji, hS, ite_false]
      rfl

theorem tcpModelGraph_fderiv_scale_block
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (i : X)
    (S : Finset (BlockTag L Z)) (Se : Finset L.edgeB.finite_centres.toFinset)
    (Ac : BlockTag L Z → ℝ² →L[ℝ] ℝ²) (cc : BlockTag L Z → ℝ²) (A1 : BlockTag L Z → ℝ²
        →L[ℝ] ℝ)
    (c1 : BlockTag L Z → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ) (a h : ℝ²) :
    fderiv ℝ (blockModelGraph L Z i S Se Ac cc A1 c1 Bτ cτ) a h (scaleBlockTag L Z) =
        0 := by
  have hd : ∀ t, Differentiable ℝ (modelComponent L Z i S Se Ac cc A1 c1 Bτ cτ t) := fun t
      =>
    (contDiff_modelComponent L Z i S Se Ac cc A1 c1 Bτ cτ t).differentiable (by simp)
  rw [blockModelGraph, DifferentialGeometry.Analysis.fderiv_orthogonalBlocks_apply hd a h (scaleBlockTag L Z)]
  change fderiv ℝ (fun _ : ℝ² => (WithLp.toLp 2 (0, 1) : WithLp 2 (ℝ² × ℝ))) a h = 0
  rw [fderiv_const_apply]
  rfl

end Models

end DifferentialGeometry.Geometry.Collapse
