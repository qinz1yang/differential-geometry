module

public import DifferentialGeometry.Geometry.MinimalSurface.Stability
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen

@[expose] public section

set_option autoImplicit false
noncomputable section


open Bundle Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Topology
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold _root_.Topology BigOperators

namespace DifferentialGeometry.Geometry

open _root_.DifferentialGeometry.Geometry.Riemannian Riemannian.CovariantDerivativeAlong

private local instance (N : TopologicalSpace.Opens ℂ) : MeasurableSpace N := borel N
private local instance (N : TopologicalSpace.Opens ℂ) : BorelSpace N := ⟨rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem contMDiffOn_normalSection (N : TopologicalSpace.Opens ℂ) (U : ℂ → M)
    (ν : ∀ q : N, TangentSpace 𝓘(ℝ, E) (U q))
    (hν : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, E).tangent) ∞
      (fun q : N => (⟨U q, ν q⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (φ : N → ℝ) (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ)
    (Wsec : ∀ q : ℂ, TangentSpace 𝓘(ℝ, E) (U q))
    (hW_eq : ∀ q : N, (Wsec q : E) = φ q • (ν q : E)) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q : ℂ => (⟨U q, Wsec q⟩ : TangentBundle 𝓘(ℝ, E) M)) (N : Set ℂ) := by
  have hsub : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q : N => (⟨U q, Wsec q⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
    have h := (contMDiff_tangent_scaling (I := 𝓘(ℝ, E)) (M := M) (n := ∞)).comp
      (hφ.prodMk hν)
    refine h.congr ?_
    intro q
    simp only [Function.comp_apply]
    exact congrArg (fun v : E => (⟨U q, v⟩ : TangentBundle 𝓘(ℝ, E) M)) (hW_eq q)
  intro z hz
  exact (contMDiffAt_subtype_iff (U := N)
    (f := fun q : ℂ => (⟨U q, Wsec q⟩ : TangentBundle 𝓘(ℝ, E) M))
    |>.mp (hsub.contMDiffAt (x := (⟨z, hz⟩ : N)))).contMDiffWithinAt

end DifferentialGeometry.Geometry
