module

public import DifferentialGeometry.Geometry.MinimalSurface.Curvature.DiskFullJacobiPotential

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff _root_.Topology BigOperators

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem exists_smooth_full_jacobi_potential_of_zero_mean_curvature
    (N : TopologicalSpace.Opens ℂ) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hdim : Module.finrank ℝ E = 3) (U : ℂ → M)
    (hU : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun q : N => U q))
    (hi : ∀ q : N, Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : N => U p) q))
    (ν : ∀ q : N, TangentSpace 𝓘(ℝ, E) (U q))
    (hν : ContMDiff 𝓘(ℝ, ℂ) ((𝓘(ℝ, E)).tangent) ∞
      (fun q : N => (⟨U q, ν q⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hunit : ∀ q : N, g.inner (U q) (ν q) (ν q) = 1)
    (hnormal : ∀ (q : N) (v : TangentSpace 𝓘(ℝ, ℂ) q),
      g.inner (U q) (ν q)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : N => U p) q v) = 0)
    (hmean : ∀ (q : N) (b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) q)),
      (∀ i j, (g.pullback (fun p : N => U p) hU hi).inner q (b i) (b j) =
        if i = j then 1 else 0) →
      ∑ i : Fin 2, secondFundamentalFormAmbientAt
        (g.pullback (fun p : N => U p) hU hi) g (fun p : N => U p)
        q (b i) (b i) = 0) :
    let gN := g.pullback (fun q : N => U q) hU hi
    ∃ VJ : C^∞⟮𝓘(ℝ, ℂ), N; ℝ⟯,
      (∀ q : N, VJ q = scalarCurv gN q - scalarCurv g (U q) +
        ricciTensor g (U q) (ν q) (ν q)) ∧
      (∀ (q : N) (b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) q)),
        (∀ i j, gN.inner q (b i) (b j) = if i = j then 1 else 0) →
        let II := secondFundamentalFormAmbientAt gN g (fun p : N => U p) q
        VJ q = metricScalarAt gN q / 2 -
          (metricScalarAt g (U q) +
            ∑ i : Fin 2, ∑ j : Fin 2,
              g.inner (U q) (II (b i) (b j)) (II (b i) (b j))) / 2) ∧
      ∀ q : N, VJ q ≤ scalarCurv gN q / 2 - scalarCurv g (U q) / 2 :=
  exists_smooth_full_jacobi_potential_of_zero_mean_curvature_complex
    N g hdim U hU hi ν hν hunit hnormal hmean

end DifferentialGeometry.Geometry
