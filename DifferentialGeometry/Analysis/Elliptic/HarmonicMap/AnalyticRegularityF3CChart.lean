import DifferentialGeometry.Geometry.Analytic.ChristoffelBridgeF3A
import DifferentialGeometry.Geometry.HarmonicMap.ConformalSource
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
import DifferentialGeometry.Topology.Morse.Strip.Foundations.RelativePerturbation
import DifferentialGeometry.Geometry.HarmonicMap.ChartTension

set_option autoImplicit false

noncomputable section

open Set Filter Manifold Finset
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Analysis.Elliptic.HarmonicMap

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Analytic

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

open DifferentialGeometry.Geometry.Riemannian.Geodesic DifferentialGeometry.Tensor.Coordinates
  DifferentialGeometry.Geometry.Operator _root_.InnerProductSpace in
theorem laplacian_chart_eq_christoffelBilin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (b : Module.Basis ι ℝ E) {U : ℂ → M}
    {z : ℂ} (hU : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U z) (hsrc : U z ∈ e.source)
    (hτ : diskMapTension G U z = 0) :
    Laplacian.laplacian (e ∘ U) z =
      -(christoffelBilin G e b (e (U z)) (fderiv ℝ (e ∘ U) z 1) (fderiv ℝ (e ∘ U) z 1) +
        christoffelBilin G e b (e (U z)) (fderiv ℝ (e ∘ U) z Complex.I)
          (fderiv ℝ (e ∘ U) z Complex.I)) :=
  DifferentialGeometry.Geometry.HarmonicMap.laplacian_chart_eq_christoffelBilin
    G he b hU hsrc hτ

open DifferentialGeometry.Topology in
theorem laplacian_chart_eq_of_isMorreyDisk {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : IsMorreyDisk G γ u) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (b : Module.Basis ι ℝ E) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hsrc : diskExtension u z ∈ e.source) :
    Laplacian.laplacian (e ∘ diskExtension u) z =
      -(christoffelBilin G e b (e (diskExtension u z))
          (fderiv ℝ (e ∘ diskExtension u) z 1) (fderiv ℝ (e ∘ diskExtension u) z 1) +
        christoffelBilin G e b (e (diskExtension u z))
          (fderiv ℝ (e ∘ diskExtension u) z Complex.I)
          (fderiv ℝ (e ∘ diskExtension u) z Complex.I)) :=
  DifferentialGeometry.Geometry.HarmonicMap.laplacian_chart_eq_christoffelBilin G he b
    (hu.smoothInterior.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)) hsrc (hu.harmonic z hz)

end DifferentialGeometry.Analysis.Elliptic.HarmonicMap
