module

public import DifferentialGeometry.Geometry.Curvature.NegTraceRicci

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M]

theorem neg_trace_ricci_le_of_scalar_lower
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) (hdim : Module.finrank ℝ E = 3)
    {ρ : ℝ} (hρ : ρ ≤ metricScalarAt (I := 𝓘(ℝ, E)) g x)
    (v w : TangentSpace 𝓘(ℝ, E) x)
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1) (hvw : g.inner x v w = 0)
    (II : TangentSpace 𝓘(ℝ, E) x → TangentSpace 𝓘(ℝ, E) x → ℝ)
    (hsym : II v w = II w v) (htr : II v v + II w w = 0) :
    -(ricciTensor (I := 𝓘(ℝ, E)) g x v v + ricciTensor (I := 𝓘(ℝ, E)) g x w w) ≤
      -(ρ / 2) -
        (sectionalCurvature (I := 𝓘(ℝ, E)) g x v w + (II v v * II w w - II v w * II w v)) := by
  exact le_trans (neg_trace_ricci_le g x hdim v w hv hw hvw II hsym htr)
    (sub_le_sub_right (neg_le_neg (div_le_div_of_nonneg_right hρ zero_le_two)) _)

theorem diskMap_neg_ricci_trace_le_of_scalar_lower
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hdim : Module.finrank ℝ E = 3)
    {U : ℂ → M} {z : ℂ} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hconf : ∀ q ∈ s, DiskMapConformalAt g U q)
    (hharm : ∀ q ∈ s, diskMapTension g U q = 0)
    (hz : z ∈ s) (ha : 0 < diskMapConformalCoefficient g U z)
    {ρ : ℝ} (hρ : ρ ≤ metricScalarAt (I := 𝓘(ℝ, E)) g (U z)) :
    -(ricciTensor (I := 𝓘(ℝ, E)) g (U z) (diskMapPartial U z 1) (diskMapPartial U z 1) +
        ricciTensor (I := 𝓘(ℝ, E)) g (U z) (diskMapPartial U z Complex.I)
          (diskMapPartial U z Complex.I)) ≤
      -(ρ * diskMapConformalCoefficient g U z / 2) -
        (-(1 / 2 : ℝ) *
          Laplacian.laplacian (fun q => Real.log (diskMapConformalCoefficient g U q)) z) := by
  have hmul := mul_le_mul_of_nonneg_right hρ ha.le
  exact le_trans (diskMap_neg_ricci_trace_le g hdim hs hU hconf hharm hz ha)
    (sub_le_sub_right (neg_le_neg (div_le_div_of_nonneg_right hmul zero_le_two)) _)

end DifferentialGeometry.Geometry
