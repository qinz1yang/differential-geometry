module

public import DifferentialGeometry.Geometry.Boundary.Metric.Induced
public import DifferentialGeometry.Geometry.Operator.Laplacian.Basic

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Operator
namespace WithBoundary

open DifferentialGeometry.Geometry.Boundary.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]


def boundaryLaplacian
    [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M)
    {f : BoundaryManifold I M → ℝ}
    (hf : ContMDiff hI.boundaryI 𝓘(ℝ, ℝ) ∞ f) :
    BoundaryManifold I M → ℝ :=
  ΔG (I := hI.boundaryI) (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric (I := I) (M := M) g) ⟨_, hf⟩

omit [FiniteDimensional ℝ E] in
@[simp] lemma boundaryLaplacian_def
    [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] [IsManifold I ∞ M] (g : SmoothRiemannianMetric I M)
    {f : BoundaryManifold I M → ℝ}
    (hf : ContMDiff hI.boundaryI 𝓘(ℝ, ℝ) ∞ f)
    (x : BoundaryManifold I M) :
    boundaryLaplacian (I := I) (M := M) g hf x =
      ΔG (I := hI.boundaryI) (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric (I := I) (M := M) g) ⟨_, hf⟩ x := rfl

omit [FiniteDimensional ℝ E] in
theorem boundaryLaplacian_contMDiff
    [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M)
    {f : BoundaryManifold I M → ℝ}
    (hf : ContMDiff hI.boundaryI 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff hI.boundaryI 𝓘(ℝ, ℝ) ∞
      (boundaryLaplacian (I := I) (M := M) g hf) :=
  Δ_g_contMDiff (I := hI.boundaryI) (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric (I := I) (M := M) g) ⟨_, hf⟩

omit [FiniteDimensional ℝ E] in
theorem boundaryLaplacian_add
    [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] [IsManifold I ∞ M] (g : SmoothRiemannianMetric I M)
    {f h : BoundaryManifold I M → ℝ}
    (hf : ContMDiff hI.boundaryI 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff hI.boundaryI 𝓘(ℝ, ℝ) ∞ h)
    (x : BoundaryManifold I M) :
    boundaryLaplacian (I := I) (M := M) g (hf.add hh) x =
      boundaryLaplacian (I := I) (M := M) g hf x +
        boundaryLaplacian (I := I) (M := M) g hh x :=
  Δ_g_add (I := hI.boundaryI) (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric (I := I) (M := M) g) ⟨_, hf⟩ ⟨_, hh⟩ x

omit [FiniteDimensional ℝ E] in
theorem boundaryLaplacian_const
    [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] [IsManifold I ∞ M] (g : SmoothRiemannianMetric I M) (c : ℝ)
    (x : BoundaryManifold I M) :
    boundaryLaplacian (I := I) (M := M) g
      (contMDiff_const : ContMDiff hI.boundaryI 𝓘(ℝ, ℝ) ∞
        (fun _ : BoundaryManifold I M => c)) x = 0 :=
  Δ_g_const (I := hI.boundaryI) (DifferentialGeometry.Geometry.Boundary.Metric.inducedMetric (I := I) (M := M) g) c x

omit [FiniteDimensional ℝ E] in
theorem boundaryLaplacian_eq_zero_of_boundaryless
    [I.Boundaryless] [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] [IsManifold I ∞ M] (g : SmoothRiemannianMetric I M)
    {f : BoundaryManifold I M → ℝ}
    (hf : ContMDiff hI.boundaryI 𝓘(ℝ, ℝ) ∞ f) :
    boundaryLaplacian (I := I) (M := M) g hf = 0 := by
  have : IsEmpty hI.boundaryH :=
    DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryH_isEmpty_of_boundaryless I
  have : IsEmpty (BoundaryManifold I M) :=
    BoundaryManifold.isEmpty_of_isEmpty_boundaryH (I := I)
  funext x
  exact (IsEmpty.false x).elim

end WithBoundary
end Operator
end Geometry
end DifferentialGeometry
