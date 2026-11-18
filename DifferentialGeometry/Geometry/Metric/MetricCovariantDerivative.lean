module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Differentiability.Cotangent
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric

open _root_.Bundle Filter
open scoped Manifold ContDiff BigOperators _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

variable {Idx : Type} [Fintype Idx] [DecidableEq Idx]
variable {u : Set M}

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metricInner_mdiffAt
    (g : SmoothRiemannianMetric I M)
    {Y Z : Π b : M, TangentSpace I b}
    (hY : ContMDiff I (I.prod 𝓘(Real, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun x : M => TangentSpace I x) b (Y b)))
    (hZ : ContMDiff I (I.prod 𝓘(Real, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun x : M => TangentSpace I x) b (Z b)))
    (x : M) :
    MDifferentiableAt I 𝓘(Real, Real) (fun b : M => g.inner b (Y b) (Z b)) x := by
  have hg : ContMDiff I (I.prod 𝓘(Real, E →L[Real] E →L[Real] Real)) ∞
      (fun b : M => TotalSpace.mk' (E →L[Real] E →L[Real] Real)
        (E := fun x : M => TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real) b
        (g.inner b)) := g.contMDiff
  have hgY : ContMDiff I (I.prod 𝓘(Real, E →L[Real] Real)) ∞
      (fun b : M => TotalSpace.mk' (E →L[Real] Real)
        (E := fun x : M => TangentSpace I x →L[Real] Real) b (g.inner b (Y b))) :=
    ContMDiff.clm_bundle_apply
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x →L[Real] Real)
      (b := fun b : M => b)
      (ϕ := fun b => g.inner b) (v := fun b => Y b) hg hY
  exact ((DifferentialGeometry.Geometry.Connection.cotangentCov_pairing_contMDiff hgY hZ)
    x).mdifferentiableAt (by simp)

end DifferentialGeometry.Geometry.Metric
