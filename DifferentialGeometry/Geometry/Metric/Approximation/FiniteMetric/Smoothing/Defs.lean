module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Riemannian.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing

section ChartCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def chartTransition (p q : M) : E → E := (extChartAt I p) ∘ (extChartAt I q).symm

def transitionDomain (p q : M) : Set E :=
  (extChartAt I q).target ∩ (extChartAt I q).symm ⁻¹' (extChartAt I p).source

end ChartCalculus

section ChartCoefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def chartCoeff {n : ℕ∞ω} (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (p : M) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm y
  let B : E →L[ℝ] E →L[ℝ] ℝ := g.inner ((extChartAt I p).symm y)
  B.bilinearComp D D

end ChartCoefficients

section Gluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def chartPullbackForm (p : M) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (x : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  let D : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I p) x
  let B : E →L[ℝ] E →L[ℝ] ℝ := G (extChartAt I p x)
  B.bilinearComp D D

variable {ι : Type*} [Fintype ι]

def gluedForm (c : ι → M) (ρ : ι → M → ℝ) (G : ι → E → E →L[ℝ] E →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := by
  exact (∑ i, ρ i x • chartPullbackForm (I := I) (c i) (G i) x : E →L[ℝ] E →L[ℝ] ℝ)

end Gluing

end DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
