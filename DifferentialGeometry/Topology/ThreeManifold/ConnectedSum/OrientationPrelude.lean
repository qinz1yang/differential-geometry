module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.SmoothStructure

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff Topology
open Bundle Manifold Set Topology

namespace DifferentialGeometry.Topology
namespace ConnectedSumQuotient

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace csModel M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
variable {N : Type v} [TopologicalSpace N] [ChartedSpace csModel N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
variable (c : BallChart 3 (𝓡 3) M) (d : BallChart 3 (𝓡 3) N)
variable (aD : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem boundaryMap_mem_chart_closedBall (z : csSphere) :
    ((c.boundaryMap z : c.Punctured) : M) ∈ c.chart '' Metric.closedBall 0 1 :=
  ⟨(z : csModel), by simp [Metric.mem_closedBall], rfl⟩

omit [IsManifold (𝓡 3) ∞ M] in
theorem interiorToPunctured_not_mem_chart_closedBall (u : c.interior) :
    ((c.interiorToPunctured u : c.Punctured) : M) ∉ c.chart '' Metric.closedBall 0 1 := by
  rw [← BallChart.mem_interior]
  exact u.2

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem interiorLeft_ne_interiorRight (u : c.interior) (v : d.interior) :
    interiorLeft c d aD u ≠ interiorRight c d aD v := by
  intro h
  obtain ⟨z, hz, -⟩ :=
    (inl_eq_inr_iff c d aD.toHomeomorph (c.interiorToPunctured u) (d.interiorToPunctured v)).mp h
  have h1 : ((c.boundaryMap z : c.Punctured) : M)
      = ((c.interiorToPunctured u : c.Punctured) : M) :=
    congrArg Subtype.val hz
  exact interiorToPunctured_not_mem_chart_closedBall c u
    (h1 ▸ boundaryMap_mem_chart_closedBall c z)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem mem_SeamShell_of_norm_one (z : csSphere) :
    (z : csModel) ∈ SeamShell := by
  rw [SeamShell]
  have h := norm_coe_sphere z
  constructor <;> linarith

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem seamMap_of_unit (z : csSphere) :
    ∃ w : Seam, seamMap c d aD.toHomeomorph w = inl c d aD.toHomeomorph (c.boundaryMap z) := by
  refine ⟨⟨(z : csModel), mem_SeamShell_of_norm_one z⟩, ?_⟩
  have hnorm : ‖((⟨(z : csModel), mem_SeamShell_of_norm_one z⟩ : Seam) : csModel)‖ = 1 :=
    norm_coe_sphere z
  rw [seamMap_of_one_le c d aD.toHomeomorph _ (le_of_eq hnorm.symm),
    seamLeft_eq_of_one_le c d aD.toHomeomorph _ (le_of_eq hnorm.symm)]
  refine congrArg (inl c d aD.toHomeomorph) (Subtype.ext ?_)
  rw [radialMap_seamDir_coe c
      (⟨(z : csModel), mem_SeamShell_of_norm_one z⟩ : Seam) (le_of_eq hnorm.symm),
    BallChart.boundaryMap_val]

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem interior_seam_cover (x : ConnectedSumQuotient c d aD.toHomeomorph) :
    (∃ u, interiorLeft c d aD u = x) ∨ (∃ v, interiorRight c d aD v = x) ∨
      (∃ w : Seam, seamMap c d aD.toHomeomorph w = x) := by
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := jointly_surjective c d aD.toHomeomorph x
  · obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := c.interior_boundary_cover y
    · exact Or.inl ⟨z, rfl⟩
    · exact Or.inr (Or.inr (seamMap_of_unit c d aD z))
  · obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := d.interior_boundary_cover y
    · exact Or.inr (Or.inl ⟨z, rfl⟩)
    · refine Or.inr (Or.inr ?_)
      obtain ⟨w, hw⟩ := seamMap_of_unit c d aD (aD.symm z)
      refine ⟨w, ?_⟩
      rw [hw, boundary_eq c d aD.toHomeomorph (aD.symm z)]
      simp

end ConnectedSumQuotient
end DifferentialGeometry.Topology
