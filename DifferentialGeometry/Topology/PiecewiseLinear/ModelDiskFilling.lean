module

public import Mathlib.Algebra.Homology.Augment
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.NatEmbedding
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellPullback

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.invFunOn_disk_filling_data {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) {A Ab C D F J : Set M}
    (hA : IsPLCellOn 3 A Ab) (hAP : A ⊆ u '' P)
    (hC : IsPLCellOn 3 C (D ∪ F)) (hCP : C ⊆ u '' P)
    (hD : IsPLCellOn 2 D J) (hF : IsPLCellOn 2 F J)
    (hmeet : Ab ∩ C = F) (htrace : D ∩ Ab = J) :
    let τ := Function.invFunOn u P
    IsPLSphere 2 (τ '' Ab) ∧ IsPLBall 3 (τ '' C) ∧
      IsPLBall 2 ((τ '' Ab) ∩ (τ '' C)) ∧
      (τ '' Ab) ∩ (τ '' C) ⊆ frontier (τ '' C) ∧
      closure (frontier (τ '' C) \ (τ '' Ab)) = τ '' D := by
  let τ := Function.invFunOn u P
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτi : InjOn τ (u '' P) := by
    intro x hx y hy hxy
    rw [← hright hx, ← hright hy, hxy]
  have hAbP : Ab ⊆ u '' P := hA.boundary_subset.trans hAP
  have hDP : D ⊆ u '' P := (subset_union_left.trans hC.boundary_subset).trans hCP
  have hFP : F ⊆ u '' P := (subset_union_right.trans hC.boundary_subset).trans hCP
  obtain ⟨a, ha, haB⟩ := hA.exists_isPLHomeomorphOn_invFunOn hu hAP
  obtain ⟨c, hc, hcB⟩ := hC.exists_isPLHomeomorphOn_invFunOn hu hCP
  obtain ⟨d, hd, hdB⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu hDP
  obtain ⟨f, hf, -⟩ := hF.exists_isPLHomeomorphOn_invFunOn hu hFP
  have hCfront : frontier (τ '' C) = (τ '' D) ∪ (τ '' F) := by
    rw [← hc.image_stdSimplexBoundary_eq_frontier, ← hcB, image_union]
  have hmeet' : (τ '' Ab) ∩ (τ '' C) = τ '' F := by
    rw [← hτi.image_inter hAbP hCP, hmeet]
  have htrace' : (τ '' D) ∩ (τ '' Ab) = τ '' J := by
    rw [← hτi.image_inter hDP hAbP, htrace]
  have hFAb : τ '' F ⊆ τ '' Ab := image_mono (hmeet ▸ inter_subset_left)
  refine ⟨haB.symm ▸ ha.isPLSphere_image_stdSimplexBoundary, ⟨c, hc⟩,
    hmeet'.symm ▸ (show IsPLBall 2 (τ '' F) from ⟨f, hf⟩), ?_, ?_⟩
  · rw [hmeet', hCfront]
    exact subset_union_right
  · have hdiff : frontier (τ '' C) \ (τ '' Ab) = (τ '' D) \ (τ '' J) := by
      rw [hCfront]
      ext x
      constructor
      · rintro ⟨hxD | hxF, hxAb⟩
        · exact ⟨hxD, fun hxJ => hxAb (htrace'.superset hxJ).2⟩
        · exact (hxAb (hFAb hxF)).elim
      · rintro ⟨hxD, hxJ⟩
        exact ⟨Or.inl hxD, fun hxAb => hxJ (htrace'.subset ⟨hxD, hxAb⟩)⟩
    rw [hdiff, hdB]
    exact hd.closure_sdiff_image_stdSimplexBoundary

end DifferentialGeometry.Topology.PiecewiseLinear
