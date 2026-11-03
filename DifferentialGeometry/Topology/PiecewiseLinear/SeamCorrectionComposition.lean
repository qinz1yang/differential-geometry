module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.PartitionOfUnity
public import Mathlib.Topology.NatEmbedding
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPath
public import DifferentialGeometry.Topology.PiecewiseLinear.Product

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem ContinuousWithinAt.exists_symmetric_interval_mapsTo
    {A : Type*} [TopologicalSpace A] {γ : ℝ → A} {B N : Set A} {d : ℝ}
    (hd : 0 < d) (hγ : ContinuousWithinAt γ (Icc (-d) d) 0)
    (hB : MapsTo γ (Icc (-d) d) B) (hN : N ∈ 𝓝[B] (γ 0)) :
    ∃ e : ℝ, 0 < e ∧ e ≤ d ∧ MapsTo γ (Icc (-e) e) N := by
  have hpre := (hγ.tendsto_nhdsWithin hB) hN
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds (by linarith : -d < 0) hd)] at hpre
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨min d (r / 2), lt_min hd (by linarith), min_le_left _ _, ?_⟩
  intro t ht
  apply hrN
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  have he := min_le_right d (r / 2)
  constructor <;> linarith [ht.1, ht.2]

theorem exists_short_seam_matching_after_uniform_circle_correction
    {A Q E : Type*} [TopologicalSpace A]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set Q} {R W : Set E} {B N : Set A} {d : ℝ} (hd : 0 < d)
    {κ : Q × A → E} {γ : ℝ → A} {ρ : Q × ℝ → E} {H₀ H₁ : E → E} {ν : Q → Q}
    (hγ : ContinuousWithinAt γ (Icc (-d) d) 0) (hB : MapsTo γ (Icc (-d) d) B)
    (hN : N ∈ 𝓝[B] (γ 0)) (hH₀ : IsPLHomeomorphOn H₀ R R)
    (hH₁ : IsPLHomeomorphOn H₁ R R) (hν : IsPLHomeomorphOn ν C C)
    (hρ : IsPLHomeomorphOn ρ (C ×ˢ Icc (-d) d) W)
    (hmatch : ∀ z ∈ C, ∀ t ∈ Icc (-d) d, H₀ (κ (z, γ t)) = ρ (z, t))
    (hact : ∀ z ∈ C, ∀ p ∈ N, H₁ (H₀ (κ (z, p))) = H₀ (κ (ν z, p))) :
    ∃ e : ℝ, 0 < e ∧ e ≤ d ∧ IsPLHomeomorphOn (H₁ ∘ H₀) R R ∧
      IsPLHomeomorphOn (ρ ∘ Prod.map ν id) (C ×ˢ Icc (-d) d) W ∧
      (∀ z ∈ C, ∀ t ∈ Icc (-e) e, (H₁ ∘ H₀) (κ (z, γ t)) = ρ (ν z, t)) ∧
      ∀ T : Set ℝ, (ρ ∘ Prod.map ν id) '' (C ×ˢ T) = ρ '' (C ×ˢ T) := by
  obtain ⟨e, he, hed, heN⟩ :=
    ContinuousWithinAt.exists_symmetric_interval_mapsTo hd hγ hB hN
  refine ⟨e, he, hed, hH₀.trans hH₁,
    (hν.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hρ, ?_, ?_⟩
  · intro z hz t ht
    exact (hact z hz (γ t) (heN ht)).trans
      (hmatch (ν z) (hν.bijOn.mapsTo hz) t
        (Icc_subset_Icc (neg_le_neg hed) hed ht))
  · intro T
    rw [image_comp, prodMap_image_prod, hν.image_eq, image_id]

end DifferentialGeometry.Topology.PiecewiseLinear
