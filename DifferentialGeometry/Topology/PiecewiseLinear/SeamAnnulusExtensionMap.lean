import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.ENat.BigOperators
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.GroupTheory.PushoutI
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.MetricSpace.PartitionOfUnity
import Mathlib.Topology.NatEmbedding
import Mathlib.Topology.Subpath
import DifferentialGeometry.Topology.PiecewiseLinear.BallReplacement
import DifferentialGeometry.Topology.PiecewiseLinear.DiskBoundaryCollar
import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskPair
import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusCollar

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.exists_lateral_map_matching_rim_collars
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {W₀ W₁ : Set (E × ℝ)} {ρ₀ ρ₁ : (E × ℝ) × ℝ → E × ℝ}
    (hρ₀ : IsPLHomeomorphOn ρ₀ (((r '' stdSimplexBoundary 2) ×ˢ {a}) ×ˢ Icc c d) W₀)
    (hρ₁ : IsPLHomeomorphOn ρ₁ (((r '' stdSimplexBoundary 2) ×ˢ {a}) ×ˢ Icc c d) W₁)
    (hzero₀ : ∀ z ∈ (r '' stdSimplexBoundary 2) ×ˢ {a}, ρ₀ (z, c) = z)
    (hzero₁ : ∀ z ∈ (r '' stdSimplexBoundary 2) ×ˢ {a}, ρ₁ (z, c) = z)
    (hW₀A : W₀ ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)
    (hW₁A : W₁ ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)
    (hdis₀ : Disjoint W₀ ((r '' stdSimplexBoundary 2) ×ˢ {b}))
    (hdis₁ : Disjoint W₁ ((r '' stdSimplexBoundary 2) ×ˢ {b})) :
    ∃ F : E × ℝ → E × ℝ,
      IsPLHomeomorphOn F ((r '' stdSimplexBoundary 2) ×ˢ Icc a b)
        ((r '' stdSimplexBoundary 2) ×ˢ Icc a b) ∧
      EqOn F id ((r '' stdSimplexBoundary 2) ×ˢ {a}) ∧
      F '' ((r '' stdSimplexBoundary 2) ×ˢ {b}) = (r '' stdSimplexBoundary 2) ×ˢ {b} ∧
      ∀ z ∈ (r '' stdSimplexBoundary 2) ×ˢ {a}, ∀ t ∈ Icc c d,
        F (ρ₀ (z, t)) = ρ₁ (z, t) := by
  exact exists_lateral_annulus_homeomorph_matching_rim_collars hr hab hcd hρ₀ hρ₁
    hzero₀ hzero₁ hW₀A hW₁A hdis₀ hdis₁

end DifferentialGeometry.Topology.PiecewiseLinear
