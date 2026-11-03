module

public import Mathlib.Topology.Homotopy.Path
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import DifferentialGeometry.Topology.Engulfing.Newman.Data.NewmanGlobalData
public import DifferentialGeometry.Topology.Engulfing.Newman.Induction.NewmanInduction
public import DifferentialGeometry.Topology.Homotopy.PathConnected

@[expose] public section

namespace DifferentialGeometry.Topology.Engulfing

open Set Metric _root_.Geometry _root_.Topology
open scoped ContinuousMap

variable {M : Type*} [TopologicalSpace M]

structure NewmanConnectivity (M : Type*) [TopologicalSpace M] (U : Set M) (p : ℕ) : Prop where
  nonempty : U.Nonempty
  ambient : ∀ k : ℕ, k ≤ p →
    ∀ f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, M), f.Nullhomotopic
  inside : ∀ k : ℕ, k + 1 ≤ p →
    ∀ f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, U), f.Nullhomotopic

theorem NewmanConnectivity.image {U : Set M} {p : ℕ}
    (h : NewmanConnectivity M U p) (e : M ≃ₜ M) : NewmanConnectivity M (e '' U) p := by
  refine ⟨h.nonempty.image e, h.ambient, ?_⟩
  intro k hk f
  let q := e.image U
  let qf : C(U, e '' U) := ⟨q, q.continuous⟩
  let qi : C(e '' U, U) := ⟨q.symm, q.symm.continuous⟩
  have hnull := (h.inside k hk (qi.comp f)).comp_right qf
  have heq : qf.comp (qi.comp f) = f := by
    ext x
    exact congrArg Subtype.val (q.apply_symm_apply (f x))
  rwa [heq] at hnull

theorem NewmanConnectivity.mono {U : Set M} {p r : ℕ}
    (h : NewmanConnectivity M U p) (hrp : r ≤ p) : NewmanConnectivity M U r :=
  ⟨h.nonempty, fun k hk => h.ambient k (hk.trans hrp),
    fun k hk => h.inside k (hk.trans hrp)⟩

theorem NewmanConnectivity.pathConnectedSpace {U : Set M} {p : ℕ}
    (h : NewmanConnectivity M U p) : PathConnectedSpace M := by
  have : Nonempty M := h.nonempty.to_subtype.map Subtype.val
  exact pathConnectedSpace_of_nullhomotopic_sphere_zero (h.ambient 0 (Nat.zero_le p))

section Problem

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace M]

structure NewmanProblem (n p q : ℕ) where
  source : SimplicialComplex ℝ E
  fixed : SimplicialComplex ℝ E
  target : SimplicialComplex ℝ E
  source_finite : source.faces.Finite
  fixed_subcomplex : fixed.faces ⊆ source.faces
  target_subcomplex : target.faces ⊆ source.faces
  source_dimension : ∀ s ∈ source.faces, s.card ≤ p + 2
  target_dimension : ∀ s ∈ target.faces, s.card ≤ p + 1
  map : C(source.space, M)
  fixed_injective : InjOn map (Subtype.val ⁻¹' fixed.space)
  obstacle : Set M
  openSet : Set M
  obstacle_closed : IsClosed obstacle
  open_openSet : IsOpen openSet
  obstacle_subset : obstacle ⊆ openSet
  localData : hasAdaptedPiecewiseLinearCharts source fixed map obstacle n p
  codimension : p + 3 ≤ n
  connectivity : NewmanConnectivity M openSet p
  decomposition : engulfingDecomposition source target map openSet q

variable {E M}

def NewmanProblem.conclusion {n p q : ℕ} (P : NewmanProblem E M n p q) (ε : ℝ) : Prop :=
  newmanConclusion P.source P.fixed P.target P.map P.obstacle P.openSet ε

end Problem

variable (M : Type*) [MetricSpace M]

def relativeNewmanAt (n p q : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ P : NewmanProblem E M n p q, ∀ ε : ℝ, 0 < ε → P.conclusion ε

theorem relativeNewmanAt_zero (n p : ℕ) : relativeNewmanAt M n p 0 := by
  intro E _ _ _ P ε hε
  exact newmanConclusion_of_zero_complexity P.source P.fixed P.target P.map
    P.obstacle_subset P.decomposition.to_outsideDimension hε

def singleSimplexNewmanAt (n p q : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ P : NewmanProblem E M n p (q + 1), ∀ s : Finset E,
      s ∈ P.target.faces → s.card = q + 1 →
      (∀ t ∈ P.target.faces, t ≠ s →
        ∀ x : P.source.space, x.1 ∈ convexHull ℝ (t : Set E) → P.map x ∈ P.openSet) →
      Disjoint (P.map '' (Subtype.val ⁻¹' convexHull ℝ (s : Set E))) P.obstacle →
      ∀ ε : ℝ, 0 < ε → P.conclusion ε

theorem singleSimplexNewmanAt_of_lt {n p q : ℕ} (hpq : p < q) :
    singleSimplexNewmanAt M n p q := by
  intro E _ _ _ P s hs hcard
  have hdim := P.target_dimension s hs
  omega

end DifferentialGeometry.Topology.Engulfing
