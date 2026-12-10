module

public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.Euclidean
public import DifferentialGeometry.Geometry.Connection.ProductAlongCurve

@[expose] public section

noncomputable section

open Bundle Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]
variable {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]

namespace ProductGraph

section Basic

def graphBaseTangent (β : ℝ → M) (x : ℝ) : TangentSpace I (β x) :=
  mfderiv 𝓘(ℝ, ℝ) I β x (1 : TangentSpace 𝓘(ℝ, ℝ) x)

def graphTangent (β : ℝ → M) (f : ℝ → ℝ → F₀) (x t : ℝ) :
    TangentSpace (I.prod 𝓘(ℝ, F₀)) (β x, f x t) :=
  ((graphBaseTangent (I := I) β x : E), deriv (fun y : ℝ => f y t) x)

def graphVelocity (_β : ℝ → M) (f : ℝ → ℝ → F₀) (J : Set ℝ) (x t : ℝ) :
    TangentSpace (I.prod 𝓘(ℝ, F₀)) (_β x, f x t) :=
  ((0 : E), derivWithin (fun s : ℝ => f x s) J t)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] in
theorem graph_mfderiv (β : ℝ → M) (f : ℝ → ℝ → F₀) (x t : ℝ)
    (hβ : MDifferentiableAt 𝓘(ℝ, ℝ) I β x)
    (hf : DifferentiableAt ℝ (fun y : ℝ => f y t) x) :
    mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F₀)) (fun y : ℝ => (β y, f y t)) x (1 : ℝ) =
      graphTangent β f x t := by
  rw [graphTangent, graphBaseTangent, mfderiv_prodMk hβ hf.mdifferentiableAt,
    mfderiv_eq_fderiv]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] in
theorem graph_mfderivWithin (β : ℝ → M) (f : ℝ → ℝ → F₀) (J : Set ℝ) (x t : ℝ)
    (hJ : UniqueDiffWithinAt ℝ J t)
    (hf : DifferentiableWithinAt ℝ (fun s : ℝ => f x s) J t) :
    mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F₀))
      (fun s : ℝ => (β x, f x s)) J t (1 : ℝ) =
        graphVelocity β f J x t := by
  rw [graphVelocity, mfderivWithin_prodMk mdifferentiableWithinAt_const
    hf.mdifferentiableWithinAt hJ.uniqueMDiffWithinAt, mfderivWithin_const,
    mfderivWithin_eq_fderivWithin]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] in
theorem graph_mfderiv_ne_zero (β : ℝ → M) (f : ℝ → ℝ → F₀) (x t : ℝ)
    (hβ : MDifferentiableAt 𝓘(ℝ, ℝ) I β x)
    (hf : DifferentiableAt ℝ (fun y : ℝ => f y t) x)
    (hbase : graphBaseTangent (I := I) β x ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F₀)) (fun y : ℝ => (β y, f y t)) x (1 : ℝ) ≠ 0 := by
  rw [graph_mfderiv β f x t hβ hf]
  intro hzero
  exact hbase (congrArg Prod.fst hzero)

end Basic

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def graphSpeed (g : SmoothRiemannianMetric I M) (β : ℝ → M) (f : ℝ → ℝ → F)
    (x t : ℝ) : ℝ :=
  Real.sqrt ((g.prod (J := 𝓘(ℝ, F)) (euclideanMetric (E := F))).inner (β x, f x t)
    (graphTangent β f x t) (graphTangent β f x t))

def graphDx (g : SmoothRiemannianMetric I M) (β : ℝ → M) (f : ℝ → ℝ → F)
    (x t : ℝ) : TangentSpace (I.prod 𝓘(ℝ, F)) (β x, f x t) :=
  ((covDerivAlong g β (fun y : ℝ => graphBaseTangent (I := I) β y) x : E),
    deriv (deriv (fun y : ℝ => f y t)) x)

omit [BoundarylessManifold I M] in
theorem graph_speed_sq (g : SmoothRiemannianMetric I M) (β : ℝ → M) (f : ℝ → ℝ → F)
    (x t : ℝ) :
    graphSpeed g β f x t ^ 2 =
      g.inner (β x) (graphBaseTangent (I := I) β x)
          (graphBaseTangent (I := I) β x) +
        ‖deriv (fun y : ℝ => f y t) x‖ ^ 2 := by
  rw [graphSpeed, Real.sq_sqrt (metric_inner_self_nonneg
    (g.prod (J := 𝓘(ℝ, F)) (euclideanMetric (E := F))) (β x, f x t)
    (graphTangent β f x t))]
  erw [graphTangent,
    SmoothRiemannianMetric.prod_inner (I := I) (J := 𝓘(ℝ, F)) (M := M) (N := F),
    euclideanMetric_inner]
  change g.inner (β x) (graphBaseTangent (I := I) β x)
      (graphBaseTangent (I := I) β x) +
    inner ℝ (deriv (fun y : ℝ => f y t) x) (deriv (fun y : ℝ => f y t) x) =
      g.inner (β x) (graphBaseTangent (I := I) β x)
          (graphBaseTangent (I := I) β x) +
        ‖deriv (fun y : ℝ => f y t) x‖ ^ 2
  rw [real_inner_self_eq_norm_sq]

theorem graph_covDerivAlong (g : SmoothRiemannianMetric I M) (β : ℝ → M)
    (f : ℝ → ℝ → F) (x t : ℝ)
    (hXb : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun y : ℝ => (⟨β y, graphBaseTangent (I := I) β y⟩ : TangentBundle I M)) x)
    (hXf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F).tangent
      (fun y : ℝ => (⟨f y t, deriv (fun z : ℝ => f z t) y⟩ :
        TangentBundle 𝓘(ℝ, F) F)) x) :
    covDerivAlong (g.prod (J := 𝓘(ℝ, F)) (euclideanMetric (E := F))) (fun y : ℝ => (β y, f y t))
      (fun y : ℝ => graphTangent β f y t) x = graphDx g β f x t := by
  rw [graphDx]
  change covDerivAlong (g.prod (J := 𝓘(ℝ, F)) (euclideanMetric (E := F))) (fun y : ℝ => (β y, f y t))
    (fun y : ℝ => ((graphBaseTangent (I := I) β y : E),
      deriv (fun z : ℝ => f z t) y)) x = _
  erw [covDerivAlong_prod (I := I) (I' := 𝓘(ℝ, F)) (M := M) (N := F) g (euclideanMetric (E := F))
    (fun y : ℝ => β y) (fun y : ℝ => f y t)
    (fun y : ℝ => graphBaseTangent (I := I) β y)
    (fun y : ℝ => deriv (fun z : ℝ => f z t) y) x hXb hXf]
  erw [ParallelTransport.Derivative.covDerivAlong_euclideanMetric_eq_deriv]
  rfl

end ProductGraph

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [BoundarylessManifold I M] in
theorem graph_curveShortening_equation_iff
    (g : SmoothRiemannianMetric I M) (β : ℝ → M) (f : ℝ → ℝ → F)
    {J : Set ℝ} (x t : ℝ) (hJ : UniqueDiffWithinAt ℝ J t)
    (hf : DifferentiableWithinAt ℝ (fun s : ℝ => f x s) J t)
    (hbase : covDerivAlong g β (fun y : ℝ => ProductGraph.graphBaseTangent (I := I) β y) x = 0)
    (hunit : g.inner (β x) (ProductGraph.graphBaseTangent (I := I) β x)
      (ProductGraph.graphBaseTangent (I := I) β x) = 1) :
    (mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s : ℝ => (β x, f x s)) J t (1 : ℝ) =
        ProductGraph.graphSpeed g β f x t ^ (-2 : ℤ) •
          ProductGraph.graphDx g β f x t) ↔
      derivWithin (f x) J t =
        (1 + ‖deriv (fun y : ℝ => f y t) x‖ ^ 2)⁻¹ •
          deriv (deriv (fun y : ℝ => f y t)) x := by
  rw [ProductGraph.graph_mfderivWithin β f J x t hJ hf, zpow_neg, zpow_ofNat,
    ProductGraph.graph_speed_sq, hunit, ProductGraph.graphDx, hbase]
  change (0, derivWithin (f x) J t) =
    ((1 + ‖deriv (fun y : ℝ => f y t) x‖ ^ 2)⁻¹ • (0 : E),
      (1 + ‖deriv (fun y : ℝ => f y t) x‖ ^ 2)⁻¹ •
        deriv (deriv (fun y : ℝ => f y t)) x) ↔ _
  simp only [smul_zero, Prod.mk.injEq, true_and]

end DifferentialGeometry
