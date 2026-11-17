module

public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactor
public import DifferentialGeometry.Geometry.Metric.Splitting.SurfaceFactor
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter WithLp Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.ExactSplitting

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "P" => Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ

section FiniteLimit

variable {N W : Type*} [metricN : MetricSpace N] [chartsN : ChartedSpace E3 N]
  [manifoldN : IsManifold 𝓘(ℝ, E3) ∞ N] [metricW : MetricSpace W]

theorem surfaceFactor_of_finite_limit_noncompact [properN : ProperSpace N]
    [connectedN : ConnectedSpace N] (K : ℕ) (hK : 4 ≤ K)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) ((K - 1 : ℕ) : ℕ∞ω) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hRiem : letI _ambientMetric :
        RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x) := ⟨G.toRiemannianMetric⟩
      IsRiemannianManifold 𝓘(ℝ, E3) N)
    (hsec : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E3) x), 0 ≤ G.sectionalCurvature x v w)
    (e : N ≃ᵢ WithLp 2 (ℝ × W)) :
    letI _ambientMetric :
      RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x) := ⟨G.toRiemannianMetric⟩
    let G' := finiteMetricReindex K hK G
    let hr' := DifferentialGeometry.Geometry.ExactSplitting.two_le_finiteOrderReindex K hK
    let hnorm' := finiteMetricReindex_enorm K hK G
    letI := splittingFactorChartedSpace G' hr' hnorm' e
    letI := splittingFactor_isManifold_one G' hr' hnorm' e
    Module.finrank ℝ E3 - Module.finrank ℝ ℝ = 2 ∧
    ConnectedSpace {x : N // (e x).fst = 0} ∧
    (𝓘(ℝ, P)).Boundaryless ∧
    IsManifold 𝓘(ℝ, P) ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2) {x : N // (e x).fst = 0} ∧
    (letI _factorMetric :
        RiemannianBundle (TangentSpace 𝓘(ℝ, P) : {x : N // (e x).fst = 0} → Type _) :=
      ⟨(inducedMetric G' hr' hnorm' e).toRiemannianMetric⟩
     IsRiemannianManifold 𝓘(ℝ, P) {x : N // (e x).fst = 0}) ∧
    (∀ (z : {x : N // (e x).fst = 0}) (v w : TangentSpace 𝓘(ℝ, P) z),
      0 ≤ (inducedMetric G' hr' hnorm' e).sectionalCurvature z v w) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) 𝓘(ℝ, E3) ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2)
      (splittingProductDiffeomorph G' hr' hnorm' e) ∧
    ContMDiff 𝓘(ℝ, E3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2)
      (splittingProductDiffeomorph G' hr' hnorm' e).symm ∧
    (∀ (p : ℝ × {x : N // (e x).fst = 0})
      (v w : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) p),
      G'.inner (splittingProductDiffeomorph G' hr' hnorm' e p)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) 𝓘(ℝ, E3)
          (splittingProductDiffeomorph G' hr' hnorm' e) p v)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) 𝓘(ℝ, E3)
          (splittingProductDiffeomorph G' hr' hnorm' e) p w) =
      inner ℝ v.1 w.1 + (inducedMetric G' hr' hnorm' e).inner p.2 v.2 w.2) := by
  let ambientMetric : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x) :=
    ⟨G.toRiemannianMetric⟩
  let ambientRiemannian : IsRiemannianManifold 𝓘(ℝ, E3) N := hRiem
  exact surfaceFactor_of_exactSplitting_noncompact (finiteMetricReindex K hK G)
    (DifferentialGeometry.Geometry.ExactSplitting.two_le_finiteOrderReindex K hK) (finiteMetricReindex_enorm K hK G) (fun x v w => hsec x v w) e

end FiniteLimit

end DifferentialGeometry.Geometry.Collapse
