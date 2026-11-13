module

public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactor
public import DifferentialGeometry.Topology.Manifold.LinearModelChange
public import DifferentialGeometry.Topology.Manifold.SmoothCarrier.DerivativeOrders
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter WithLp Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.ExactSplitting DifferentialGeometry.Manifold
  DifferentialGeometry.Topology.Manifold

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "P" => Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - Module.finrank ℝ ℝ) → ℝ

theorem finrank_splittingSurfaceModel_eq :
    Module.finrank ℝ P = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [Module.finrank_fin_fun, finrank_euclidean_three_sub_one, finrank_euclideanSpace_fin]

def splittingSurfaceModelEquiv : P ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearEquiv.ofFinrankEq finrank_splittingSurfaceModel_eq

theorem withTop_natCast_add_two (k : ℕ) : (((k : ℕ∞) : ℕ∞ω) + 2) = ((k + 2 : ℕ) : ℕ∞ω) := by
  push_cast
  rfl

theorem withTop_natCast_add_one (k : ℕ) : (((k : ℕ∞) : ℕ∞ω) + 1) = ((k + 1 : ℕ) : ℕ∞ω) := by
  push_cast
  rfl

universe u

def inducedMetricNat {N W : Type u} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N] [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [MetricSpace W] {k : ℕ}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) (((k : ℕ∞) : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hk : 2 ≤ (k : ℕ∞))
    (hnorm : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E3) x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x v v)))
    (e : N ≃ᵢ WithLp 2 (ℝ × W)) :
    letI := splittingFactorChartedSpace G hk hnorm e
    letI := splittingFactor_isManifold_one G hk hnorm e
    ContMDiffRiemannianMetric 𝓘(ℝ, P) ((k + 1 : ℕ) : ℕ∞ω) P
      (TangentSpace 𝓘(ℝ, P) : {x : N // (e x).fst = 0} → Type _) :=
  letI := splittingFactorChartedSpace G hk hnorm e
  letI := splittingFactor_isManifold_one G hk hnorm e
  { inducedMetric G hk hnorm e with
    contMDiff := withTop_natCast_add_one k ▸ (inducedMetric G hk hnorm e).contMDiff }

theorem inducedMetricNat_inner {N W : Type u} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N] [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [MetricSpace W] {k : ℕ}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) (((k : ℕ∞) : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hk : 2 ≤ (k : ℕ∞))
    (hnorm : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E3) x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x v v)))
    (e : N ≃ᵢ WithLp 2 (ℝ × W)) :
    letI := splittingFactorChartedSpace G hk hnorm e
    letI := splittingFactor_isManifold_one G hk hnorm e
    ∀ z, (inducedMetricNat G hk hnorm e).inner z = (inducedMetric G hk hnorm e).inner z :=
  fun _ => rfl

end DifferentialGeometry.Geometry.Collapse
