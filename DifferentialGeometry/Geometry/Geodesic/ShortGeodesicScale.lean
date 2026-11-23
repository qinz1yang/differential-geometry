module

public import DifferentialGeometry.Geometry.Hyperbolic.Cusp.Defs
public import DifferentialGeometry.Topology.LoopSpace.CircleDegree
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Geodesic.MetricScaling
public import DifferentialGeometry.Geometry.Metric.WarpedProduct.Exponential

@[expose] public section

open DifferentialGeometry.Geometry.Riemannian.Geodesic

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology.ThreeManifold Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.Geodesic

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

section Speed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem continuous_speed (g : SmoothRiemannianMetric I M) (c : ℝ → M)
    (v : ∀ s, TangentSpace I (c s))
    (hv : Continuous fun s => (⟨c s, v s⟩ : TangentBundle I M)) :
    Continuous fun s => g.inner (c s) (v s) (v s) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  exact Continuous.inner_bundle hv hv

theorem continuous_velocity (f : ℝ → M) (hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ f) :
    Continuous fun s : ℝ => (⟨f s, mfderiv 𝓘(ℝ, ℝ) I f s 1⟩ : TangentBundle I M) := by
  have h1 : Continuous (tangentMap 𝓘(ℝ, ℝ) I f) := hf.continuous_tangentMap (by simp)
  have h2 : Continuous fun s : ℝ => (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (tangentBundleModelSpaceHomeomorph (𝓘(ℝ, ℝ))).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  exact h1.comp h2

end Speed

section Scaling

theorem torus_flat_scale (g : SmoothRiemannianMetric torusModel Torus) {c : ℝ} (hc : 0 < c)
    (hflat : ∀ (p : Torus) (v w : TangentSpace torusModel p),
      DifferentialGeometry.Geometry.Curvature.metricRm04StandardAt g p v w w v = 0) :
    ∀ (p : Torus) (v w : TangentSpace torusModel p),
      DifferentialGeometry.Geometry.Curvature.metricRm04StandardAt
        (scaleMetric c hc g) p v w w v = 0 := by
  intro p v w
  rw [DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale, hflat, mul_zero]

def cuspOfFlat (g : SmoothRiemannianMetric torusModel Torus)
    (hflat : ∀ (p : Torus) (v w : TangentSpace torusModel p),
      DifferentialGeometry.Geometry.Curvature.metricRm04StandardAt g p v w w v = 0) :
    HyperbolicCusp where
  torusMetric := g
  torus_flat := hflat
  metric := g.exponentialWarpedEnd (1 / 2)
  metric_formula p v w := by
    rw [SmoothRiemannianMetric.exponentialWarpedEnd_inner]
    congr 2
    ring_nf

def deepCusp (H : HyperbolicCusp) (b : ℝ) : HyperbolicCusp :=
  cuspOfFlat (scaleMetric (Real.exp (-b)) (Real.exp_pos _) H.torusMetric)
    (torus_flat_scale H.torusMetric (Real.exp_pos _) H.torus_flat)

theorem deepCusp_torusMetric_inner (H : HyperbolicCusp) (b : ℝ) (p : Torus)
    (v w : TangentSpace torusModel p) :
    (deepCusp H b).torusMetric.inner p v w = Real.exp (-b) * H.torusMetric.inner p v w :=
  scaleMetric_inner (Real.exp (-b)) (Real.exp_pos _) H.torusMetric p v w

theorem exists_scale_short_geodesic (g : SmoothRiemannianMetric torusModel Torus)
    (γ : freeLoop Torus) (hsm : ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ (loopLift γ))
    (hgeo : DifferentialGeometry.Geometry.Riemannian.Geodesic.IsGeodesic g (loopLift γ)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (c : ℝ) (hc : 0 < c), c ≤ c₀ →
      DifferentialGeometry.Geometry.Riemannian.Geodesic.IsGeodesic
        (scaleMetric c hc g) (loopLift γ) ∧
      ∃ L : ℝ, 0 < L ∧ L < 1 ∧ ∀ s : ℝ,
        let v := mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift γ) s 1;
        (scaleMetric c hc g).inner (loopLift γ s) v v ≤ L ^ 2 :=
  DifferentialGeometry.Geometry.Riemannian.Geodesic.exists_scale_geodesic_speed_lt
    g (loopLift γ) hsm hgeo

end Scaling

end DifferentialGeometry.Geometry.Riemannian.Geodesic
