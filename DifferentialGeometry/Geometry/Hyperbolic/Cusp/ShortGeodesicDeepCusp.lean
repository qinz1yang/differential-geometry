module

public import DifferentialGeometry.Geometry.Exponential.Flat.ShortGeodesicPrimitiveMain
public import DifferentialGeometry.Geometry.Geodesic.ShortGeodesicScale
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

@[expose] public section

open DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.Geometry.FlatSurface

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Topology.ThreeManifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Geometry.Riemannian.Geodesic

theorem exists_meridian_deepCusp (H : HyperbolicCusp) :
    ∃ loop : freeLoop Torus,
      _root_.Topology.IsEmbedding loop ∧
      ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ (loopLift loop) ∧
      (∃ e : FundamentalGroup Torus (loop 0) ≃* Multiplicative ℤ × Multiplicative ℤ,
        e (loopDegreeClass loop 1) = (Multiplicative.ofAdd 1, 1)) ∧
      ∃ b₀ : ℝ, ∀ b : ℝ, b₀ ≤ b →
        DifferentialGeometry.Geometry.Riemannian.Geodesic.IsGeodesic
          (deepCusp H b).torusMetric (loopLift loop) ∧
        ∃ L : ℝ, 0 < L ∧ L < 1 ∧ ∀ s : ℝ,
          let v := mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift loop) s 1;
          (deepCusp H b).torusMetric.inner (loopLift loop s) v v ≤ L ^ 2 := by
  obtain ⟨loop, hemb, hsm, hgeo, hprim⟩ :=
    exists_primitive_closed_geodesic H.torusMetric H.torus_flat
  obtain ⟨c₀, hc₀, hc⟩ := exists_scale_short_geodesic H.torusMetric loop hsm hgeo
  refine ⟨loop, hemb, hsm, hprim, -Real.log c₀, fun b hb => ?_⟩
  have hle : Real.exp (-b) ≤ c₀ := by
    calc Real.exp (-b) ≤ Real.exp (Real.log c₀) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = c₀ := Real.exp_log hc₀
  exact hc (Real.exp (-b)) (Real.exp_pos _) hle

end DifferentialGeometry.Geometry.Hyperbolic
