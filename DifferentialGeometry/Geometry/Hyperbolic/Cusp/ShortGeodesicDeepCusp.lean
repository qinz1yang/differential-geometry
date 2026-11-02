import DifferentialGeometry.Geometry.Exponential.Flat.ShortGeodesicPrimitiveMain
import DifferentialGeometry.Geometry.Geodesic.ShortGeodesicScale
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.Ascoli
import DifferentialGeometry.Geometry.Exponential.Flat.TorusClosedGeodesic

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Topology.ThreeManifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime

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

end DifferentialGeometry.RicciFlow.LongTime
