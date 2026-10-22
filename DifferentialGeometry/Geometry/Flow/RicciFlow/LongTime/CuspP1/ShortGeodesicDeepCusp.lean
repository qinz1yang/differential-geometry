import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.ShortGeodesicScale
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.ShortGeodesicPrimitiveMain

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Topology.ThreeManifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime

theorem exists_meridian_deepCusp_CPA2 (H : HyperbolicCusp) :
    ∃ loop : freeLoop Torus,
      _root_.Topology.IsEmbedding loop ∧
      ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ (loopLift loop) ∧
      (∃ e : FundamentalGroup Torus (loop 0) ≃* Multiplicative ℤ × Multiplicative ℤ,
        e (loopDegreeClass loop 1) = (Multiplicative.ofAdd 1, 1)) ∧
      ∃ b₀ : ℝ, ∀ b : ℝ, b₀ ≤ b →
        DifferentialGeometry.Geometry.Riemannian.Geodesic.IsGeodesic
          (deepCusp_CPA H b).torusMetric (loopLift loop) ∧
        ∃ L : ℝ, 0 < L ∧ L < 1 ∧ ∀ s : ℝ,
          let v := mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift loop) s 1;
          (deepCusp_CPA H b).torusMetric.inner (loopLift loop s) v v ≤ L ^ 2 := by
  obtain ⟨loop, hemb, hsm, hgeo, hprim⟩ :=
    exists_primitive_closed_geodesic_CPA2 H.torusMetric H.torus_flat
  obtain ⟨c₀, hc₀, hc⟩ := exists_scale_short_geodesic_CPA H.torusMetric loop hsm hgeo
  refine ⟨loop, hemb, hsm, hprim, -Real.log c₀, fun b hb => ?_⟩
  have hle : Real.exp (-b) ≤ c₀ := by
    calc Real.exp (-b) ≤ Real.exp (Real.log c₀) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = c₀ := Real.exp_log hc₀
  exact hc (Real.exp (-b)) (Real.exp_pos _) hle

end DifferentialGeometry.RicciFlow.LongTime
