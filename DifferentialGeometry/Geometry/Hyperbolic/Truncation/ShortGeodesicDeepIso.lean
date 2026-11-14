module

public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepShift
public import DifferentialGeometry.Geometry.Geodesic.ShortGeodesicScale

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.Geometry.Hyperbolic

variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)

theorem contMDiff_shift {b : ℝ} (hb : 0 ≤ b) :
    ContMDiff halfCollarModel halfCollarModel ∞ (shift b) :=
  contMDiff_fst.prodMk ((contMDiff_halfShift hb).comp contMDiff_snd)

theorem deepCuspIsometry {b : ℝ} (hb : 0 ≤ b) (i : Fin T.count) (p : CuspHalfSpace)
    (v w : TangentSpace halfCollarModel p) :
    H.metric.inner (deepCuspMap T b i p)
      (mfderiv halfCollarModel (𝓡 3) (deepCuspMap T b i) p v)
      (mfderiv halfCollarModel (𝓡 3) (deepCuspMap T b i) p w) =
      (DifferentialGeometry.Geometry.Riemannian.Geodesic.deepCusp (T.cusp i) b).metric.inner p v w := by
  have hde : MDifferentiableAt halfCollarModel (𝓡 3) (T.cuspMap i) (shift b p) :=
    (T.cuspEmbedding i).contMDiff.mdifferentiableAt (by simp)
  have hds : MDifferentiableAt halfCollarModel halfCollarModel (shift b) p :=
    (contMDiff_shift hb).mdifferentiableAt (by simp)
  have hcomp : mfderiv halfCollarModel (𝓡 3) (deepCuspMap T b i) p =
      (mfderiv halfCollarModel (𝓡 3) (T.cuspMap i) (shift b p)).comp
        (mfderiv halfCollarModel halfCollarModel (shift b) p) :=
    mfderiv_comp p hde hds
  rw [hcomp, mfderiv_shift hb]
  have h1 := T.cuspIsometry i (shift b p) v w
  have hf1 := (T.cusp i).metric_formula (shift b p) v w
  have hf2 := (DifferentialGeometry.Geometry.Riemannian.Geodesic.deepCusp (T.cusp i) b).metric_formula p v w
  have h3 := DifferentialGeometry.Geometry.Riemannian.Geodesic.deepCusp_torusMetric_inner (T.cusp i) b p.1 v.1 w.1
  rw [h3] at hf2
  change H.metric.inner (T.cuspMap i (shift b p))
      (mfderiv halfCollarModel (𝓡 3) (T.cuspMap i) (shift b p) v)
      (mfderiv halfCollarModel (𝓡 3) (T.cuspMap i) (shift b p) w) = _
  rw [h1, hf1, hf2, shift_height hb, neg_add, Real.exp_add]
  have : (shift b p).1 = p.1 := rfl
  rw [this]
  ring

end DifferentialGeometry.Geometry.Hyperbolic
