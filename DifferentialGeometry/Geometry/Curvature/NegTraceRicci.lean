import DifferentialGeometry.Geometry.Curvature.Riemann.DiskVariationCurvature
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import DifferentialGeometry.Geometry.Curvature.DiskGauss
import DifferentialGeometry.Geometry.Curvature.DiskSectionalDensity
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskDifferential
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskMetricCoefficient

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M]

private theorem ricciTensor_smul_smul_GB (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (s : ℝ) (X Y : TangentSpace 𝓘(ℝ, E) x) :
    ricciTensor (I := 𝓘(ℝ, E)) g x (s • X) (s • Y) =
      s * s * ricciTensor (I := 𝓘(ℝ, E)) g x X Y := by
  rw [map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem inner_smul_smul_GB (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (s : ℝ) (X Y : TangentSpace 𝓘(ℝ, E) x) :
    g.inner x (s • X) (s • Y) = s * s * g.inner x X Y := by
  rw [map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul]
  ring

private theorem neg_trace_eq_of_scaling_GB
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b r k : V → V → ℝ) (S : ℝ)
    (bzero : b 0 0 = 0) (rzero : r 0 0 = 0)
    (bpos : ∀ u, u ≠ 0 → 0 < b u u)
    (bscale : ∀ (s : ℝ) u v, b (s • u) (s • v) = s * s * b u v)
    (rscale : ∀ (s : ℝ) u v, r (s • u) (s • v) = s * s * r u v)
    (kscale : ∀ (s : ℝ), s ≠ 0 → ∀ u v, k (s • u) (s • v) = k u v)
    (pair : ∀ u v, b u u = 1 → b v v = 1 → b u v = 0 →
      r u u + r v v = k u v + S / 2)
    (v w : V) (hvw : b v w = 0) (heq : b v v = b w w) :
    -(r v v + r w w) = -(k v w * b v v + S * b v v / 2) := by
  by_cases hv : v = 0
  · have hw : w = 0 := by
      by_contra hw
      have hz : b w w = 0 := by rw [← heq, hv, bzero]
      exact (ne_of_gt (bpos w hw)) hz
    simp only [hv, hw, bzero, rzero, add_zero, mul_zero, zero_div]
  · have hpos : 0 < b v v := bpos v hv
    let c := Real.sqrt (b v v)
    have hc : c ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
    have hcc : c * c = b v v := by
      rw [← pow_two, Real.sq_sqrt hpos.le]
    let e1 := c⁻¹ • v
    let e2 := c⁻¹ • w
    have hv_eq : c • e1 = v := by
      rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hw_eq : c • e2 = w := by
      rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    have he1 : b e1 e1 = 1 := by
      rw [bscale, ← hcc, mul_mul_mul_comm, inv_mul_cancel₀ hc, mul_one]
    have he2 : b e2 e2 = 1 := by
      rw [bscale, ← heq, ← hcc, mul_mul_mul_comm, inv_mul_cancel₀ hc, mul_one]
    have he12 : b e1 e2 = 0 := by
      rw [bscale, hvw, mul_zero]
    have hscaled := congrArg (fun t : ℝ => c * c * t) (pair e1 e2 he1 he2 he12)
    rw [mul_add, ← rscale, ← rscale, hv_eq, hw_eq] at hscaled
    have hK := kscale c hc e1 e2
    rw [hv_eq, hw_eq] at hK
    rw [← hK, hcc] at hscaled
    rw [hscaled, mul_add, mul_comm (b v v) (k v w),
      ← mul_div_assoc, mul_comm (b v v) S]

theorem neg_ricci_trace_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) (hdim : Module.finrank ℝ E = 3)
    (v w : TangentSpace 𝓘(ℝ, E) x)
    (hvw : g.inner x v w = 0) (heq : g.inner x v v = g.inner x w w) :
    -(ricciTensor (I := 𝓘(ℝ, E)) g x v v + ricciTensor (I := 𝓘(ℝ, E)) g x w w) =
      -(sectionalCurvature (I := 𝓘(ℝ, E)) g x v w * g.inner x v v +
        metricScalarAt (I := 𝓘(ℝ, E)) g x * g.inner x v v / 2) := by
  exact neg_trace_eq_of_scaling_GB (V := TangentSpace 𝓘(ℝ, E) x)
    (fun u v => g.inner x u v) (fun u v => ricciTensor (I := 𝓘(ℝ, E)) g x u v)
    (sectionalCurvature (I := 𝓘(ℝ, E)) g x) (metricScalarAt (I := 𝓘(ℝ, E)) g x)
    (by simp) (by simp) (g.pos x) (inner_smul_smul_GB g x) (ricciTensor_smul_smul_GB g x)
    (fun s hs u v => sectionalCurvature_smul_smul (I := 𝓘(ℝ, E)) g x hs hs u v)
    (Curvature.ricciTensor_add_eq_sectionalCurvature_add_half_metricScalarAt_of_orthonormal
      g x hdim) v w hvw heq

theorem neg_trace_ricci_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) (hdim : Module.finrank ℝ E = 3)
    (v w : TangentSpace 𝓘(ℝ, E) x)
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1) (hvw : g.inner x v w = 0)
    (II : TangentSpace 𝓘(ℝ, E) x → TangentSpace 𝓘(ℝ, E) x → ℝ)
    (hsym : II v w = II w v) (htr : II v v + II w w = 0) :
    -(ricciTensor (I := 𝓘(ℝ, E)) g x v v + ricciTensor (I := 𝓘(ℝ, E)) g x w w) ≤
      -(metricScalarAt (I := 𝓘(ℝ, E)) g x / 2) -
        (sectionalCurvature (I := 𝓘(ℝ, E)) g x v w + (II v v * II w w - II v w * II w v)) := by
  have h := Curvature.ricciTensor_add_eq_sectionalCurvature_add_half_metricScalarAt_of_orthonormal
    g x hdim v w hv hw hvw
  have hww : II w w = -II v v := by linarith
  have hdet : II v v * II w w - II v w * II w v ≤ 0 := by
    rw [hww, ← hsym]
    nlinarith [sq_nonneg (II v v), sq_nonneg (II v w)]
  rw [h]
  linarith

theorem neg_ricci_trace_eq_neg_half_scalar_sub_sectional
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) (hdim : Module.finrank ℝ E = 3)
    (v w : TangentSpace 𝓘(ℝ, E) x)
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1) (hvw : g.inner x v w = 0) :
    -(ricciTensor (I := 𝓘(ℝ, E)) g x v v + ricciTensor (I := 𝓘(ℝ, E)) g x w w) =
      -(metricScalarAt (I := 𝓘(ℝ, E)) g x / 2) -
        sectionalCurvature (I := 𝓘(ℝ, E)) g x v w := by
  have h := Curvature.ricciTensor_add_eq_sectionalCurvature_add_half_metricScalarAt_of_orthonormal
    g x hdim v w hv hw hvw
  rw [h]
  ring

variable {U : ℂ → M} {z : ℂ}

theorem diskMap_neg_ricci_trace_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hdim : Module.finrank ℝ E = 3)
    (hconf : DiskMapConformalAt g U z) :
    -(ricciTensor (I := 𝓘(ℝ, E)) g (U z) (diskMapPartial U z 1) (diskMapPartial U z 1) +
        ricciTensor (I := 𝓘(ℝ, E)) g (U z) (diskMapPartial U z Complex.I)
          (diskMapPartial U z Complex.I)) =
      -(diskMapSectionalDensity g U z +
        metricScalarAt (I := 𝓘(ℝ, E)) g (U z) * diskMapConformalCoefficient g U z / 2) := by
  rw [neg_ricci_trace_eq g (U z) hdim _ _ hconf.1 hconf.2]
  rw [diskMapSectionalDensity, diskMapConformalCoefficient]

theorem diskMap_neg_ricci_trace_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hdim : Module.finrank ℝ E = 3) {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hconf : ∀ q ∈ s, DiskMapConformalAt g U q)
    (hharm : ∀ q ∈ s, diskMapTension g U q = 0)
    (hz : z ∈ s) (ha : 0 < diskMapConformalCoefficient g U z) :
    -(ricciTensor (I := 𝓘(ℝ, E)) g (U z) (diskMapPartial U z 1) (diskMapPartial U z 1) +
        ricciTensor (I := 𝓘(ℝ, E)) g (U z) (diskMapPartial U z Complex.I)
          (diskMapPartial U z Complex.I)) ≤
      -(metricScalarAt (I := 𝓘(ℝ, E)) g (U z) * diskMapConformalCoefficient g U z / 2) -
        (-(1 / 2 : ℝ) *
          Laplacian.laplacian (fun q => Real.log (diskMapConformalCoefficient g U q)) z) := by
  rw [diskMap_neg_ricci_trace_eq g hdim (hconf z hz)]
  have hle := diskMap_curvature_density_le_sectional g hs hU hconf hharm hz ha
  rw [diskMapSectionalDensity]
  linarith

end DifferentialGeometry.Geometry
