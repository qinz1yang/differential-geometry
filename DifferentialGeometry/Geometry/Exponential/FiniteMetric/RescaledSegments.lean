module

public import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Manifold
open scoped Manifold ContDiff Topology ENNReal Bundle

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [hM : CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [T2Space (TangentBundle I M)] in
private theorem dist_intrinsicGeodesic_le_mul (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M) (v : TangentSpace I p)
    {s t : ℝ} (hst : s ≤ t) :
    dist (intrinsicGeodesic (I := I) g hEnorm p v s)
        (intrinsicGeodesic (I := I) g hEnorm p v t) ≤
      Real.sqrt (g.inner p v v) * (t - s) := by
  have h := intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p v hst
  rw [← IsRiemannianManifold.out (I := I), edist_dist] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hst))).mp h

theorem exists_unit_speed_minimizing_segment_rescaled
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {x y : M} (hxy : x ≠ y) :
    ∃ w : TangentSpace I x, g.inner x w w = 1 ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ dist x y →
        ∃ z : M, dist x z = t ∧ dist z y = dist x y - t ∧
          z = intrinsicGeodesic (I := I) g hEnorm x w t := by
  have hfin : riemannianEDist I x y ≠ ⊤ := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist]
    exact ENNReal.ofReal_ne_top
  obtain ⟨v, hv, hlen⟩ :=
    minExp_of_ne_top g hEnorm x y hfin
  have hdlen : (riemannianEDist I x y).toReal = dist x y := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist,
      ENNReal.toReal_ofReal dist_nonneg]
  rw [hdlen] at hlen
  have hdpos : 0 < dist x y := dist_pos.mpr hxy
  have hvpos : 0 < g.inner x v v := Real.sqrt_pos.mp (hlen ▸ hdpos)
  have hvv : g.inner x v v = dist x y ^ 2 := by
    rw [← hlen, Real.sq_sqrt hvpos.le]
  set w : TangentSpace I x := (dist x y)⁻¹ • v with hwdef
  have hw : g.inner x w w = 1 := by
    rw [hwdef, SmoothRiemannianMetric.metric_inner_smul_self, hvv]
    field_simp
  have hgeo : intrinsicGeodesic (I := I) g hEnorm x w (dist x y) = y := by
    rw [← intrinsicGeodesic_smul (I := I) g hEnorm x w (dist x y), hwdef, smul_smul,
      mul_inv_cancel₀ hdpos.ne', one_smul]
    exact hv
  have hunit : Real.sqrt (g.inner x w w) = 1 := by rw [hw, Real.sqrt_one]
  have hle : ∀ a c : ℝ, a ≤ c →
      dist (intrinsicGeodesic (I := I) g hEnorm x w a)
        (intrinsicGeodesic (I := I) g hEnorm x w c) ≤ c - a := fun a c hac => by
    simpa only [hunit, one_mul] using
      dist_intrinsicGeodesic_le_mul (I := I) g hEnorm x w hac
  refine ⟨w, hw, fun t ht0 ht1 => ?_⟩
  set z : M := intrinsicGeodesic (I := I) g hEnorm x w t with hz
  have h1 := hle 0 t ht0
  have h2 := hle t (dist x y) ht1
  simp only [intrinsicGeodesic_zero] at h1
  rw [hgeo] at h2
  have htri := dist_triangle x z y
  have hxz : dist x z = t := by linarith
  exact ⟨z, hxz, by linarith, rfl⟩

end DifferentialGeometry.Geometry.Riemannian.Exponential
