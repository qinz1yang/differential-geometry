module

public import DifferentialGeometry.Geometry.Exponential.FiniteMetric
public import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.SmoothSpray

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Bundle.ContMDiffRiemannianMetric

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic (intrinsicGeodesic expMapIntrinsic)
open DifferentialGeometry.Geometry.Exponential.Intrinsic (intrinsicVelocityLift)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem mem_expDomain_iff_mem_smooth_expDomain
    {g : DifferentialGeometry.SmoothRiemannianMetric I M} {p : M} {v : TangentSpace I p} :
    (⟨p, v⟩ : TangentBundle I M) ∈ g.expDomain ↔
      v ∈ DifferentialGeometry.Geometry.Exponential.expDomain g p :=
  mem_geodesicFlowDomain_iff_mem_maximalGeodesicInterval (g := g) (t := 1)

theorem expMap_eq_smooth_expMap
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    (hv : (⟨p, v⟩ : TangentBundle I M) ∈ g.expDomain) :
    g.expMap (⟨p, v⟩ : TangentBundle I M) =
      DifferentialGeometry.Geometry.Exponential.expMap g p v :=
  proj_geodesicFlow_eq_maximalGeodesic g p v hv

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem geodesicFlow_eq_intrinsicVelocityLift
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g) (p : M)
    (v : TangentSpace I p) (t : ℝ) :
    ((⟨p, v⟩ : TangentBundle I M), t) ∈ g.geodesicFlowDomain ∧
      g.geodesicFlow (⟨p, v⟩ : TangentBundle I M) t = intrinsicVelocityLift g hEnorm p v t := by
  have hcurve :=
    DifferentialGeometry.Geometry.Exponential.Intrinsic.lift_isIntegral g hEnorm p v
  rw [← geodesicSpray_eq_geodesicVectorField_fun g] at hcurve
  have h0 := DifferentialGeometry.Geometry.Exponential.Intrinsic.velocityLift_zero g hEnorm p v
  have hon := hcurve.isMIntegralCurveOn (Ioo (-(|t| + 1)) (|t| + 1))
  have h0mem : (0 : ℝ) ∈ Ioo (-(|t| + 1)) (|t| + 1) :=
    ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
  have htmem : t ∈ Ioo (-(|t| + 1)) (|t| + 1) :=
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  exact ⟨hon.subset_maximalIntegralCurveInterval h0mem h0 htmem,
    hon.eqOn_maximalIntegralCurve
      ((g.contMDiff_geodesicSpray (r := ⊤)).of_le (by exact_mod_cast le_top)) h0mem h0 htmem⟩

theorem geodesicFlowDomain_eq_univ_of_isMetricNorm
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g) :
    g.geodesicFlowDomain = univ := by
  refine eq_univ_of_forall fun q => ?_
  obtain ⟨⟨p, v⟩, t⟩ := q
  exact (geodesicFlow_eq_intrinsicVelocityLift g hEnorm p v t).1

theorem proj_geodesicFlow_eq_intrinsicGeodesic
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g) (p : M)
    (v : TangentSpace I p) (t : ℝ) :
    (g.geodesicFlow (⟨p, v⟩ : TangentBundle I M) t).proj = intrinsicGeodesic g hEnorm p v t :=
  congrArg TotalSpace.proj (geodesicFlow_eq_intrinsicVelocityLift g hEnorm p v t).2

theorem expMap_smul_eq_intrinsicGeodesic
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g) (p : M)
    (v : TangentSpace I p) (t : ℝ) :
    g.expMap (⟨p, t • v⟩ : TangentBundle I M) = intrinsicGeodesic g hEnorm p v t := by
  rw [← DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.intrinsicGeodesic_smul g hEnorm p v t]
  exact proj_geodesicFlow_eq_intrinsicGeodesic g hEnorm p (t • v) 1

theorem expMapIntrinsic_eq_expMap
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g) (p : M)
    (v : TangentSpace I p) :
    expMapIntrinsic g hEnorm p v = g.expMap (⟨p, v⟩ : TangentBundle I M) :=
  (proj_geodesicFlow_eq_intrinsicGeodesic g hEnorm p v 1).symm

theorem contMDiff_expMapIntrinsic_tangentBundle
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g) :
    ContMDiff I.tangent I ∞ (fun q : TangentBundle I M => expMapIntrinsic g hEnorm q.proj q.snd) := by
  have hdom : g.expDomain = univ := by
    rw [expDomain, geodesicFlowDomain_eq_univ_of_isMetricNorm g hEnorm, preimage_univ]
  have h : ContMDiffOn I.tangent I ∞ g.expMap g.expDomain := g.contMDiffOn_expMap (r := ⊤) le_top
  rw [hdom, contMDiffOn_univ] at h
  refine h.congr fun q => ?_
  exact expMapIntrinsic_eq_expMap g hEnorm q.proj q.snd

end Bundle.ContMDiffRiemannianMetric
