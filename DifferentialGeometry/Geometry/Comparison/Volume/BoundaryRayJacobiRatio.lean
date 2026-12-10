module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryRayDomain
public import DifferentialGeometry.Geometry.Comparison.Volume.RadialComparison
public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.NoConjugatePoints

public section

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  [ambientDimension : NeZero (Module.finrank ℝ E)]
  {H : Type*} [ambientModelTopology : TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [ambientModelBoundary : J.Boundaryless] {N : Type*}
  [ambientTopology : TopologicalSpace N] [ambientCharts : ChartedSpace H N]
  [ambientSmooth : IsManifold J ∞ N] [ambientT2 : T2Space N]
  [ambientSigma : SigmaCompactSpace N] [ambientTangentT2 : T2Space (TangentBundle J N)]
  [ambientBundle : RiemannianBundle (fun x : N => TangentSpace J x)]
  [ambientDistance : PseudoEMetricSpace N] [ambientComplete : CompleteSpace N]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_boundary_ambient_alive_radius [ambientRiemannian : IsRiemannianManifold J N]
    [ambientMetricContinuous : IsContinuousRiemannianBundle E (fun x : N => TangentSpace J x)]
    (g : SmoothRiemannianMetric J N) (hEnorm : IsMetricNorm g) (p : N) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : TangentSpace J p, g.inner p u u = 1 →
      ∀ t ∈ Ioo (0 : ℝ) r,
        t ∈ boundaryRayDomain g p (intrinsicGeodesic g hEnorm p u) := by
  obtain ⟨r, hr, hdist⟩ := Exponential.radial_riemannianEDist_eq_of_small g hEnorm p
  refine ⟨r, hr, ?_⟩
  intro u hu t ht
  let T : ℝ := (t + r) / 2
  have htT : t < T := by dsimp only [T]; linarith only [ht.2]
  have hTr : T < r := by dsimp only [T]; linarith only [ht.2]
  refine ⟨ht.1, T, htT, ?_⟩
  intro s hs
  refine ⟨BoundarylessManifold.isInteriorPoint, ?_⟩
  rw [riemannianEDistOf_eq_riemannianEDist g hEnorm]
  have hh := hdist hu hs.1.le (hs.2.trans_lt hTr)
  rw [expMapIntrinsic_def, intrinsicGeodesic_smul] at hh
  exact hh

omit ambientTangentT2 in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem boundary_ambient_ray_no_conjugate [ambientRiemannian : IsRiemannianManifold J N]
    [ambientMetricContinuous : IsContinuousRiemannianBundle E (fun x : N => TangentSpace J x)]
    (g : SmoothRiemannianMetric J N) (hEnorm : IsMetricNorm g) (p : N)
    (u : TangentSpace J p) (hunit : g.inner p u u = 1) (t : ℝ)
    (ht : t ∈ boundaryRayDomain g p (intrinsicGeodesic g hEnorm p u)) :
    ¬ ConjugatePoint.IsConjVec g hEnorm p ((t • u : TangentSpace J p) : E) := by
  obtain ⟨htpos, T, htT, hprefix⟩ := ht
  have hT : 0 < T := htpos.trans htT
  have hlength : riemannianEDist J p (intrinsicGeodesic g hEnorm p u T) =
      ENNReal.ofReal T := by
    rw [← riemannianEDistOf_eq_riemannianEDist g hEnorm]
    exact (hprefix T ⟨hT, le_rfl⟩).2
  have hsegment : (T • u : TangentSpace J p) ∈ Segment.Domain.SegmentDom g hEnorm p := by
    rw [Segment.Domain.mem_segmentDom, expMapIntrinsic_def, intrinsicGeodesic_smul, hlength,
      ENNReal.toReal_ofReal hT.le, SmoothRiemannianMetric.metric_inner_smul_self, hunit, mul_one, Real.sqrt_sq_eq_abs,
      abs_of_pos hT]
  have hu : u ≠ 0 := by
    intro hz
    have hzero : g.inner p (0 : TangentSpace J p) (0 : TangentSpace J p) = 0 :=
      congrArg (fun B : TangentSpace J p →L[ℝ] ℝ => B 0) ((g.inner p).map_zero)
    rw [hz] at hunit
    exact zero_ne_one (hzero.symm.trans hunit)
  have hTu : (T • u : TangentSpace J p) ≠ 0 := smul_ne_zero hT.ne' hu
  have hno := Segment.Domain.segmentDom_no_conj g hEnorm hsegment hTu (t / T)
    ⟨div_pos htpos hT, (div_lt_one hT).mpr htT⟩
  simpa only [smul_smul, div_mul_cancel₀ t hT.ne'] using hno

end DifferentialGeometry.Geometry.Comparison.Volume

end
end

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Connection.ParallelTransport

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  [ambientDimension : NeZero (Module.finrank ℝ E)]
  {H : Type*} [ambientModelTopology : TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [ambientModelBoundary : J.Boundaryless] {N : Type*}
  [ambientTopology : TopologicalSpace N] [ambientCharts : ChartedSpace H N]
  [ambientSmooth : IsManifold J ∞ N] [ambientT2 : T2Space N]
  [ambientSigma : SigmaCompactSpace N]
  [ambientBundle : RiemannianBundle (fun x : N => TangentSpace J x)]
  [ambientDistance : PseudoEMetricSpace N] [ambientComplete : CompleteSpace N]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem boundary_ambient_jacobi_ratio [ambientRiemannian : IsRiemannianManifold J N]
    [ambientMetricContinuous : IsContinuousRiemannianBundle E (fun x : N => TangentSpace J x)]
    (g : SmoothRiemannianMetric J N) (hEnorm : IsMetricNorm g) (p : N)
    (u : TangentSpace J p) (κ L : ℝ) (hdim : Module.finrank ℝ E = 3)
    (hunit : g.inner p u u = 1)
    (v : Fin (Module.finrank ℝ E - 1) → TangentSpace J p)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hRic : let γ := intrinsicGeodesic g hEnorm p u
      ∀ t ∈ boundaryRayDomain g p γ ∩ Ioo (0 : ℝ) L,
        -2 * κ ^ 2 * g.inner (γ t) (curveVelocity γ t) (curveVelocity γ t) ≤
          ricciTensor g (γ t) (curveVelocity γ t) (curveVelocity γ t)) :
    let γ := intrinsicGeodesic g hEnorm p u
    let V := fun i => Exponential.Variation.intrinsicJacobi g hEnorm p u (v i)
    AntitoneOn (fun t => Variation.Jacobi.Gram.curveDensity g γ V t / Volume.Model.modelRadius (-κ ^ 2) t ^ 2)
      (boundaryRayDomain g p γ ∩ Ioo (0 : ℝ) L) := by
  let γ := intrinsicGeodesic g hEnorm p u
  let V := fun i => Exponential.Variation.intrinsicJacobi g hEnorm p u (v i)
  change AntitoneOn (fun t => Variation.Jacobi.Gram.curveDensity g γ V t / Volume.Model.modelRadius (-κ ^ 2) t ^ 2)
    (boundaryRayDomain g p γ ∩ Ioo (0 : ℝ) L)
  intro a ha b hb hab
  obtain ⟨hbpos, T, hbT, hprefix⟩ := hb.1
  let Q : ℝ := min T L
  have hbQ : b < Q := lt_min hbT hb.2.2
  have haQ : a < Q := hab.trans_lt hbQ
  have halive : ∀ s ∈ Ioo (0 : ℝ) Q, s ∈ boundaryRayDomain g p γ := by
    intro s hs
    exact ⟨hs.1, T, hs.2.trans_le (min_le_left _ _), hprefix⟩
  have hno : ∀ s ∈ Ioo (0 : ℝ) Q,
      ¬ ConjugatePoint.IsConjVec g hEnorm p ((s • u : TangentSpace J p) : E) := by
    intro s hs
    exact boundary_ambient_ray_no_conjugate g hEnorm p u hunit s (halive s hs)
  have hadm : ∀ s ∈ Ioo (0 : ℝ) Q, Volume.Model.modelRadiusAdmissible (-κ ^ 2) s := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    intro hbad
    exact False.elim ((not_lt_of_ge (neg_nonpos.mpr (sq_nonneg κ))) hbad)
  have hRicQ :
      ∀ s ∈ Ioo (0 : ℝ) Q,
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ ^ 2)) *
          g.inner (γ s) (curveVelocity γ s) (curveVelocity γ s) ≤
        ricciTensor g (γ s) (curveVelocity γ s) (curveVelocity γ s) := by
    intro s hs
    have hh := hRic s ⟨halive s hs, hs.1, hs.2.trans_le (min_le_right _ _)⟩
    convert hh using 1
    simp only [hdim, Nat.reduceSub, Nat.cast_ofNat]
    ring
  have hratio := intrModelRatioOfFrame_on g hEnorm p u (-κ ^ 2) Q hunit
    (by rw [hdim]; norm_num) hadm v hON hperp hno hRicQ
  have hle := hratio ⟨ha.2.1, haQ⟩ ⟨hb.2.1, hbQ⟩ hab
  simpa only [Volume.Model.modelDensity, hdim, Nat.reduceSub, γ, V] using hle

end DifferentialGeometry.Geometry.Comparison.Volume
