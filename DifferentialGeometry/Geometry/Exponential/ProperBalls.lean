module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Sequences
public import DifferentialGeometry.Geometry.Comparison.Toponogov.CompleteHinge
public import DifferentialGeometry.Analysis.Calculus.UpperSupport.Monotonicity
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

section

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [PseudoEMetricSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_unit_intrinsic_vector_of_pos_distance
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p q : M) (hd : 0 < (riemannianEDist I p q).toReal) :
    ∃ w : TangentSpace I p, g.inner p w w = 1 ∧
      intrinsicGeodesic (I := I) g hEnorm p w (riemannianEDist I p q).toReal = q := by
  obtain ⟨v, hvend, hvlen⟩ := minExp_of_ne_top (I := I) g hEnorm p q
    (by
      intro htop
      rw [htop, ENNReal.toReal_top] at hd
      exact lt_irrefl 0 hd)
  let d : ℝ := (riemannianEDist I p q).toReal
  let w : TangentSpace I p := d⁻¹ • v
  have hdpos : 0 < d := hd
  have hvnorm : g.inner p v v = d ^ 2 := by
    rw [← Real.sq_sqrt (gInner_self_nonneg (I := I) g p v), hvlen]
  have hwunit : g.inner p w w = 1 := by
    dsimp only [w]
    rw [SmoothRiemannianMetric.metric_inner_smul_self (I := I) g p d⁻¹ v, hvnorm, ← mul_pow,
      inv_mul_cancel₀ hdpos.ne', one_pow]
  have hsmul : d • w = v := by
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ hdpos.ne', one_smul]
  refine ⟨w, hwunit, ?_⟩
  calc
    intrinsicGeodesic (I := I) g hEnorm p w d =
        expMapIntrinsic (I := I) g hEnorm p (d • w) :=
      (intrinsicGeodesic_smul (I := I) g hEnorm p w d).symm
    _ = q := by rw [hsmul, hvend]

end DifferentialGeometry.Geometry.Comparison.Toponogov

end

namespace DifferentialGeometry.Geometry.Topology

variable {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem riemannianEDist_toReal_eq_dist (p q : M) :
    (riemannianEDist I p q).toReal = dist p q := by
  rw [← IsRiemannianManifold.out (I := I), edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]

omit [ConnectedSpace M] in
theorem soul_unit_minimizing_initial
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p q : M) (hd : 0 < dist p q) :
    ∃ u : TangentSpace I p, g.inner p u u = 1 ∧
      intrinsicGeodesic (I := I) g hEnorm p u (dist p q) = q := by
  have hd' : 0 < (riemannianEDist I p q).toReal := by
    rwa [riemannianEDist_toReal_eq_dist (I := I)]
  obtain ⟨u, hu, hend⟩ :=
    exists_unit_intrinsic_vector_of_pos_distance (I := I) g hEnorm p q hd'
  exact ⟨u, hu, by simpa only [riemannianEDist_toReal_eq_dist (I := I)] using hend⟩

omit [ConnectedSpace M] in
theorem soul_isCompact_closedBall
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (R : ℝ) : IsCompact (Metric.closedBall p R) := by
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  have : ProperSpace (TangentSpace I p) := FiniteDimensional.proper_real _
  have hcompact := (isCompact_closedBall (0 : TangentSpace I p) R).image
    (expMapIntrinsic_continuous (I := I) g hEnorm p)
  apply hcompact.of_isClosed_subset Metric.isClosed_closedBall
  intro q hq
  have hfin : riemannianEDist I p q ≠ ⊤ := by
    rw [← IsRiemannianManifold.out (I := I)]
    exact edist_ne_top p q
  obtain ⟨v, hv, hlen⟩ := minExp_of_ne_top (I := I) g hEnorm p q hfin
  refine ⟨v, ?_, hv⟩
  have hn := hEnorm p v
  rw [← ofReal_norm] at hn
  have hn' := (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg v) (Real.sqrt_nonneg _)).mp hn
  rw [Metric.mem_closedBall, dist_zero_right, hn', hlen, riemannianEDist_toReal_eq_dist (I := I)]
  simpa only [Metric.mem_closedBall, dist_comm] using hq

end DifferentialGeometry.Geometry.Topology

end
