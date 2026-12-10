module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.UnitInterval
public import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
public import DifferentialGeometry.Topology.Path.PathConvex

@[expose] public section


open Set Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison.Convexity



section IntrinsicBall

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

def smallNormalBall (p : M) (ρ : ℝ) : Set M :=
  {q : M | riemannianEDist I p q < ENNReal.ofReal ρ}

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
@[simp] lemma mem_smallNormalBall {p q : M} {ρ : ℝ} :
    q ∈ smallNormalBall (I := I) p ρ ↔ riemannianEDist I p q < ENNReal.ofReal ρ :=
  Iff.rfl

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
lemma centre_mem_smallNormalBall (p : M) {ρ : ℝ} (hρ : 0 < ρ) :
    p ∈ smallNormalBall (I := I) p ρ := by
  rw [mem_smallNormalBall, riemannianEDist_self]
  exact ENNReal.ofReal_pos.2 hρ

variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [T2Space (TangentBundle I M)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]

noncomputable def minimizingVec
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (a b : M) : TangentSpace I a :=
  Classical.choose
    (Exponential.hopf_rinow_expMapIntrinsic_surjective_minimizing
      (I := I) g hEnorm a b)

theorem minimizingVec_exp
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (a b : M) :
    expMapIntrinsic (I := I) g hEnorm a (minimizingVec (I := I) g hEnorm a b) = b :=
  (Classical.choose_spec
    (Exponential.hopf_rinow_expMapIntrinsic_surjective_minimizing
      (I := I) g hEnorm a b)).1

theorem minimizingVec_len
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (a b : M) :
    Real.sqrt (g.inner a (minimizingVec (I := I) g hEnorm a b)
        (minimizingVec (I := I) g hEnorm a b)) =
      (riemannianEDist I a b).toReal :=
  (Classical.choose_spec
    (Exponential.hopf_rinow_expMapIntrinsic_surjective_minimizing
      (I := I) g hEnorm a b)).2

noncomputable def minJoin
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (a b : M) (t : ℝ) : M :=
  intrinsicGeodesic (I := I) g hEnorm a
    (minimizingVec (I := I) g hEnorm a b) t

@[simp] theorem minJoin_zero
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (a b : M) : minJoin (I := I) g hEnorm a b 0 = a := by
  exact intrinsicGeodesic_zero (I := I) g hEnorm a
    (minimizingVec (I := I) g hEnorm a b)

@[simp] theorem minJoin_one
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (a b : M) : minJoin (I := I) g hEnorm a b 1 = b := by
  change intrinsicGeodesic (I := I) g hEnorm a
    (minimizingVec (I := I) g hEnorm a b) 1 = b
  rw [← expMapIntrinsic_def, minimizingVec_exp]

theorem minJoin_cont
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (a b : M) : Continuous (minJoin (I := I) g hEnorm a b) :=
  intrinsicGeodesic_continuous (I := I) g hEnorm a
    (minimizingVec (I := I) g hEnorm a b)

theorem minJoin_edist_le
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (a b : M) {t : ℝ} (ht : 0 ≤ t) :
    riemannianEDist I a (minJoin (I := I) g hEnorm a b t) ≤
      ENNReal.ofReal ((riemannianEDist I a b).toReal * t) := by
  simpa only [minJoin, intrinsicGeodesic_zero, minimizingVec_len, sub_zero] using
    Exponential.intrinsicGeodesic_riemannianEDist_le
      (I := I) g hEnorm a (minimizingVec (I := I) g hEnorm a b)
        (s := 0) (t := t) ht

theorem minJoin_arcLength
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (a b : M) :
    Variation.Curve.arcLength (I := I) g (minJoin (I := I) g hEnorm a b) 0 1 =
      (riemannianEDist I a b).toReal := by
  have harc :
      Variation.Curve.arcLength (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm a
            (minimizingVec (I := I) g hEnorm a b)) 0 1 =
        Real.sqrt
          (g.inner a (minimizingVec (I := I) g hEnorm a b)
            (minimizingVec (I := I) g hEnorm a b)) := by
    have hI :
        Variation.Curve.arcLength (I := I) g
            (intrinsicGeodesic (I := I) g hEnorm a
              (minimizingVec (I := I) g hEnorm a b)) 0 1 =
          ∫ _t in (0 : ℝ)..1,
            Real.sqrt
              (g.inner a (minimizingVec (I := I) g hEnorm a b)
                (minimizingVec (I := I) g hEnorm a b)) := by
      unfold Variation.Curve.arcLength
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      congr 1
      exact Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm a
        (minimizingVec (I := I) g hEnorm a b) t
    rw [hI, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  change Variation.Curve.arcLength (I := I) g
      (intrinsicGeodesic (I := I) g hEnorm a
        (minimizingVec (I := I) g hEnorm a b)) 0 1 =
    (riemannianEDist I a b).toReal
  rw [harc, minimizingVec_len]

theorem minJoin_pathLen
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (a b : M) :
    Manifold.pathELength I (minJoin (I := I) g hEnorm a b) 0 1 =
      ENNReal.ofReal ((riemannianEDist I a b).toReal) := by
  let γ : ℝ → M := minJoin (I := I) g hEnorm a b
  have hγC1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc 0 1) := by
    exact
      (intrinsicGeodesic_contMDiffOn (I := I) g hEnorm a
        (minimizingVec (I := I) g hEnorm a b)).mono
        (Set.subset_univ _)
  rw [Variation.Curve.pathELength_eq_arcLength_riemannianBundle (I := I) g zero_le_one
      (Variation.Curve.integrableOn_sqrt_gInner_velocity_on_Icc_of_contMDiffOn
        (I := I) g zero_le_one hγC1)
      (fun t _ => hEnorm (γ t)
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))]
  change ENNReal.ofReal
      (Variation.Curve.arcLength (I := I) g
        (minJoin (I := I) g hEnorm a b) 0 1) =
    ENNReal.ofReal ((riemannianEDist I a b).toReal)
  rw [minJoin_arcLength (I := I) g hEnorm a b]

omit [T2Space (TangentBundle I M)] in
omit [ConnectedSpace M] in
theorem intrinsicGeodesic_riemannianEDist_le_radius
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) {t : ℝ} (ht : 0 ≤ t) :
    riemannianEDist I p (intrinsicGeodesic (I := I) g hEnorm p v t)
      ≤ ENNReal.ofReal (Real.sqrt (g.inner p v v) * t) := by
  simpa only [intrinsicGeodesic_zero, sub_zero] using
    Exponential.intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p v
      (s := 0) (t := t) ht

omit [T2Space (TangentBundle I M)] in
omit [ConnectedSpace M] in
theorem smallNormalBall_radial_confined
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) {ρ : ℝ}
    (hv : Real.sqrt (g.inner p v v) < ρ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    intrinsicGeodesic (I := I) g hEnorm p v t ∈ smallNormalBall (I := I) p ρ := by
  obtain ⟨ht0, ht1⟩ := ht
  set c : ℝ := Real.sqrt (g.inner p v v) with hc_def
  have hc_nn : (0 : ℝ) ≤ c := Real.sqrt_nonneg _
  have hbound := intrinsicGeodesic_riemannianEDist_le_radius (I := I) g hEnorm p v ht0
  rw [mem_smallNormalBall]
  refine lt_of_le_of_lt hbound ?_
  refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_)
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc_nn |>.2 hv)
  calc c * t ≤ c * 1 := by
        exact mul_le_mul_of_nonneg_left ht1 hc_nn
    _ = c := mul_one c

omit [T2Space (TangentBundle I M)] in
omit [ConnectedSpace M] in
theorem joinedIn_centre_smallNormalBall
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) {ρ : ℝ}
    (hv : Real.sqrt (g.inner p v v) < ρ) :
    JoinedIn (smallNormalBall (I := I) p ρ) p
      (expMapIntrinsic (I := I) g hEnorm p v) := by
  set γ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm p v with hγ_def
  have hγ_cont : Continuous γ := intrinsicGeodesic_continuous (I := I) g hEnorm p v
  have hγ0 : γ 0 = p := intrinsicGeodesic_zero (I := I) g hEnorm p v
  have hγ1 : γ 1 = expMapIntrinsic (I := I) g hEnorm p v := rfl
  refine JoinedIn.ofLine hγ_cont.continuousOn hγ0 hγ1 ?_
  rintro x ⟨t, ht, rfl⟩
  exact smallNormalBall_radial_confined (I := I) g hEnorm p v hv ht

omit [RiemannianBundle (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [T2Space (TangentBundle I M)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
omit [ConnectedSpace M] in
theorem joinedIn_centre_smallNormalBall_of_complete_metric
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (p : M) (v : TangentSpace I p) {ρ : ℝ}
    (hv : Real.sqrt (g.inner p v v) < ρ) :
    letI : IsManifold I 1 M :=
      IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    letI : TopologicalSpace.MetrizableSpace M :=
      Manifold.metrizableSpace I M
    letI : T3Space M := inferInstance
    letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    letI : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
    letI : CompleteSpace M := hcomplete.complete
    let hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g :=
      fun x w => DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x w
    JoinedIn (smallNormalBall (I := I) p ρ) p
      (expMapIntrinsic (I := I) g hEnorm p v) := by
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g := by
    intro x w
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x w
  exact joinedIn_centre_smallNormalBall (I := I) (M := M) g hEnorm p v hv

end IntrinsicBall



end DifferentialGeometry.Geometry.Comparison.Convexity

end
