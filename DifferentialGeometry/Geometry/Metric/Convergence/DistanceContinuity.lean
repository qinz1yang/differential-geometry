module

public import DifferentialGeometry.Geometry.Comparison.Ends.Collar
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.BoundedGeometry
public import DifferentialGeometry.Geometry.Comparison.MetricDistanceTransfer
public import DifferentialGeometry.Geometry.Metric.Distance.ClosedBall

public section

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry

theorem tendsto_metricDistance_map_of_local_comparison
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {N : ℕ → Type*} [(i : ℕ) → TopologicalSpace (N i)]
    [(i : ℕ) → ChartedSpace H' (N i)] [∀ i, IsManifold J ∞ (N i)]
    [∀ i, T2Space (N i)]
    (g : ℕ → SmoothRiemannianMetric I M) (h : ∀ i, SmoothRiemannianMetric J (N i))
    (F : ∀ i, PartialDiffeomorph I J M (N i) ∞) (p : ℕ → M)
    {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hsmall : r ≤ R / 16)
    (eps : ℕ → ℝ) (heps : Tendsto eps atTop (𝓝 0))
    (hnonneg : ∀ᶠ i in atTop, 0 ≤ eps i)
    (hcmp : ∀ᶠ i in atTop,
      IsCompact (riemannianClosedBallOf (g i) (p i) R) ∧
      riemannianClosedBallOf (g i) (p i) R ⊆ (F i).source ∧
      ∀ y ∈ riemannianClosedBallOf (g i) (p i) R, ∀ v : TangentSpace I y,
        (1 - eps i) * (g i).inner y v v ≤
            (h i).inner (F i y) (mfderiv I J (F i) y v) (mfderiv I J (F i) y v) ∧
        (h i).inner (F i y) (mfderiv I J (F i) y v) (mfderiv I J (F i) y v) ≤
            (1 + eps i) * (g i).inner y v v)
    (w z : ℕ → M)
    (hpoints : ∀ᶠ i in atTop, w i ∈ riemannianClosedBallOf (g i) (p i) r ∧
      z i ∈ riemannianClosedBallOf (g i) (p i) r)
    {D : ℝ} (hdist : Tendsto
      (fun i => (riemannianEDistOf (I := I) (g i) (w i) (z i)).toReal) atTop (𝓝 D)) :
    Tendsto (fun i =>
      (riemannianEDistOf (I := J) (h i) (F i (w i)) (F i (z i))).toReal) atTop (𝓝 D) := by
  have hlo : Tendsto (fun i => Real.sqrt (1 - eps i)) atTop (𝓝 1) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).sub heps)
    simp only [sub_zero, Real.sqrt_one] at h
    exact h
  have hup : Tendsto (fun i => Real.sqrt (1 + eps i)) atTop (𝓝 1) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add heps)
    simp only [add_zero, Real.sqrt_one] at h
    exact h
  have hbounds : ∀ᶠ i in atTop,
      Real.sqrt (1 - eps i) *
          (riemannianEDistOf (I := I) (g i) (w i) (z i)).toReal ≤
        (riemannianEDistOf (I := J) (h i) (F i (w i)) (F i (z i))).toReal ∧
      (riemannianEDistOf (I := J) (h i) (F i (w i)) (F i (z i))).toReal ≤
        Real.sqrt (1 + eps i) *
          (riemannianEDistOf (I := I) (g i) (w i) (z i)).toReal := by
    filter_upwards [hcmp, hpoints, hnonneg,
      heps.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with i hc hp he hhalf
    have hm : 1 / 2 < Real.sqrt (1 - eps i) := by
      have hpos : 0 ≤ 1 - eps i := by linarith
      have hs := Real.sq_sqrt hpos
      nlinarith [Real.sqrt_nonneg (1 - eps i)]
    have hM : Real.sqrt (1 + eps i) < 2 := by
      have hpos : 0 ≤ 1 + eps i := by linarith
      have hs := Real.sq_sqrt hpos
      nlinarith [Real.sqrt_nonneg (1 + eps i)]
    have hroom : Real.sqrt (1 + eps i) * (3 * r) < Real.sqrt (1 - eps i) * R := by
      have h1 : Real.sqrt (1 + eps i) * (3 * r) ≤ 2 * (3 * r) :=
        mul_le_mul_of_nonneg_right hM.le (by positivity)
      have h2 : R / 2 < Real.sqrt (1 - eps i) * R := by nlinarith
      linarith
    exact Geometry.Comparison.crossModel_toReal_transfer
      (g i) (h i) (F i) (p i) hR he (by linarith) hr hc.1 hc.2.1 hc.2.2 hroom
      (w i) hp.1 (z i) hp.2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [one_mul] using hlo.mul hdist)
    (by simpa only [one_mul] using hup.mul hdist)
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)


namespace Geometry.Metric.Convergence

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {W : Type*} [MetricSpace W] [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
  [SigmaCompactSpace W]
  {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
  {d : ℕ → ℝ}


omit [SigmaCompactSpace W] in
theorem tendsto_source_distance_zero_of_rescaled_distance_zero
    (H : Comparison.Ends.FiniteHorn g) (ray : EndRay H.endpoint) {R : ℝ} (hR : 0 < R)
    (hQ : ∀ i, 0 < metricScalarAt g (ray.point (d i)))
    (target : ∀ i, SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (M i))
    (F : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W (M i) ∞)
    (hcompare : ∀ᶠ i in atTop,
      let scaled := scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g
      let ball := riemannianClosedBallOf scaled (ray.point (d i)) R
      ball ⊆ (F i).source ∧
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => scaled) (fun _ => target i) (F i)
        ball {0} 0 (1 / ((i : ℝ) + 2))))
    {l : Filter ℕ} (hl : l ≤ atTop) (w v : ℕ → W)
    (hpoints : ∀ᶠ i in l,
      Neck.metricDistance (scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g)
        (ray.point (d i)) (w i) ≤ R / 16 ∧
      Neck.metricDistance (scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g)
        (ray.point (d i)) (v i) ≤ R / 16)
    (hzero : Tendsto (fun i => Neck.metricDistance
      (scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g) (w i) (v i)) l (𝓝 0)) :
    Tendsto (fun i => Neck.metricDistance (target i) (F i (w i)) (F i (v i))) l (𝓝 0) := by
  let scaled := fun i => scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g
  have hfinite (i : ℕ) (x y : W) : riemannianEDistOf (scaled i) x y ≠ ⊤ := by
    dsimp only [scaled]
    rw [edistOf_scale, H.edist_eq_ofReal_dist]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
    (show Tendsto (fun i => 2 * Neck.metricDistance (scaled i) (w i) (v i)) l (𝓝 0) by
      simpa only [mul_zero] using tendsto_const_nhds.mul hzero)
  filter_upwards [hl hcompare, hpoints] with i hc hp
  obtain ⟨cmp⟩ := hc.2
  have hupper : ∀ z ∈ riemannianClosedBallOf (scaled i) (ray.point (d i)) R,
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z, (target i).inner (F i z)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F i) z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F i) z v) ≤
        (2 : ℝ) ^ 2 * (scaled i).inner z v v := by
    intro z hz v
    have hu := (cmp.equivalence 0 (by simp) z hz v).2
    rw [cmp.pullback_eq 0 z hz (fun _ => v)] at hu
    have heps : 1 / ((i : ℝ) + 2) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      linarith [Nat.cast_nonneg (α := ℝ) i]
    have hv := HasCurvDerivBound.inner_self_nonneg (scaled i) z v
    change (target i).inner (F i z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F i) z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F i) z v) ≤
      (1 + 1 / ((i : ℝ) + 2)) * (scaled i).inner z v v at hu
    nlinarith
  have hmem (z : W) (hz : Neck.metricDistance (scaled i) (ray.point (d i)) z ≤ R / 16) :
      z ∈ riemannianClosedBallOf (scaled i) (ray.point (d i)) (R / 16) := by
    apply (ENNReal.toReal_le_toReal (hfinite i _ _) ENNReal.ofReal_ne_top).mp
    simpa only [Neck.metricDistance, ENNReal.toReal_ofReal (by positivity : 0 ≤ R / 16)] using hz
  have hu := Geometry.Comparison.crossModel_edist_le_of_metric_upper (scaled i) (target i) (F i)
    (ray.point (d i)) (L := 2) (by norm_num) (by positivity : 0 ≤ R / 16)
    (by linarith : 3 * (R / 16) < R) hc.1 hupper (hmem _ hp.1) (hmem _ hp.2)
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinite i (w i) (v i))) hu
  simpa only [Neck.metricDistance, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] using hr

end Geometry.Metric.Convergence

end DifferentialGeometry
