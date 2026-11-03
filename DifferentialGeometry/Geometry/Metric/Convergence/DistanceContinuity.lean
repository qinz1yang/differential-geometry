module

public import DifferentialGeometry.Geometry.Comparison.MetricDistanceTransfer

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry

theorem tendsto_metricDistance_map_of_local_comparison
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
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
    exact DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn.crossModel_toReal_transfer
      (g i) (h i) (F i) (p i) hR he (by linarith) hr hc.1 hc.2.1 hc.2.2 hroom
      (w i) hp.1 (z i) hp.2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [one_mul] using hlo.mul hdist)
    (by simpa only [one_mul] using hup.mul hdist)
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

end DifferentialGeometry
