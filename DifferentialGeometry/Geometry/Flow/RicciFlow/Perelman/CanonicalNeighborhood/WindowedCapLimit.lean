module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalToleranceMonotone
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ComparisonDistanceConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedNeckLimit

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Riemannian

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold Topology.Manifold.ThreeSpaceModel ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem LocalCap.eventually_transport_of_windowed_models
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (Geometry.Metric.Comparison.MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {eps alpha : ℝ} {p : L.M} {U : Set L.M} (cap : LocalCap L.S eps p 0 U)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance alpha) :
    ∀ᶠ i in atTop, ∃ cap' : LocalCap (S (phi i)) (2 * alpha)
        ((W (phi i)).embedding (F.map i p)) (t (phi i))
        ((Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' U),
      cap'.tube = (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i)
        (W (phi i)).embedding) '' cap.tube ∧
      cap'.core.carrier = (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i)
        (W (phi i)).embedding) '' cap.core.carrier ∧
      cap'.tubeMap = cap.tubeMap.trans
        (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) := by
  classical
  let Psi := fun i => Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  have hnecks : ∀ j : Fin cap.chain.count, ∀ᶠ i in atTop,
      ∃ nk : StrongNeck (S (phi i)) (2 * alpha) (Psi i (cap.chain.centers j)) (t (phi i)),
        nk.map = Geometry.Metric.partialDiffeomorphTransMixed (cap.chain.necks j).map (Psi i) := by
    intro j
    exact (cap.chain.necks j).eventually_transport_of_windowed_models hS W hdelta hreg
      L hcomplete hphi F hcmp ha hsmall heps
  have hsource : ∀ᶠ i in atTop, U ⊆ (Psi i).source := by
    have hh := WindowedModelWitness.eventually_composed_comparison hS W hdelta
      (fun i s hs => ((W i).normalized_window (hreg i)).2 hs) L hcomplete hphi F hcmp
      cap.isCompact_carrier zero_lt_one 0 zero_lt_one
    exact hh.mono fun _ hi => hi.1
  have htol : eps ≤ 2 * alpha :=
    heps.le.trans ((Geometry.Neck.neckModelTolerance_le alpha).trans (by linarith))
  filter_upwards [eventually_all.mpr hnecks, hsource] with i hi hsrc
  choose necks hmap using hi
  refine ⟨LocalCap.mapOfNeckFamily (cap.monoEps htol hsmall) (Psi i) hsrc
    necks (fun j => hmap j), rfl, rfl, rfl⟩

theorem LocalCap.eventually_transport_with_depth_of_windowed_models
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (Geometry.Metric.Comparison.MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {eps alpha : ℝ} {U : Set L.M} (cap : LocalCap L.S eps L.basepoint 0 U)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance alpha)
    (hfar : ∀ y ∈ cap.tube, 10000 < Geometry.Metric.metricDistance (L.S.base.metric 0) L.basepoint y) :
    ∀ᶠ i in atTop, ∃ cap' : LocalCap (S (phi i)) (2 * alpha) (x (phi i)) (t (phi i))
        ((Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' U),
      (∀ z ∈ cap'.tube,
        10000 / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) ≤
          Geometry.Metric.metricDistance ((S (phi i)).base.metric (t (phi i))) (x (phi i)) z) ∧
      cap'.tube = (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i)
        (W (phi i)).embedding) '' cap.tube ∧
      cap'.core.carrier = (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i)
        (W (phi i)).embedding) '' cap.core.carrier ∧
      cap'.tubeMap = cap.tubeMap.trans
        (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) := by
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace ThreeSpace L.M := L.charted
  let _ : IsManifold Topology.Manifold.ThreeSpaceModel ∞ L.M := L.smooth
  let _ : ∀ j, IsManifold Topology.Manifold.ThreeSpaceModel 1 (M j) := fun j => inferInstance
  let _ : IsManifold Topology.Manifold.ThreeSpaceModel 1 L.M := inferInstance
  have hcont : Continuous (fun y : L.M => Geometry.Metric.metricDistance (L.S.base.metric 0) L.basepoint y) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (ENNReal.continuousAt_toReal
      (riemannianEDistOf_ne_top (L.S.base.metric 0) L.basepoint y)).comp
        (continuous_riemannianEDist (L.S.base.metric 0) L.basepoint).continuousAt
  let z : Sphere 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hne : cap.tube.Nonempty := by
    refine ⟨cap.tubeMap (z, 0), ?_⟩
    rw [← cap.tube_eq]
    exact ⟨(z, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
  obtain ⟨y0, hy0, hmin⟩ := cap.isCompact_tube.exists_isMinOn hne hcont.continuousOn
  let d := Geometry.Metric.metricDistance (L.S.base.metric 0) L.basepoint y0
  have hd : 10000 < d := hfar y0 hy0
  have hd0 : 0 < d := lt_trans (by norm_num : (0 : ℝ) < 10000) hd
  let eta := min (1 / 4 : ℝ) ((d - 10000) / (2 * d))
  have hden : 0 < 2 * d := mul_pos (by norm_num) hd0
  have heta : 0 < eta := lt_min (by norm_num) (div_pos (sub_pos.mpr hd) hden)
  have heta4 : eta ≤ 1 / 4 := min_le_left _ _
  have hsurvive : 10000 ≤ Real.sqrt (1 - eta) * d := by
    have hgap := (le_div_iff₀ hden).mp
      (min_le_right (1 / 4 : ℝ) ((d - 10000) / (2 * d)))
    have hroot : 1 - eta ≤ Real.sqrt (1 - eta) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith only [mul_nonneg heta.le (by linarith only [heta4] : 0 ≤ 1 - eta)]
    exact (show 10000 ≤ (1 - eta) * d by nlinarith only [hgap, hd]).trans
      (mul_le_mul_of_nonneg_right hroot hd0.le)
  let Psi := fun i => Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  let g := fun i => rescaledMetric (S (phi i)) (t (phi i))
    ((S (phi i)).scalar (t (phi i)) (x (phi i))) (W (phi i)).scalar_pos
  have hcompare (K : Set L.M) (hK : IsCompact K) : ∀ᶠ i in atTop,
      K ⊆ (Psi i).source ∧
        Nonempty (Geometry.Metric.Comparison.MetricComparisonOn L.S.base.metric (g i) (Psi i) K (Icc (-1 : ℝ) 0) 0 eta) :=
    WindowedModelWitness.eventually_composed_comparison hS W hdelta
      (fun i s hs => ((W i).normalized_window (hreg i)).2 hs) L hcomplete hphi F hcmp
      hK zero_lt_one 0 heta
  have hc : RiemannianMetricComplete (L.S.base.metric 0) :=
    ⟨MetricComplete.complete (L.atTime 0) hcomplete⟩
  have hdist := Geometry.Metric.Comparison.eventually_metricDistance_bounds_on_compact_of_comparisons
    L.S.base.metric g Psi (show (0 : ℝ) ∈ Icc (-1 : ℝ) 0 by norm_num)
    heta.le (lt_of_le_of_lt heta4 (by norm_num : (1 / 4 : ℝ) < 1))
    hc hcompare (cap.isCompact_tube.insert L.basepoint)
  have hcaps := cap.eventually_transport_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp ha hsmall heps
  filter_upwards [hdist, hcaps] with i hdi hci
  obtain ⟨cap', htube, hcore, hmap⟩ := hci
  have hbase : Psi i L.basepoint = x (phi i) := by
    change (W (phi i)).embedding (F.map i L.basepoint) = x (phi i)
    have hb : F.map i L.basepoint = (W (phi i)).model.basepoint := F.basepoint_map i
    rw [hb, (W (phi i)).base_map]
  have hdeep : ∀ z ∈ cap'.tube,
      10000 / Real.sqrt ((S (phi i)).scalar (t (phi i)) (Psi i L.basepoint)) ≤
        Geometry.Metric.metricDistance ((S (phi i)).base.metric (t (phi i))) (Psi i L.basepoint) z := by
    intro z hz
    rw [htube] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have hlo := (hdi L.basepoint (mem_insert _ _) y (mem_insert_of_mem _ hy)).1
    have hlower : 10000 ≤ Geometry.Metric.metricDistance (g i 0) (Psi i L.basepoint) (Psi i y) :=
      hsurvive.trans ((mul_le_mul_of_nonneg_left (hmin hy) (Real.sqrt_nonneg _)).trans hlo)
    simp only [g, rescaledMetric, parabolicTime_zero, Geometry.Metric.metricDistance, edistOf_scale,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hlower
    rw [hbase] at hlower ⊢
    exact (div_le_iff₀ (Real.sqrt_pos.mpr (W (phi i)).scalar_pos)).mpr (by
      simpa only [mul_comm, Geometry.Metric.metricDistance] using hlower)
  have hout : ∃ cap' : LocalCap (S (phi i)) (2 * alpha) (Psi i L.basepoint)
        (t (phi i)) (Psi i '' U),
      (∀ z ∈ cap'.tube,
        10000 / Real.sqrt ((S (phi i)).scalar (t (phi i)) (Psi i L.basepoint)) ≤
          Geometry.Metric.metricDistance ((S (phi i)).base.metric (t (phi i))) (Psi i L.basepoint) z) ∧
      cap'.tube = Psi i '' cap.tube ∧ cap'.core.carrier = Psi i '' cap.core.carrier ∧
      cap'.tubeMap = cap.tubeMap.trans (Psi i) :=
    ⟨cap', hdeep, htube, hcore, hmap⟩
  rwa [hbase] at hout

theorem LocalCap.eventually_canonicalAlternative_of_windowed_models
    {D : ℕ → RealTimeInterval} {S : ∀ i, SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M i) (D i)}
    (hS : ∀ i, IsSolutionOn (S i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (Geometry.Metric.Comparison.MetricComparisonOn L.S.base.metric (W (phi i)).model.S.base.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {eps alpha C : ℝ} {U : Set L.M} (cap : LocalCap L.S eps L.basepoint 0 U)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance alpha)
    (hfar : ∀ y ∈ cap.tube, 20000 ≤ Geometry.Metric.metricDistance (L.S.base.metric 0) L.basepoint y) :
    ∀ᶠ i in atTop, Nonempty (CanonicalAlternative (S (phi i)) (2 * alpha) C
      (x (phi i)) (t (phi i))
      ((Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' U)) := by
  filter_upwards [cap.eventually_transport_with_depth_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp ha hsmall heps (by
      intro y hy
      exact lt_of_lt_of_le (by norm_num : (10000 : ℝ) < 20000) (hfar y hy))] with i hi
  obtain ⟨cap', hdeep, _⟩ := hi
  exact ⟨CanonicalAlternative.cap cap' hdeep⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
