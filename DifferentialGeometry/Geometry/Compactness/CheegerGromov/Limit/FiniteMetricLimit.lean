module

public import DifferentialGeometry.Geometry.Comparison.CheegerGromov.Limit.SmoothCompactness
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.AmbientQuadraticControl
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.ScalarRescaling
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Distance
public import DifferentialGeometry.Geometry.Comparison.Noncollapse.Pointed
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import DifferentialGeometry.Analysis.Asymptotics.EventualBounds

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold Metric Filter Topology
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.MetricGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Analysis.Asymptotics
namespace DifferentialGeometry.CheegerGromovCompactness
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
universe u w

section Convergence

variable {X : PointedRiemannianSeq.{u, 0, 0} ThreeModel}
  {L : PointedRiemannianManifold.{u, 0, 0} ThreeModel} {σ : ℕ → ℕ}
  {Φ : PointedRiemannianConvergenceMaps X L σ}

theorem metric_upper_of_canonical (M : MetricConvergenceData Φ)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData Φ n) :
    ∀ K : Set L.M, IsCompact K → ∀ D : ℝ, 1 < D → ∀ᶠ n in atTop,
      ∀ y ∈ K, ∀ w : TangentSpace ThreeModel y,
        (X.obj (σ n)).metric.inner (Φ.partialDiffeomorph n y)
          (mfderiv ThreeModel ThreeModel (Φ.partialDiffeomorph n) y w)
          (mfderiv ThreeModel ThreeModel (Φ.partialDiffeomorph n) y w) ≤
            D ^ 2 * L.metric.inner y w w := by
  have hreference (n : ℕ) : (M.domain n).referenceMetric = (M.domain n).limitMetric := by
    rw [hcanonical n]
    rfl
  intro K hK D hD
  obtain ⟨N, hN⟩ := DifferentialGeometry.CheegerGromovCompactness.exists_pointed_full_ambient_quadratic_control
    M hreference K hK (D ^ 2 - 1) (by nlinarith)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro y hy w
  have hh := (abs_le.mp ((hN n hn).2 y hy w)).2
  change (X.obj (σ n)).metric.inner (Φ.partialDiffeomorph n y)
      (mfderiv ThreeModel ThreeModel (Φ.partialDiffeomorph n) y w)
      (mfderiv ThreeModel ThreeModel (Φ.partialDiffeomorph n) y w) - L.metric.inner y w w ≤
    (D ^ 2 - 1) * L.metric.inner y w w at hh
  nlinarith

theorem tendsto_edist_map_of_inverse (M : MetricConvergenceData Φ)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData Φ n)
    {x : L.M} (y : ∀ n, (X.obj (σ n)).M) (hy : ∀ᶠ n in atTop, y n ∈ Φ.target n)
    (hz : Tendsto (fun n => (Φ.partialDiffeomorph n).symm (y n)) atTop (𝓝 x)) :
    Tendsto (fun n => riemannianEDistOf (X.obj (σ n)).metric (Φ.map n x) (y n))
      atTop (𝓝 0) := by
  have hdist := Φ.tendsto_edist_map_zero (metric_upper_of_canonical M hcanonical) hz
  apply hdist.congr'
  filter_upwards [hy] with n hn
  have hinv : Φ.partialDiffeomorph n ((Φ.partialDiffeomorph n).symm (y n)) = y n :=
    (Φ.partialDiffeomorph n).right_inv hn
  change riemannianEDistOf _ _ (Φ.partialDiffeomorph n
    ((Φ.partialDiffeomorph n).symm (y n))) = _
  rw [hinv]
  rfl

end Convergence

private theorem slow_reindex_le_of_strictMono {T s : ℕ → ℝ} {σ : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, ∀ i, n ≤ i → T (σ n) ≤ s i) {k : ℕ → ℕ} (hk : StrictMono k) :
    ∀ᶠ n in atTop, T (σ n) ≤ s (k n) := by
  filter_upwards [h] with n hn
  exact hn (k n) (hk.id_le n)

private theorem inner_self_nonneg_secondBlowup {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    (g : SmoothRiemannianMetric ThreeModel M) (y : M)
    (v : TangentSpace ThreeModel y) : 0 ≤ g.inner y v v := by
  by_cases hv : v = 0
  · subst hv
    simp
  · exact (g.pos y v hv).le

theorem exists_secondBlowup_comparison
    (X : PointedRiemannianSeq.{u, 0, 0} ThreeModel) (f : ℕ → ℕ)
    (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (maps : PointedRiemannianConvergenceMaps X L f) (conv : MetricConvergenceData maps)
    (hcanonical : ∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i)
    (W : TopologicalSpace.Opens L.M) (x : ℕ → W) {R : ℝ} (hR : 0 < R)
    (hQ : ∀ n, 2 ≤ metricScalarAt L.metric (x n : L.M))
    (hcompact : ∀ n, IsCompact (riemannianClosedBallOf (L.metric.restrictOpen W) (x n)
      (4 * R / Real.sqrt (metricScalarAt L.metric (x n : L.M))))) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ q : ℕ → ℝ, ∃ hq : ∀ n, 0 < q n, (∀ n, 1 ≤ q n) ∧
      Tendsto (fun n => q n / metricScalarAt L.metric (x n : L.M)) atTop (𝓝 1) ∧
      ∃ B : ∀ n, PartialDiffeomorph ThreeModel ThreeModel W (X.obj (f (k n))).M ∞,
        (∀ n, riemannianClosedBallOf (scaleMetric (q n) (hq n) (L.metric.restrictOpen W))
          (x n) R ⊆ (B n).source) ∧
        (∀ n, riemannianClosedBallOf (scaleMetric (q n) (hq n) (X.obj (f (k n))).metric)
          (B n (x n)) (R / 4) ⊆
            (B n) '' riemannianClosedBallOf (scaleMetric (q n) (hq n) (L.metric.restrictOpen W))
              (x n) R) ∧
        ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
          ∀ y ∈ riemannianClosedBallOf (scaleMetric (q n) (hq n) (L.metric.restrictOpen W))
            (x n) R, ∀ v : TangentSpace ThreeModel y,
            (1 - eta) * (scaleMetric (q n) (hq n) (L.metric.restrictOpen W)).inner y v v ≤
              (scaleMetric (q n) (hq n) (X.obj (f (k n))).metric).inner (B n y)
                (mfderiv ThreeModel ThreeModel (B n) y v)
                (mfderiv ThreeModel ThreeModel (B n) y v) ∧
            (scaleMetric (q n) (hq n) (X.obj (f (k n))).metric).inner (B n y)
                (mfderiv ThreeModel ThreeModel (B n) y v)
                (mfderiv ThreeModel ThreeModel (B n) y v) ≤
              (1 + eta) * (scaleMetric (q n) (hq n) (L.metric.restrictOpen W)).inner y v v := by
  have hcmp := exists_scalar_rescaled_source_comparison X f L maps conv hcanonical W x hR hQ
    hcompact
  obtain ⟨k, hk, hq1, hrest⟩ := hcmp
  let q : ℕ → ℝ := fun n => metricScalarAt (X.obj (f (k n))).metric
    (maps.partialDiffeomorph (k n) (x n : L.M))
  have hqpos : ∀ n, 0 < q n := fun n => lt_of_lt_of_le zero_lt_one (hq1 n)
  let inc := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := ThreeModel) W
    ⟨x 0⟩
  refine ⟨k, hk, q, hqpos, hq1, hrest.1, fun n => inc.trans (maps.partialDiffeomorph (k n)),
    fun n => (hrest.2 n).2.1, fun n => (hrest.2 n).2.2.2.1, fun eta heta => ?_⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 2) ≤ eta := by
    have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      squeeze_zero (fun n => by positivity)
        (fun n => one_div_le_one_div_of_le (by positivity) (by linarith))
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact hlim.eventually (ge_mem_nhds heta)
  filter_upwards [hsmall] with n hn y hy v
  have hb := ((hrest.2 n).2.2.1 y hy v)
  have h0 := inner_self_nonneg_secondBlowup
    (scaleMetric (q n) (hqpos n) (L.metric.restrictOpen W)) y v
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) h0) hb.1
  · exact le_trans hb.2 (mul_le_mul_of_nonneg_right (by linarith) h0)

theorem exists_slow_secondBlowup_comparison
    (X : PointedRiemannianSeq.{u, 0, 0} ThreeModel) (f : ℕ → ℕ)
    (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (maps : PointedRiemannianConvergenceMaps X L f) (conv : MetricConvergenceData maps)
    (hcanonical : ∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i)
    (W : TopologicalSpace.Opens L.M) (x : ℕ → W) {R : ℝ} (hR : 0 < R)
    (hQ : ∀ n, 2 ≤ metricScalarAt L.metric (x n : L.M))
    (hcompact : ∀ n, IsCompact (riemannianClosedBallOf (L.metric.restrictOpen W) (x n)
      (4 * R / Real.sqrt (metricScalarAt L.metric (x n : L.M)))))
    (T : ℕ → ℝ) {s : ℕ → ℝ} (hs : Tendsto (fun i => s (f i)) atTop atTop) :
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧
    ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ᶠ n in atTop, T (σ n) ≤ s (f (k n))) ∧
    ∃ q : ℕ → ℝ, ∃ hq : ∀ n, 0 < q n, (∀ n, 1 ≤ q n) ∧
      Tendsto (fun n => q n / metricScalarAt L.metric (x (σ n) : L.M)) atTop (𝓝 1) ∧
      ∃ B : ∀ n, PartialDiffeomorph ThreeModel ThreeModel W (X.obj (f (k n))).M ∞,
        (∀ n, riemannianClosedBallOf (scaleMetric (q n) (hq n) (L.metric.restrictOpen W))
          (x (σ n)) R ⊆ (B n).source) ∧
        (∀ n, riemannianClosedBallOf (scaleMetric (q n) (hq n) (X.obj (f (k n))).metric)
          (B n (x (σ n))) (R / 4) ⊆
            (B n) '' riemannianClosedBallOf (scaleMetric (q n) (hq n) (L.metric.restrictOpen W))
              (x (σ n)) R) ∧
        ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
          ∀ y ∈ riemannianClosedBallOf (scaleMetric (q n) (hq n) (L.metric.restrictOpen W))
            (x (σ n)) R, ∀ v : TangentSpace ThreeModel y,
            (1 - eta) * (scaleMetric (q n) (hq n) (L.metric.restrictOpen W)).inner y v v ≤
              (scaleMetric (q n) (hq n) (X.obj (f (k n))).metric).inner (B n y)
                (mfderiv ThreeModel ThreeModel (B n) y v)
                (mfderiv ThreeModel ThreeModel (B n) y v) ∧
            (scaleMetric (q n) (hq n) (X.obj (f (k n))).metric).inner (B n y)
                (mfderiv ThreeModel ThreeModel (B n) y v)
                (mfderiv ThreeModel ThreeModel (B n) y v) ≤
              (1 + eta) * (scaleMetric (q n) (hq n) (L.metric.restrictOpen W)).inner y v v := by
  obtain ⟨σ, hσ, hT⟩ := exists_slow_reindex T hs
  obtain ⟨k, hk, q, hq, hq1, hratio, B, hsrc, hcap, hconv⟩ :=
    exists_secondBlowup_comparison X f L maps conv hcanonical W (fun n => x (σ n)) hR
      (fun n => hQ (σ n)) (fun n => hcompact (σ n))
  exact ⟨σ, hσ, k, hk, slow_reindex_le_of_strictMono hT hk, q, hq, hq1, hratio, B, hsrc,
    hcap, hconv⟩


section TensorNoncollapse

universe uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  {Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq}

theorem tensor_noncollapsed_of_growing_scales
    (C : MetricConvergenceData Φ)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k)
    (hcomplete : MetricComplete (I := I) L) (kappa : ℝ) (radii : ℕ → ℝ)
    (hradii : Tendsto (fun k => radii (subseq k)) atTop atTop)
    (hsource : ∀ (i : ℕ) (p : (X.obj i).M) (r : ℝ), 0 < r → r ≤ radii i →
      (∀ y ∈ riemannianBallOf (X.obj i).metric p r,
        r ^ 4 * normSq0S (X.obj i).metric y 4 (metricRm04At (X.obj i).metric y) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := (X.obj i).M) (X.obj i).metric
          (riemannianBallOf (X.obj i).metric p r)) :
    ∀ (z : L.M) (r : ℝ), 0 < r →
      (∀ x ∈ riemannianBallOf L.metric z r,
        r ^ 4 * normSq0S L.metric x 4 (metricRm04At L.metric x) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := L.M) L.metric
          (riemannianBallOf L.metric z r) := by
  refine DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.tensor_noncollapsed_of_eventually_pointed_canonical_convergence
    C hcanonical hcomplete kappa ?_
  intro r' hr'
  filter_upwards [hradii.eventually_ge_atTop r'] with i hi p hp
  exact hsource (subseq i) p r' hr' hi hp

end TensorNoncollapse

end DifferentialGeometry.CheegerGromovCompactness
