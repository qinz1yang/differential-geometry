module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.SmoothCompactness
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.AmbientQuadraticControl
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.ScalarRescaling
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Distance
public import DifferentialGeometry.Geometry.Comparison.Noncollapse.Pointed
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import DifferentialGeometry.Analysis.Asymptotics.EventualBounds
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSource
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.SourceBallCapture
public import DifferentialGeometry.Geometry.Comparison.BallCapture
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry

public section

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold Metric Filter Topology
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.Analysis.Asymptotics
namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
universe u w

section Convergence

variable {X : PointedRiemannianSeq.{u, 0, 0} ThreeModel}
  {L : PointedRiemannianManifold.{u, 0, 0} ThreeModel} {σ : ℕ → ℕ}
  {Φ : Convergence.PointedRiemannianConvergenceMaps X L σ}

theorem metric_upper_of_canonical (M : Convergence.MetricConvergenceData Φ)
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
  obtain ⟨N, hN⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.exists_pointed_full_ambient_quadratic_control
    M hreference K hK (D ^ 2 - 1) (by nlinarith)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro y hy w
  have hh := (abs_le.mp ((hN n hn).2 y hy w)).2
  change (X.obj (σ n)).metric.inner (Φ.partialDiffeomorph n y)
      (mfderiv ThreeModel ThreeModel (Φ.partialDiffeomorph n) y w)
      (mfderiv ThreeModel ThreeModel (Φ.partialDiffeomorph n) y w) - L.metric.inner y w w ≤
    (D ^ 2 - 1) * L.metric.inner y w w at hh
  nlinarith

theorem tendsto_edist_map_of_inverse (M : Convergence.MetricConvergenceData Φ)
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


section MetricSource

universe uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

omit [I.Boundaryless] in
theorem eventually_subset_source_of_metricSourceConvergesOn
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}
    {F : Convergence.PointedRiemannianConvergenceMaps (I := I) X L phi}
    {Dm : ∀ k : ℕ, Convergence.MetricSourceData (I := I) F k} {K : Set L.M} {p : ℕ}
    (h : Convergence.metricSourceConvergesOn (I := I) F Dm K p) :
    ∀ᶠ k : ℕ in Filter.atTop, K ⊆ F.source k := by
  obtain ⟨k0, hk0⟩ := h 1 zero_lt_one
  exact Filter.eventually_atTop.2 ⟨k0, fun k hk => (hk0 k hk).1⟩

end MetricSource

section MetricSourceCapture

theorem metricSourceCapture_of_metricComparisonOn
    {X : PointedRiemannianSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)}
    {Lp : PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)} {phi : ℕ → ℕ}
    (F : Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) X Lp phi)
    (hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Lp.metric)
    (h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Lp.M) (hzero : h 0 = Lp.metric)
    (g : ∀ i : ℕ, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (X.obj (phi i)).M)
    (gzero : ∀ i : ℕ, g i 0 = (X.obj (phi i)).metric)
    (hcmp : ∀ K : Set Lp.M, IsCompact K → ∀ A : ℝ, 0 < A →
      ∀ order : ℕ, ∀ eta : ℝ, 0 < eta → ∀ᶠ i in Filter.atTop,
        K ⊆ (F.partialDiffeomorph i).source ∧
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn h (g i) (F.partialDiffeomorph i) K
          (Set.Icc (-A) 0) order eta)) :
    Convergence.MetricSourceCapture F := by
  let : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]⟩
  intro r hr
  set R : ℝ := 2 * r + 1 with hRdef
  have hR : 0 < R := by rw [hRdef]; positivity
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hK : IsCompact (riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (h 0) Lp.basepoint R) := by
    rw [hzero]
    exact RiemannianMetricComplete.closedEBall_isCompact (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) hcomplete Lp.basepoint R
  have hev := hcmp (riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (h 0) Lp.basepoint R) hK 1
    (by norm_num) 0 (1 / 2) (by norm_num)
  filter_upwards [hev] with i hi
  obtain ⟨hsrc, ⟨C⟩⟩ := hi
  have hlower : ∀ y ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (h 0) Lp.basepoint R,
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        (h 0).inner y v v ≤ Real.sqrt 2 ^ 2 *
          (g i 0).inner (F.partialDiffeomorph i y)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) y v)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) y v) := by
    intro y hy v
    have hh := (C.equivalence 0 ⟨by norm_num, le_rfl⟩ y hy v).1
    rw [C.pullback_eq 0 y hy (fun _ => v)] at hh
    have hh' : (1 - 1 / 2) * (h 0).inner y v v ≤
        (g i 0).inner (F.partialDiffeomorph i y)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) y v)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) y v) := hh
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hcap := Comparison.PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower (h 0) (g i 0)
    (F.partialDiffeomorph i) Lp.basepoint hR hsqrt hK hsrc hlower
  have hr' : r ≤ R / Real.sqrt 2 := by
    rw [le_div_iff₀ hsqrt, hRdef]
    have h2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    nlinarith [hr.le, h2]
  intro y hy
  have hy' : y ∈ riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g i 0)
      (F.partialDiffeomorph i Lp.basepoint) (R / Real.sqrt 2) := by
    rw [gzero i, F.basepoint_map i]
    exact DifferentialGeometry.riemannianBallOf_mono _ _ hr' hy
  obtain ⟨z, hz, hzy⟩ := hcap hy'
  exact ⟨z, hsrc hz, hzy⟩

end MetricSourceCapture

end Convergence

private theorem slow_reindex_le_of_strictMono {T s : ℕ → ℝ} {σ : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, ∀ i, n ≤ i → T (σ n) ≤ s i) {k : ℕ → ℕ} (hk : StrictMono k) :
    ∀ᶠ n in atTop, T (σ n) ≤ s (k n) := by
  filter_upwards [h] with n hn
  exact hn (k n) (hk.id_le n)

private theorem inner_self_nonneg_secondBlowup {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
    (g : SmoothRiemannianMetric ThreeModel M) (y : M)
    (v : TangentSpace ThreeModel y) : 0 ≤ g.inner y v v := by
  by_cases hv : v = 0
  · subst hv
    simp
  · exact (g.pos y v hv).le

theorem exists_secondBlowup_comparison
    (X : PointedRiemannianSeq.{u, 0, 0} ThreeModel) (f : ℕ → ℕ)
    (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (maps : Convergence.PointedRiemannianConvergenceMaps X L f) (conv : Convergence.MetricConvergenceData maps)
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
  have hcmp := Convergence.exists_scalar_rescaled_source_comparison X f L maps conv hcanonical W x hR hQ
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
    (maps : Convergence.PointedRiemannianConvergenceMaps X L f) (conv : Convergence.MetricConvergenceData maps)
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
  {Φ : Convergence.PointedRiemannianConvergenceMaps (I := I) X L subseq}

theorem tensor_noncollapsed_of_growing_scales
    (C : Convergence.MetricConvergenceData Φ)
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
  refine DifferentialGeometry.Geometry.Comparison.Noncollapse.tensor_noncollapsed_of_eventually_pointed_canonical_convergence
    C hcanonical hcomplete kappa ?_
  intro r' hr'
  filter_upwards [hradii.eventually_ge_atTop r'] with i hi p hp
  exact hsource (subseq i) p r' hr' hi hp

end TensorNoncollapse

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit
