module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.IncompleteLocal
import all DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricAgreement

public section

set_option autoImplicit false

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (changeSourceMetric)
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence (canonicalSourceData_derivNormSupOn_eq_of_source_metric_eqOn)

private theorem eventually_lt_nat_add_one (R : ℝ) : ∀ᶠ n : ℕ in atTop, R < (n : ℝ) + 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop R] with n hn
  linarith

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem exists_complete_extensions_on_growing_balls
    (X : PointedRiemannianSeq.{u, uE, uH} I)
    (hcompact : ∀ R : ℝ, 0 < R →
      ∀ᶠ n in atTop, IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint R)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
      ∃ (g : ∀ n, SmoothRiemannianMetric I (X.obj (sigma n)).M)
        (U : ∀ n, Set (X.obj (sigma n)).M),
        (∀ n, RiemannianMetricComplete (g n)) ∧ (∀ n, IsOpen (U n)) ∧
        (∀ n : ℕ, riemannianClosedBallOf (X.obj (sigma n)).metric (X.obj (sigma n)).basepoint
          ((n : ℝ) + 1) ⊆ U n) ∧
        (∀ n, ∀ y ∈ U n, (g n).inner y = (X.obj (sigma n)).metric.inner y) ∧
        (∀ n y (v : TangentSpace I y),
          (X.obj (sigma n)).metric.inner y v v ≤ (g n).inner y v v) ∧
        (∀ n : ℕ, ∀ R : ℝ, R ≤ (n : ℝ) + 1 →
          riemannianBallOf (g n) (X.obj (sigma n)).basepoint R =
            riemannianBallOf (X.obj (sigma n)).metric (X.obj (sigma n)).basepoint R) ∧
        ∀ n : ℕ, ∀ R : ℝ, 0 ≤ R → R < (n : ℝ) + 1 →
          riemannianClosedBallOf (g n) (X.obj (sigma n)).basepoint R =
            riemannianClosedBallOf (X.obj (sigma n)).metric (X.obj (sigma n)).basepoint R := by
  classical
  choose sigma r g U hsigma hr hrlim hc hU hKU hsame hmono hopen hclosed using fun k : ℕ =>
    exists_complete_metric_extensions_on_growing_balls (I := I) X
      (rho := (k : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (fun R hR _ => hcompact R hR)
  have hex : ∀ k (prev : ℕ), ∃ n, prev < sigma k n ∧ (k : ℝ) + 1 < r k n := by
    intro k prev
    obtain ⟨N1, hN1⟩ := eventually_atTop.mp
      ((hsigma k).tendsto_atTop.eventually_gt_atTop prev)
    obtain ⟨N2, hN2⟩ := eventually_atTop.mp
      ((hrlim k).eventually (eventually_gt_nhds
        (show (k : ℝ) + 1 < (k : ℝ) + 2 by linarith)))
    exact ⟨max N1 N2, hN1 _ (le_max_left _ _), hN2 _ (le_max_right _ _)⟩
  obtain ⟨i0, hi0pos, hi0r⟩ := hex 0 0
  let sel : ℕ → ℕ := fun k =>
    Nat.rec i0 (fun k prev => Classical.choose (hex (k+1) (sigma k prev))) k
  have hsel_zero : sel 0 = i0 := rfl
  have hsel_succ (k : ℕ) :
      sel (k+1) = Classical.choose (hex (k+1) (sigma k (sel k))) := rfl
  have hi0r' : (1 : ℝ) < r 0 i0 := by simpa using hi0r
  have hsel0 : 0 < sigma 0 (sel 0) ∧ (1 : ℝ) < r 0 (sel 0) := by
    simpa only [hsel_zero] using ⟨hi0pos, hi0r'⟩
  have hsel (k : ℕ) :
      sigma k (sel k) < sigma (k+1) (sel (k+1)) ∧
        (k : ℝ) + 2 < r (k+1) (sel (k+1)) := by
    have h := Classical.choose_spec (hex (k+1) (sigma k (sel k)))
    rw [← hsel_succ k] at h
    have h2 := h.2
    push_cast at h2
    exact ⟨h.1, by linarith⟩
  let Sigma : ℕ → ℕ := fun k => sigma k (sel k)
  let G : ∀ k, SmoothRiemannianMetric I (X.obj (Sigma k)).M := fun k => g k (sel k)
  let UU : ∀ k, Set (X.obj (Sigma k)).M := fun k => U k (sel k)
  have hSigma : StrictMono Sigma := by
    apply strictMono_nat_of_lt_succ
    intro k
    simpa only [Sigma] using (hsel k).1
  have hRgt : ∀ k : ℕ, (k : ℝ) + 1 < r k (sel k) := by
    intro k
    cases k with
    | zero => simpa using hsel0.2
    | succ k =>
        have h := (hsel k).2
        have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by
          push_cast
          ring
        rwa [hcast]
  refine ⟨Sigma, hSigma, G, UU, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact hc n (sel n)
  · intro n
    exact hU n (sel n)
  · intro n
    exact (riemannianClosedBallOf_mono _ _ (hRgt n).le).trans (hKU n (sel n))
  · intro n y hy
    exact hsame n (sel n) y hy
  · intro n y v
    exact hmono n (sel n) y v
  · intro n R hR
    exact hopen n (sel n) R (hR.trans (hRgt n).le)
  · intro n R hR hRn
    exact hclosed n (sel n) R hR (lt_trans hRn (hRgt n))

theorem exists_pointed_convergence_of_eventually_compact_balls
    (X : PointedRiemannianSeq.{u, uE, uH} I) (hconn : ∀ n, ConnectedSpace (X.obj n).M)
    (hcompact : ∀ R : ℝ, 0 < R →
      ∀ᶠ n in atTop, IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint R))
    (hjets : ∀ R : ℝ, 0 < R → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (X.obj n) (X.obj n).basepoint R p C)
    (hvol : ∀ r R : ℝ, 0 < r → r < R → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I (X.obj n).M (X.obj n).metric
            (riemannianBallOf (X.obj n).metric x a)) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (L : PointedRiemannianManifold.{u, uE, uH} I)
        (F : Convergence.PointedRiemannianConvergenceMaps X L f) (C : Convergence.MetricConvergenceData F),
        (∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n) ∧
        MetricComplete L ∧ ConnectedSpace L.M ∧
        ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
          riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint R ⊆ F.target n := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨sigma, hsigma, g, U, hc, hU, hKU, heq, hmono, hopen, hclosed⟩ :=
    exists_complete_extensions_on_growing_balls X hcompact
  let Y : PointedRiemannianSeq.{u, uE, uH} I :=
    { obj := fun n => { X.obj (sigma n) with metric := g n } }
  have hYc : SeqMetricComplete Y := ⟨fun n => (hc n).complete⟩
  have hYconn (n) : ConnectedSpace (Y.obj n).M := hconn (sigma n)
  have hYjets : ∀ R : ℝ, 0 < R → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (Y.obj n) (Y.obj n).basepoint R p C := by
    intro R hR p
    obtain ⟨C, hC, hCbound⟩ := hjets R hR p
    refine ⟨C, hC, ?_⟩
    filter_upwards [hsigma.tendsto_atTop.eventually hCbound, eventually_lt_nat_add_one R]
      with n hn hRn
    intro x hx
    have hxg : x ∈ riemannianClosedBallOf (X.obj (sigma n)).metric
        (X.obj (sigma n)).basepoint R := by
      change x ∈ riemannianClosedBallOf (g n) (X.obj (sigma n)).basepoint R at hx
      rwa [hclosed n R hR.le hRn] at hx
    have hxU := hKU n (riemannianClosedBallOf_mono _ _ hRn.le hxg)
    change Curvature.CurvatureOperator.Derivatives.curvDerivNorm p (g n) x ≤ C
    rw [Curvature.CurvatureOperator.Derivatives.curvDerivNorm_eq_of_metric_eventuallyEq (g n) (X.obj (sigma n)).metric x
      (by
        filter_upwards [(hU n).mem_nhds hxU] with y hy
        intro v w
        exact congrArg (fun B => B v w) (heq n y hy)) p]
    exact hn x hxg
  have hYinj : ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n in atTop, ∀ x : (Y.obj n).M,
        riemannianEDistOf (Y.obj n).metric (Y.obj n).basepoint x ≤ ENNReal.ofReal r →
          Bounds.HasInjRadiusAt (Y.obj n) x η := by
    intro r hr
    obtain ⟨C, hC, hCbound⟩ := hjets (r + 1) (by linarith) 0
    obtain ⟨a, κ, ha, hκ, hra, hac, hv⟩ := hvol r (r + 1) hr (by linarith) C hC
    obtain ⟨iota, hiota, hinj⟩ :=
      DifferentialGeometry.Geometry.exists_uniform_injectivity_of_complete_metric_extension.{u}
        (I := I) hκ
    refine ⟨iota * a, mul_pos hiota ha, ?_⟩
    filter_upwards [hsigma.tendsto_atTop.eventually hCbound, hsigma.tendsto_atTop.eventually hv,
      eventually_lt_nat_add_one (r + 1)] with n hn hvn hRn
    intro x hx
    have hxg : x ∈ riemannianClosedBallOf (X.obj (sigma n)).metric
        (X.obj (sigma n)).basepoint r := by
      change x ∈ riemannianClosedBallOf (g n) (X.obj (sigma n)).basepoint r at hx
      rwa [hclosed n r hr.le (by linarith)] at hx
    exact hinj (X.obj (sigma n)) (g n) (U n) (hc n) (hU n) hr.le ha hra hac
      (fun z hz => hKU n (riemannianClosedBallOf_mono _ _ hRn.le hz)) (heq n) (hmono n)
      hn hvn x hxg
  obtain ⟨P, hdomain, href, hPconn, _, _, _⟩ :=
    exists_canonical_metric_compact_limit_with_source_geometry_of_local_curvature_injectivity
      Y hYc hYconn hYjets hYinj
  let L := P.limit
  let _ : ConnectedSpace L.M := hPconn
  let F := P.maps
  let Cd := P.convergence.metrics
  have hagree : ∀ R : ℝ, 0 < R → ∀ᶠ k in atTop,
      ∀ y ∈ riemannianBallOf (Y.obj (P.subseq k)).metric (Y.obj (P.subseq k)).basepoint R,
        (X.obj (sigma (P.subseq k))).metric.inner y = (Y.obj (P.subseq k)).metric.inner y := by
    intro R _
    filter_upwards [P.strictMono.tendsto_atTop.eventually (eventually_lt_nat_add_one R)]
      with k hk y hy
    change y ∈ riemannianBallOf (g (P.subseq k)) (X.obj (sigma (P.subseq k))).basepoint R at hy
    rw [hopen (P.subseq k) R hk.le] at hy
    have hy2 : riemannianEDistOf (X.obj (sigma (P.subseq k))).metric
        (X.obj (sigma (P.subseq k))).basepoint y ≤ ENNReal.ofReal R := le_of_lt hy
    exact (heq (P.subseq k) y (hKU (P.subseq k)
      (riemannianClosedBallOf_mono _ _ hk.le hy2))).symm
  let _ : PreconnectedSpace L.M := inferInstance
  have hupper : ∀ K : Set L.M, IsCompact K → ∀ᶠ k in atTop, K ⊆ F.source k ∧
      ∃ R : ℝ, 0 < R ∧ F.map k '' K ⊆
        riemannianBallOf (Y.obj (P.subseq k)).metric (Y.obj (P.subseq k)).basepoint R ∧
      ∀ y ∈ riemannianBallOf (Y.obj (P.subseq k)).metric (Y.obj (P.subseq k)).basepoint R,
        (X.obj (sigma (P.subseq k))).metric.inner y = (Y.obj (P.subseq k)).metric.inner y := by
    intro K hK
    obtain ⟨A, hA, himage⟩ :=
      F.exists_eventually_image_compact_subset_ball Cd href P.limit_complete hK
    filter_upwards [himage, hagree (A + 1) (by linarith)] with k hk hak
    refine ⟨hk.1, A + 1, by linarith, fun y hy => ?_, hak⟩
    exact lt_of_le_of_lt (hk.2 hy) (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by linarith, by linarith⟩)
  let gX : ∀ n, SmoothRiemannianMetric I (Y.obj n).M := fun n => (X.obj (sigma n)).metric
  let F' := Convergence.PointedRiemannianConvergenceMaps.changeSourceMetric F gX
  obtain ⟨C', hC', _⟩ := exists_metricConvergenceData_canonicalSourceData F' (by
    intro K hK p eps heps
    obtain ⟨N, hN⟩ := Cd.converges K hK p eps heps
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hupper K hK)
    refine ⟨max N J, fun k hk => ?_⟩
    have hkN := hN k ((le_max_left N J).trans hk)
    obtain ⟨hKsrc, R, _, himg, hag⟩ := hJ k ((le_max_right N J).trans hk)
    let V : Set (Y.obj (P.subseq k)).M :=
      riemannianBallOf (Y.obj (P.subseq k)).metric (Y.obj (P.subseq k)).basepoint R
    have hV : IsOpen V := isOpen_lt (by
      unfold riemannianEDistOf
      exact Comparison.Distance.continuous_riemannianEDist _ _) continuous_const
    let W : TopologicalSpace.Opens L.M := ⟨F.source k ∩ F.map k ⁻¹' V,
      (F.partialDiffeomorph k).contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
        (F.partialDiffeomorph k).open_source hV⟩
    rw [canonicalSourceData_derivNormSupOn_eq_of_source_metric_eqOn F gX k W inter_subset_left K
      (fun x hx => ⟨hKsrc hx, himg ⟨x, hx, rfl⟩⟩) p (fun x hx => hag _ hx.2)]
    have h2 := hkN.2
    rw [show Cd.domain k = CanonicalMetricCompactness.canonicalSourceData F k from hdomain k] at h2
    exact h2)
  let hF : Convergence.PointedRiemannianConvergenceMaps (X.subseq sigma) L P.subseq := F'
  let hC : Convergence.MetricConvergenceData hF := C'
  let Fo := hF.ofSeqSubseq sigma
  let Co : Convergence.MetricConvergenceData Fo := hC.ofSeqSubseq sigma
  have hCo (n : ℕ) : Co.domain n = CanonicalMetricCompactness.canonicalSourceData Fo n := by
    change Convergence.MetricSourceData.ofSeqSubseq sigma n (C'.domain n) = _
    rw [hC' n]
    rfl
  obtain ⟨Cf, hCf, hreff⟩ := exists_metricConvergenceData_canonicalSourceData Fo (by
    intro K hK p eps heps
    obtain ⟨k0, hk0⟩ := Co.converges K hK p eps heps
    exact ⟨k0, fun k hk => by rw [← hCo k]; exact (hk0 k hk).2⟩)
  refine ⟨sigma ∘ P.subseq, hsigma.comp P.strictMono, L, Fo, Cf, hCf, P.limit_complete,
    hPconn, ?_⟩
  intro R hR
  filter_upwards [Fo.eventually_ball_subset_image_closed_ball Cf hreff P.limit_complete
    L.basepoint (A := R + 1) (R := 2 * (R + 1) + 1) one_lt_two (by linarith)] with n hn
  intro y hy
  have hy' : y ∈ riemannianBallOf (X.obj ((sigma ∘ P.subseq) n)).metric
      (Fo.map n L.basepoint) (R + 1) := by
    change riemannianEDistOf _ (Fo.partialDiffeomorph n L.basepoint) y < _
    rw [Fo.basepoint_map n]
    exact lt_of_le_of_lt hy (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by linarith, by linarith⟩)
  obtain ⟨x, hx, rfl⟩ := hn.2 hy'
  exact (Fo.partialDiffeomorph n).map_source (hn.1 hx)

theorem exists_pointed_convergence_on_base_components_of_eventually_compact_balls
    (X : PointedRiemannianSeq.{u, uE, uH} I)
    (hcompact : ∀ R : ℝ, 0 < R →
      ∀ᶠ n in atTop, IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint R))
    (hjets : ∀ R : ℝ, 0 < R → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (X.obj n) (X.obj n).basepoint R p C)
    (hvol : ∀ r R : ℝ, 0 < r → r < R → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I (X.obj n).M (X.obj n).metric
            (riemannianBallOf (X.obj n).metric x a)) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (L : PointedRiemannianManifold.{u, uE, uH} I)
        (F : Convergence.PointedRiemannianConvergenceMaps X.connectedComponent L f),
        let U := fun i => connectedComponentOpen (I := I) (X.obj i).basepoint
        let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i)
        let F' := F.liftTargetOpen U hp
        ∃ C : Convergence.MetricConvergenceData F',
        (∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F' n) ∧
        MetricComplete L ∧ ConnectedSpace L.M ∧
        ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
          riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint R ⊆ F'.target n := by
  have hcompactC : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
      IsCompact (riemannianClosedBallOf (X.connectedComponent.obj n).metric
        (X.connectedComponent.obj n).basepoint R) := by
    intro R hR
    filter_upwards [hcompact R hR] with n hn
    exact (X.obj n).isCompact_closedBall_connectedComponent R hn
  have hjetsC : ∀ R : ℝ, 0 < R → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (X.connectedComponent.obj n)
        (X.connectedComponent.obj n).basepoint R p C := by
    intro R hR p
    obtain ⟨C, hC, hCn⟩ := hjets R hR p
    exact ⟨C, hC, hCn.mono fun n hn => hn.connectedComponent⟩
  have hvolC : ∀ r R : ℝ, 0 < r → r < R → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf (X.connectedComponent.obj n).metric
          (X.connectedComponent.obj n).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I (X.connectedComponent.obj n).M
            (X.connectedComponent.obj n).metric
            (riemannianBallOf (X.connectedComponent.obj n).metric x a) :=
    fun r R hr hrR => X.inner_ball_volume_lower_bound_connectedComponent (R + 1)
      (fun r' R' hr' hrR' _ => hvol r' R' hr' hrR') r R hr hrR (by linarith)
  obtain ⟨f, hf, L, F, C, hC, hLc, hLconn, hcapture⟩ :=
    exists_pointed_convergence_of_eventually_compact_balls X.connectedComponent
      (fun n => (X.obj n).connectedComponent_connected) hcompactC hjetsC hvolC
  let U := fun i => connectedComponentOpen (I := I) (X.obj i).basepoint
  let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i)
  obtain ⟨C', hC'⟩ := F.exists_canonical_metric_convergence_liftTargetOpen U hp C hC
  refine ⟨f, hf, L, F, C', hC', hLc, hLconn, fun R hR => ?_⟩
  filter_upwards [hcapture R hR] with n hn y hy
  have hyU : y ∈ (U (f n) : Set (X.obj (f n)).M) := by
    apply Geometry.Metric.edistOf_ball_subset_connCompOpen
      (I := I) (X.obj (f n)).metric (X.obj (f n)).basepoint (R + 1)
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  let y' : (X.connectedComponent.obj (f n)).M := ⟨y, hyU⟩
  have hy' : y' ∈ riemannianClosedBallOf (X.connectedComponent.obj (f n)).metric
      (X.connectedComponent.obj (f n)).basepoint R :=
    (Set.ext_iff.mp ((X.obj (f n)).connectedComponent_closedBall R) y').mpr hy
  rw [Convergence.PointedRiemannianConvergenceMaps.liftTargetOpen_target (U := U) (hp := hp) F n]
  exact ⟨y', hn hy', rfl⟩

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

end
