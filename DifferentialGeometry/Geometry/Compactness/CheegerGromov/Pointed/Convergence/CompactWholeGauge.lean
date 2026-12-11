module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.BoundedGeometryCanonical
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.CompactGlobalization
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.FixedDomain
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricSeq
public import DifferentialGeometry.Geometry.Metric.Convergence.Locality
public import DifferentialGeometry.Geometry.Metric.Approximation.BoundedDiameterLimit
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.InverseDistanceControl

public section

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

open Set Filter
open DifferentialGeometry.Geometry.Metric.Approximation
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  {Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq}

section Bridge

variable [∀ k, MetricSpace (X.obj (subseq k)).M] [MetricSpace L.M] [CompleteSpace L.M]

private theorem pointedGHConverges_of_metricConvergenceData
    (hS : ∀ k (x y : (X.obj (subseq k)).M),
      riemannianEDistOf (I := I) (X.obj (subseq k)).metric x y = ENNReal.ofReal (dist x y))
    (hL : ∀ x y : L.M,
      riemannianEDistOf (I := I) L.metric x y = ENNReal.ofReal (dist x y))
    (C : MetricConvergenceData (I := I) Φ)
    (href : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (hcomplete : MetricComplete (I := I) L)
    (hconnected : ConnectedSpace L.M) :
    PointedGHConverges (fun k => (X.obj (subseq k)).basepoint) L.basepoint := by
  classical
  let P := properMetricOn (I := I) L hcomplete hconnected
  rw [PointedGHConverges.iff_eventually_reverse_approx]
  intro R ε hε hR
  let Kc : ℝ := ε / (1000 * (R + 2))
  let Lc : ℝ := 1 + Kc
  let Rdom : ℝ := R + 1
  let η : ℝ := ε / 2
  let rho : ℝ := Lc * Rdom + 1
  let Krad : ℝ := Lc * (3 * rho + 2)
  have hRpos : 0 < R := lt_trans hε hR
  have hKc_pos : 0 < Kc := by
    dsimp only [Kc]
    positivity
  have hKc_lt : Kc < 1 / 4 := by
    dsimp only [Kc]
    rw [div_lt_iff₀ (by nlinarith : (0 : ℝ) < 1000 * (R + 2))]
    nlinarith
  have hLc_ge : 1 ≤ Lc := by dsimp only [Lc]; linarith
  have hLc_pos : 0 < Lc := by linarith
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hηR : η < Rdom := by dsimp only [η, Rdom]; linarith
  have hRRdom : R ≤ Rdom := by dsimp only [Rdom]; linarith
  have hrho_pos : 0 < rho := by dsimp only [rho]; positivity
  have hKrad_pos : 0 < Krad := by dsimp only [Krad]; positivity
  have hcov : Lc * (Rdom - η) ≤ Rdom := by
    dsimp only [Lc, Rdom, η, Kc]
    have hden : (0 : ℝ) < 1000 * (R + 2) := by nlinarith
    have hbound : ε / (1000 * (R + 2)) * (R + 2) = ε / 1000 := by
      field_simp [show (R + 2) ≠ 0 by nlinarith]
    have hfac : R + 1 - ε / 2 ≤ R + 2 := by nlinarith
    have hnonneg : 0 ≤ R + 1 - ε / 2 := by nlinarith
    have hstep : ε / (1000 * (R + 2)) * (R + 1 - ε / 2) ≤ ε / 2 := by
      calc
        ε / (1000 * (R + 2)) * (R + 1 - ε / 2) ≤
            ε / (1000 * (R + 2)) * (R + 2) := by gcongr
        _ = ε / 1000 := hbound
        _ ≤ ε / 2 := by nlinarith
    nlinarith
  have hdistc : Kc * (2 * rho) < η := by
    dsimp only [Kc, rho, Lc, Rdom, η]
    have hden : (0 : ℝ) < 1000 * (R + 2) := by nlinarith
    have hbound : ε / (1000 * (R + 2)) * (R + 2) = ε / 1000 := by
      field_simp [show (R + 2) ≠ 0 by nlinarith]
    have hfac : (1 + ε / (1000 * (R + 2))) ≤ 2 := by
      have := (div_lt_iff₀ hden).2 (by nlinarith : ε < (1 / 4) * (1000 * (R + 2)))
      linarith
    have hR2 : (0 : ℝ) ≤ R + 2 := by nlinarith
    have hrho_le : (1 + ε / (1000 * (R + 2))) * (R + 1) + 1 ≤ 4 * (R + 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hfac hR2]
    have h2 : 2 * ((1 + ε / (1000 * (R + 2))) * (R + 1) + 1) ≤ 8 * (R + 2) := by linarith
    calc
      ε / (1000 * (R + 2)) * (2 * ((1 + ε / (1000 * (R + 2))) * (R + 1) + 1)) ≤
          ε / (1000 * (R + 2)) * (8 * (R + 2)) := by gcongr
      _ = 8 * (ε / 1000) := by
        field_simp [show (R + 2) ≠ 0 by nlinarith]
      _ < ε / 2 := by nlinarith
  let K : Set L.M := riemannianClosedBallOf (I := I) L.metric L.basepoint Krad
  have hKcpt : IsCompact K := P.isCompact_riemannianClosedBallOf L L.basepoint Krad
  obtain ⟨k0, hk0⟩ := exists_pointed_full_ambient_quadratic_control
    (I := I) C href K hKcpt Kc hKc_pos
  filter_upwards [eventually_ge_atTop k0] with k hk
  obtain ⟨hKsource, hquad0⟩ := hk0 k hk
  let F : PartialDiffeomorph I I L.M (X.obj (subseq k)).M (∞ : WithTop ℕ∞) :=
    Φ.partialDiffeomorph k
  have hbase : F L.basepoint = (X.obj (subseq k)).basepoint := Φ.basepoint_map k
  have hmap : (Φ.map k : L.M → (X.obj (subseq k)).M) = fun x => F x := by
    funext x
    rfl
  have hquad0' : ∀ x ∈ K, ∀ v : TangentSpace I x,
      |((X.obj (subseq k)).metric.inner (F x)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v) -
        L.metric.inner x v v)| ≤ Kc * L.metric.inner x v v := by
    intro x hx v
    have hq := hquad0 x hx v
    rw [hmap] at hq
    simpa using hq
  have hquadUpper : ∀ x ∈ K, ∀ v : TangentSpace I x,
      (X.obj (subseq k)).metric.inner (F x)
        (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v)
        (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v) ≤
        Lc ^ 2 * L.metric.inner x v v := by
    intro x hx v
    have h := (abs_le.mp (hquad0' x hx v)).2
    have hLc : Lc = 1 + Kc := rfl
    have hnonneg : 0 ≤ L.metric.inner x v v := metric_inner_self_nonneg L.metric x v
    have hsq : 1 + Kc ≤ (1 + Kc) ^ 2 := by nlinarith [hKc_pos]
    calc
      (X.obj (subseq k)).metric.inner (F x)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v) ≤
          (1 + Kc) * L.metric.inner x v v := by linarith
      _ ≤ (1 + Kc) ^ 2 * L.metric.inner x v v :=
        mul_le_mul_of_nonneg_right hsq hnonneg
      _ = Lc ^ 2 * L.metric.inner x v v := by rw [hLc]
  have hquadLower : ∀ x ∈ K, ∀ v : TangentSpace I x,
      L.metric.inner x v v ≤
        Lc ^ 2 * (X.obj (subseq k)).metric.inner (F x)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v) := by
    intro x hx v
    have hu := (abs_le.mp (hquad0' x hx v)).1
    have hKc_le : Kc ≤ 1 / 4 := hKc_lt.le
    have hLc_sq : 1 ≤ Lc ^ 2 * (1 - Kc) := by
      dsimp only [Lc]
      nlinarith [hKc_pos, hKc_le]
    have hnonneg : 0 ≤ L.metric.inner x v v := metric_inner_self_nonneg L.metric x v
    have hg : (1 - Kc) * L.metric.inner x v v ≤
        (X.obj (subseq k)).metric.inner (F x)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v) := by
      nlinarith
    have h1 : L.metric.inner x v v ≤
        Lc ^ 2 * ((1 - Kc) * L.metric.inner x v v) := by
      calc
        L.metric.inner x v v = 1 * L.metric.inner x v v := by ring
        _ ≤ (Lc ^ 2 * (1 - Kc)) * L.metric.inner x v v :=
          mul_le_mul_of_nonneg_right hLc_sq hnonneg
        _ = Lc ^ 2 * ((1 - Kc) * L.metric.inner x v v) := by ring
    have h2 : Lc ^ 2 * ((1 - Kc) * L.metric.inner x v v) ≤
        Lc ^ 2 * ((X.obj (subseq k)).metric.inner (F x)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v)) :=
      mul_le_mul_of_nonneg_left hg (sq_nonneg Lc)
    exact h1.trans h2
  have hKsource' : K ⊆ F.source := hKsource
  have hKcpt' : IsCompact (riemannianClosedBallOf (I := I) L.metric L.basepoint Krad) := hKcpt
  have hbuff := inverse_distance_control_on_buffered_metric_ball
    (h := L.metric) (g := (X.obj (subseq k)).metric) F L.basepoint
    (L := Lc) (rho := rho) hLc_ge hrho_pos.le hKcpt'
    (by simpa only [F] using hKsource') hquadUpper hquadLower
  obtain ⟨hconfined, hdist⟩ := hbuff
  have hRdom_rho : Rdom ≤ rho := by
    dsimp only [rho, Lc]
    nlinarith [hKc_pos]
  have hKrad_ge_rho : rho ≤ Krad := by
    dsimp only [Krad, Lc]
    nlinarith [hKc_pos, hrho_pos]
  have hRdomKrad : Rdom ≤ Krad := hRdom_rho.trans hKrad_ge_rho
  have himage (x : BallCarrier L.basepoint Rdom) :
      riemannianEDistOf (I := I) (X.obj (subseq k)).metric
        (X.obj (subseq k)).basepoint (F x) ≤ ENNReal.ofReal rho := by
    have hxK : x.val ∈ K := by
      change riemannianEDistOf (I := I) L.metric L.basepoint x.val ≤ ENNReal.ofReal Krad
      rw [hL]
      exact ENNReal.ofReal_le_ofReal
        ((dist_comm L.basepoint x.val).le.trans (x.property.trans hRdomKrad))
    have hxball : x.val ∈ riemannianClosedBallOf (I := I) L.metric L.basepoint Rdom := by
      change riemannianEDistOf (I := I) L.metric L.basepoint x.val ≤ ENNReal.ofReal Rdom
      rw [hL]
      exact ENNReal.ofReal_le_ofReal
        ((dist_comm L.basepoint x.val).le.trans x.property)
    have hbaseball : L.basepoint ∈ riemannianClosedBallOf (I := I) L.metric L.basepoint Rdom := by
      change riemannianEDistOf (I := I) L.metric L.basepoint L.basepoint ≤ ENNReal.ofReal Rdom
      rw [riemannianEDistOf_self]
      exact bot_le
    have hbound := Geometry.Metric.Comparison.edistOf_map_le_of_metric_upper_on_buffered_ball
      (I := I) (h := L.metric) (g := (X.obj (subseq k)).metric) F L.basepoint x.val L.basepoint
      (R := Krad) (r := Rdom) (L := Lc) (by linarith : 0 ≤ Rdom)
      (by dsimp only [Krad, rho, Lc, Rdom]; nlinarith [hKc_pos, hε, hR]) hLc_pos
      hKsource' hquadUpper hxball hbaseball
    rw [hbase] at hbound
    calc
      riemannianEDistOf (I := I) (X.obj (subseq k)).metric
          (X.obj (subseq k)).basepoint (F x) =
          riemannianEDistOf (I := I) (X.obj (subseq k)).metric
            (F x) (X.obj (subseq k)).basepoint :=
        riemannianEDistOf_comm _ _ _
      _ ≤ ENNReal.ofReal Lc * riemannianEDistOf (I := I) L.metric x.val L.basepoint := hbound
      _ ≤ ENNReal.ofReal Lc * ENNReal.ofReal Rdom := by
        gcongr
        rw [hL]
        exact ENNReal.ofReal_le_ofReal x.property
      _ = ENNReal.ofReal (Lc * Rdom) := (ENNReal.ofReal_mul hLc_pos.le).symm
      _ ≤ ENNReal.ofReal rho := ENNReal.ofReal_le_ofReal (by dsimp only [rho]; linarith)
  let f : PointedBallApprox L.basepoint (X.obj (subseq k)).basepoint Rdom η :=
    { error_pos := hη_pos
      error_lt_radius := hηR
      toFun := fun x => F x
      basepoint := hbase
      distortion := by
        intro x x'
        have hxK : x.val ∈ K := by
          change riemannianEDistOf (I := I) L.metric L.basepoint x.val ≤ ENNReal.ofReal Krad
          rw [hL]
          exact ENNReal.ofReal_le_ofReal
            ((dist_comm L.basepoint x.val).le.trans (x.property.trans hRdomKrad))
        have hxK' : x'.val ∈ K := by
          change riemannianEDistOf (I := I) L.metric L.basepoint x'.val ≤ ENNReal.ofReal Krad
          rw [hL]
          exact ENNReal.ofReal_le_ofReal
            ((dist_comm L.basepoint x'.val).le.trans (x'.property.trans hRdomKrad))
        have hxsrc : x.val ∈ F.source := hKsource' hxK
        have hxsrc' : x'.val ∈ F.source := hKsource' hxK'
        have hFx : riemannianEDistOf (I := I) (X.obj (subseq k)).metric
            (F L.basepoint) (F x) ≤ ENNReal.ofReal rho := by
          rw [hbase]
          exact himage x
        have hFx' : riemannianEDistOf (I := I) (X.obj (subseq k)).metric
            (F L.basepoint) (F x') ≤ ENNReal.ofReal rho := by
          rw [hbase]
          exact himage x'
        have hctrl := hdist (F x) hFx (F x') hFx'
        simp only [PartialDiffeomorph.symm] at hctrl
        rw [F.toPartialEquiv.left_inv hxsrc, F.toPartialEquiv.left_inv hxsrc'] at hctrl
        have hlim : riemannianEDistOf (I := I) L.metric x.val x'.val =
            ENNReal.ofReal (dist x.val x'.val) := hL x.val x'.val
        have hsrc : riemannianEDistOf (I := I) (X.obj (subseq k)).metric (F x) (F x') =
            ENNReal.ofReal (dist (F x) (F x')) := hS k (F x) (F x')
        rw [hlim, hsrc] at hctrl
        have hb_le : dist x.val x'.val ≤ Lc * dist (F x) (F x') := by
          have h := hctrl.1
          rw [← ENNReal.ofReal_mul hLc_pos.le] at h
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
        have ha_le : dist (F x) (F x') ≤ Lc * dist x.val x'.val := by
          have h := hctrl.2
          rw [← ENNReal.ofReal_mul hLc_pos.le] at h
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
        have ha_bound : dist (F x) (F x') ≤ 2 * rho := by
          have h1 : dist (F x) (F L.basepoint) ≤ rho := by
            have h := hFx
            rw [hS k (F L.basepoint) (F x)] at h
            exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
              (by simpa only [dist_comm] using h)
          have h2 : dist (F x') (F L.basepoint) ≤ rho := by
            have h := hFx'
            rw [hS k (F L.basepoint) (F x')] at h
            exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
              (by simpa only [dist_comm] using h)
          calc
            dist (F x) (F x') ≤ dist (F x) (F L.basepoint) + dist (F L.basepoint) (F x') :=
              dist_triangle _ _ _
            _ ≤ rho + rho := add_le_add h1 (by simpa only [dist_comm] using h2)
            _ = 2 * rho := by ring
        have hb_bound : dist x.val x'.val ≤ 2 * Rdom := by
          calc
            dist x.val x'.val ≤ dist x.val L.basepoint + dist L.basepoint x'.val :=
              dist_triangle _ _ _
            _ ≤ Rdom + Rdom := add_le_add x.property (by simpa only [dist_comm] using x'.property)
            _ = 2 * Rdom := by ring
        have hLc : Lc = 1 + Kc := rfl
        have ha_le' : dist (F x) (F x') ≤ (1 + Kc) * dist x.val x'.val := by
          simpa only [hLc] using ha_le
        have hb_le' : dist x.val x'.val ≤ (1 + Kc) * dist (F x) (F x') := by
          simpa only [hLc] using hb_le
        have hdiff : |dist (F x) (F x') - dist x.val x'.val| ≤ Kc * (2 * rho) := by
          rw [abs_le]
          constructor <;> nlinarith
        exact lt_of_le_of_lt hdiff hdistc
      coverage := by
        intro y hy
        have hybase : riemannianEDistOf (I := I) (X.obj (subseq k)).metric
            (F L.basepoint) y ≤ ENNReal.ofReal (Rdom - η) := by
          rw [hbase]
          rw [riemannianEDistOf_comm]
          rw [hS k y (X.obj (subseq k)).basepoint]
          exact ENNReal.ofReal_le_ofReal hy
        have hyball : y ∈ riemannianClosedBallOf (I := I) (X.obj (subseq k)).metric
            (F L.basepoint) rho := by
          change riemannianEDistOf (I := I) (X.obj (subseq k)).metric (F L.basepoint) y ≤
            ENNReal.ofReal rho
          exact hybase.trans (ENNReal.ofReal_le_ofReal (by linarith [hRdom_rho, hη_pos]))
        obtain ⟨htarget, hpre⟩ := hconfined y hyball
        let x : L.M := F.toPartialEquiv.symm y
        have hxsource : x ∈ F.source := F.toPartialEquiv.map_target htarget
        have hxmap : F x = y := F.toPartialEquiv.right_inv htarget
        have hy_lt : riemannianEDistOf (I := I) (X.obj (subseq k)).metric
            (F L.basepoint) y < ENNReal.ofReal rho := by
          have hlt : Rdom - η < rho := by linarith [hRdom_rho, hη_pos]
          have hof : ENNReal.ofReal (Rdom - η) < ENNReal.ofReal rho :=
            (ENNReal.ofReal_lt_ofReal_iff hrho_pos).mpr hlt
          exact hybase.trans_lt hof
        have hcenter := Geometry.Metric.Comparison.edistOf_symm_le_of_metric_lower_on_compact_ball
          (I := I) (h := L.metric) (g := (X.obj (subseq k)).metric) F L.basepoint
          (R := Krad) (L := Lc) (r := rho) hKrad_pos hLc_pos hrho_pos
          (by
            dsimp only [Krad]
            rw [mul_div_cancel_left₀ _ hLc_pos.ne']
            linarith) hKcpt' hKsource' hquadLower y hy_lt
        have hcenter' : riemannianEDistOf (I := I) L.metric L.basepoint x ≤ ENNReal.ofReal Rdom := by
          calc
            riemannianEDistOf (I := I) L.metric L.basepoint x ≤
                ENNReal.ofReal Lc * riemannianEDistOf (I := I) (X.obj (subseq k)).metric
                  (F L.basepoint) y := hcenter
            _ ≤ ENNReal.ofReal Lc * ENNReal.ofReal (Rdom - η) := by gcongr
            _ = ENNReal.ofReal (Lc * (Rdom - η)) := (ENNReal.ofReal_mul hLc_pos.le).symm
            _ ≤ ENNReal.ofReal Rdom := ENNReal.ofReal_le_ofReal hcov
        have hxball : dist x L.basepoint ≤ Rdom := by
          have h := hcenter'
          rw [hL L.basepoint x] at h
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
            (by simpa only [dist_comm] using h)
        refine ⟨⟨x, hxball⟩, ?_⟩
        rw [hxmap]
        simpa using hη_pos }
  have hf := f.restrict (by change 2 * (ε / 2) < R; linarith)
    (by change R ≤ R + 1; linarith)
  exact ⟨by convert hf using 1; ring⟩

end Bridge

theorem riemannianEDistOf_limit_le_of_source_le
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
    {Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq}
    (C : MetricConvergenceData (I := I) Φ)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (hcomplete : MetricComplete (I := I) L) [ConnectedSpace L.M] (D : ℝ)
    (hdiam : ∀ k (x y : (X.obj (subseq k)).M),
      riemannianEDistOf (I := I) (X.obj (subseq k)).metric x y ≤ ENNReal.ofReal D)
    (q r : L.M) :
    riemannianEDistOf (I := I) L.metric q r ≤ ENNReal.ofReal D := by
  let P : ProperMetricOn (I := I) L := properMetricOn (I := I) L hcomplete inferInstance
  let mS : ∀ k, MetricSpace (X.obj (subseq k)).M := fun k =>
    @EMetricSpace.toMetricSpace (X.obj (subseq k)).M (X.obj (subseq k)).emetricSpace
      (fun x y => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam k x y))
  let mL : MetricSpace L.M := P.alignedMetricSpace L
  have hS : ∀ k (x y : (X.obj (subseq k)).M),
      riemannianEDistOf (I := I) (X.obj (subseq k)).metric x y =
        ENNReal.ofReal (@dist _ (mS k).toDist x y) := by
    intro k x y
    rw [show @dist _ (mS k).toDist x y =
      (riemannianEDistOf (I := I) (X.obj (subseq k)).metric x y).toReal from rfl]
    exact (ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam k x y))).symm
  have hL : ∀ x y : L.M,
      riemannianEDistOf (I := I) L.metric x y = ENNReal.ofReal (@dist _ mL.toDist x y) := by
    intro x y
    have h := P.realizes x y
    change riemannianEDistOf (I := I) L.metric x y = ENNReal.ofReal (@dist _ mL.toDist x y) at h
    exact h
  have hmL : mL = P.ms := MetricSpace.replaceTopology_eq _ _
  have hproper : @ProperSpace L.M mL.toPseudoMetricSpace := by
    rw [hmL]
    exact P.proper
  have hcomp : @CompleteSpace L.M mL.toUniformSpace :=
    @complete_of_proper L.M mL.toPseudoMetricSpace hproper
  have hGH : @PointedGHConverges (X := fun k => (X.obj (subseq k)).M) (Y := L.M) mS mL
      (fun k => (X.obj (subseq k)).basepoint) L.basepoint :=
    @pointedGHConverges_of_metricConvergenceData E _ _ _ _ _ H _ I _
      X L subseq Φ mS mL hcomp hS hL C hreference hcomplete inferInstance
  have hD' : ∀ k (x y : (X.obj (subseq k)).M),
      @dist _ (mS k).toDist x y ≤ max D 0 := by
    intro k x y
    rw [show @dist _ (mS k).toDist x y =
      (riemannianEDistOf (I := I) (X.obj (subseq k)).metric x y).toReal from rfl]
    exact ENNReal.toReal_le_of_le_ofReal (le_max_right D 0)
      ((hdiam k x y).trans (ENNReal.ofReal_le_ofReal (le_max_left D 0)))
  have hdist := @PointedGHConverges.dist_le_of_uniform_bound
    (fun k => (X.obj (subseq k)).M) mS L.M mL
    (fun k => (X.obj (subseq k)).basepoint) L.basepoint (max D 0) hGH hD' q r
  have hle : riemannianEDistOf (I := I) L.metric q r ≤ ENNReal.ofReal (max D 0) := by
    rw [hL q r]
    exact ENNReal.ofReal_le_ofReal hdist
  calc riemannianEDistOf (I := I) L.metric q r
      ≤ ENNReal.ofReal (max D 0) := hle
    _ = ENNReal.ofReal D := by
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]
        exact max_eq_left bot_le

theorem compactSpace_limit_of_source_edist_le
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
    {Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq}
    (C : MetricConvergenceData (I := I) Φ)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (hcomplete : MetricComplete (I := I) L) [ConnectedSpace L.M] (D : ℝ)
    (hdiam : ∀ k (x y : (X.obj (subseq k)).M),
      riemannianEDistOf (I := I) (X.obj (subseq k)).metric x y ≤ ENNReal.ofReal D) :
    CompactSpace L.M := by
  obtain ⟨P⟩ := exists_proper_metric_on (I := I) L hcomplete inferInstance
  have hK := ProperMetricOn.isCompact_riemannianClosedBallOf L P L.basepoint D
  refine ⟨hK.of_isClosed_subset isClosed_univ (fun x _ => ?_)⟩
  exact riemannianEDistOf_limit_le_of_source_le C hreference hcomplete D hdiam L.basepoint x

omit [NeZero (Module.finrank ℝ E)] in
theorem metricCInfConvergenceOnCompacts_whole_pullback_of_canonical
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
    (Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq)
    (C : MetricConvergenceData (I := I) Φ)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k)
    (N : ℕ) (hsource : ∀ k, Φ.source (k + N) = Set.univ)
    (e : ∀ k, Diffeomorph I I L.M (X.obj (subseq (k + N))).M ∞)
    (he : ∀ k x, e k x = Φ.map (k + N) x) :
    DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (I := I)
      (fun k => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (X.obj (subseq (k + N))).metric (e k))
      L.metric L.metric := by
  let U : TopologicalSpace.Opens L.M := ⊤
  have hσ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  have hU : ∀ k, (U : Set L.M) ⊆ (Φ.partialDiffeomorph (k + N)).source := by
    intro k x _
    change x ∈ Φ.source (k + N)
    rw [hsource k]
    exact mem_univ x
  have hconvU := metricCInfConvergenceOnCompacts_of_pointed_pullback Φ C hcanonical U N hU
    (fun k => (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (X.obj (subseq (k + N))).metric (e k)).restrictOpen U)
    (by
      intro k x v w
      have hfun : (e k : L.M → (X.obj (subseq (k + N))).M) =
          fun y => Φ.partialDiffeomorph (k + N) y := funext (he k)
      have h1 := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (X.obj (subseq (k + N))).metric (e k)
        (x : L.M) v w
      rw [hfun] at h1
      exact h1)
  exact DifferentialGeometry.Geometry.Metric.Convergence.metricCInfConvergenceOnCompacts_of_restrict_open_cover (fun _ : Unit => U)
    (fun _ => ⟨(), trivial⟩) _ _ _ (fun _ => hconvU)

theorem exists_compact_whole_pullback_gauge
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (p : M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hcomplete : SeqMetricComplete (I := I) (pointedMetricSeq p gSeq))
    (hgeom : Bounds.SeqBoundedGeometry (I := I) (pointedMetricSeq p gSeq))
    (hinj : Bounds.BaseInjBound (I := I) (pointedMetricSeq p gSeq))
    (D : ℝ)
    (hdiam : ∀ n (x y : M), riemannianEDistOf (I := I) (gSeq n) x y ≤ ENNReal.ofReal D) :
    ∃ (L : PointedRiemannianManifold.{u, uE, uH} (I := I)) (f : ℕ → ℕ), StrictMono f ∧
      (letI : TopologicalSpace L.M := L.topology
       letI : ChartedSpace H L.M := L.charted
       letI : IsManifold I ∞ L.M := L.smooth
       letI : SigmaCompactSpace L.M := L.sigmaCompact
       letI : T2Space L.M := L.t2
       CompactSpace L.M ∧ ConnectedSpace L.M ∧
         ∃ e : ℕ → Diffeomorph I I L.M M ∞,
           DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (I := I)
             (fun n => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gSeq (f n)) (e n))
             L.metric L.metric) := by
  obtain ⟨P, hdom, href, hconn⟩ := exists_canonical_metric_compactness_of_boundedGeometry
    (pointedMetricSeq p gSeq) hcomplete (fun _ => (inferInstance : ConnectedSpace M)) hgeom hinj
  have hconnL : ConnectedSpace P.limit.M := hconn
  have hcpt : CompactSpace P.limit.M :=
    compactSpace_limit_of_source_edist_le P.convergence.metrics href P.limit_complete D
      (fun k x y => hdiam (P.subseq k) x y)
  obtain ⟨k0, hk0⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.compactLimit_eventually_globalizes
    P.maps hcpt (fun _ => (inferInstance : ConnectedSpace M))
  have hex : ∀ n : ℕ, ∃ e : Diffeomorph I I P.limit.M M ∞, ∀ x, e x = P.maps.map (n + k0) x := by
    intro n
    obtain ⟨-, -, e, he, -⟩ := hk0 (n + k0) (Nat.le_add_left k0 n)
    exact ⟨e, he⟩
  choose e he using hex
  have hsource : ∀ n : ℕ, P.maps.source (n + k0) = univ :=
    fun n => (hk0 (n + k0) (Nat.le_add_left k0 n)).1
  refine ⟨P.limit, fun n => P.subseq (n + k0),
    P.strictMono.comp (fun a b hab => Nat.add_lt_add_right hab k0), hcpt, hconnL, e, ?_⟩
  exact metricCInfConvergenceOnCompacts_whole_pullback_of_canonical P.maps P.convergence.metrics
    hdom k0 hsource e he

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

end
