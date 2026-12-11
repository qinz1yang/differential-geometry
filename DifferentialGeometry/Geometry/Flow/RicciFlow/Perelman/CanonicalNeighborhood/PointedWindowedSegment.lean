module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedSegmentNecks
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Neck.NeckClosedness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence

public section

section

noncomputable section

open DifferentialGeometry.Topology.Manifold.Background

open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

variable {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
  {L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
  {f : ℕ → ℕ} {F : Convergence.PointedRiemannianConvergenceMaps X L f}

theorem eventually_spatial_neck_on_limit_ray_of_source_necks
    (C : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    {alpha rho : ℝ} (halpha : 0 < alpha) (halphaSmall : alpha < 1 / 11)
    (ell : ℕ → ℝ) (hell : Tendsto ell atTop (𝓝 rho))
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf L.metric L.basepoint R))
    (gamma : ∀ n, ℝ → (X.obj (f n)).M)
    (hstart : ∀ n, gamma n 0 = (X.obj (f n)).basepoint)
    (hmin : ∀ n, ∀ s ∈ Icc 0 (ell n), ∀ t ∈ Icc 0 (ell n),
      riemannianEDistOf (X.obj (f n)).metric (gamma n s) (gamma n t) =
        ENNReal.ofReal |s - t|)
    (g : Ico 0 rho → L.M)
    (hconv : ∀ t : Ico 0 rho,
      Tendsto (fun n => (F.partialDiffeomorph n).symm (gamma n t)) atTop (𝓝 (g t)))
    (hblow : Tendsto (fun n => metricScalarAt (X.obj (f n)).metric (gamma n (ell n)))
      atTop atTop)
    (hscalar : Tendsto (fun t => metricScalarAt L.metric (g t))
      (comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho)) atTop)
    (hnecks : ∀ᶠ t : Ico 0 rho in comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho),
      ∀ᶠ n in atTop,
      2 < metricScalarAt (X.obj (f n)).metric (gamma n t) →
      Nonempty (Geometry.Neck.SpatialNeck (X.obj (f n)).metric
        (min (Geometry.Neck.neckModelTolerance (alpha / 26000)) ((alpha / 26000) / 64)) (gamma n t))) :
    ∀ᶠ t : Ico 0 rho in comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho),
      Nonempty (Geometry.Neck.SpatialNeck L.metric alpha (g t)) := by
  filter_upwards [hscalar.eventually_gt_atTop 2, hnecks] with t ht hnecksAt
  have hwithin : ∀ᶠ n in atTop, (t : ℝ) < ell n := hell.eventually (Ioi_mem_nhds t.property.2)
  have hbase : ∀ᶠ n in atTop,
      riemannianEDistOf (X.obj (f n)).metric (X.obj (f n)).basepoint (gamma n t) ≤
        ENNReal.ofReal (t : ℝ) := by
    filter_upwards [hwithin] with n hn
    rw [← hstart n, hmin n 0 ⟨le_rfl, t.property.1.trans hn.le⟩ t ⟨t.property.1, hn.le⟩]
    simp only [zero_sub, abs_neg, abs_of_nonneg t.property.1, le_refl]
  have hstay : ∀ᶠ n in atTop, gamma n t ∈ F.target n := by
    let r := ((t : ℝ) + rho) / 2
    let R := (r + rho) / 2
    let factor := (r + R) / (2 * r)
    have hr : 0 < r := by dsimp only [r]; linarith [t.property.1, t.property.2]
    have hrR : r < R := by dsimp only [R, r]; linarith [t.property.2]
    have hRrho : R < rho := by dsimp only [R, r]; linarith [t.property.2]
    have hfactor : 1 < factor := by
      dsimp only [factor]
      apply (lt_div_iff₀ (by positivity)).mpr
      linarith
    have hbuffer : factor * r < R := by
      have heq : factor * r = (r + R) / 2 := by dsimp only [factor]; field_simp
      rw [heq]
      linarith
    have hc := hcompact R (hr.trans hrR).le hRrho
    have hm : Convergence.metricSourceConvergesOn F (CanonicalMetricCompactness.canonicalSourceData F)
        (riemannianClosedBallOf L.metric L.basepoint R) 0 := by
      rw [← funext hcanonical]
      exact C.converges _ hc 0
    filter_upwards [Convergence.pointed_metric_eventually_inverse_ball_capture L.basepoint hr.le
      hfactor hbuffer hc hm, hbase] with n hn hb
    apply (hn.2 (gamma n t) ?_).1
    change riemannianEDistOf (X.obj (f n)).metric ((F.partialDiffeomorph n) L.basepoint)
      (gamma n t) ≤ ENNReal.ofReal r
    rw [F.basepoint_map]
    exact hb.trans (ENNReal.ofReal_le_ofReal (by dsimp only [r]; linarith [t.property.2]))
  have hscalarLimit := Convergence.pointedScalar_tendsto_of_inverse_tendsto C hcanonical
    (fun n => gamma n t) hstay (hconv t)
  have hsourceNecks : ∀ᶠ n in atTop, Nonempty (Geometry.Neck.SpatialNeck (X.obj (f n)).metric
      (min (Geometry.Neck.neckModelTolerance (alpha / 26000)) ((alpha / 26000) / 64)) (gamma n t)) := by
    filter_upwards [hnecksAt, hscalarLimit.eventually (Ioi_mem_nhds ht)] with n hn hR
    exact hn hR
  have hdist : ∀ᶠ n in atTop,
      riemannianEDistOf (X.obj (f n)).metric (gamma n t) (gamma n (ell n)) ≤
        ENNReal.ofReal (ell n - t) := by
    filter_upwards [hwithin] with n hn
    rw [hmin n t ⟨t.property.1, hn.le⟩ (ell n)
      ⟨t.property.1.trans hn.le, le_rfl⟩,
      abs_of_nonpos (sub_nonpos.mpr hn.le), neg_sub]
  exact Geometry.Neck.SpatialNeck.nonempty_of_pointed_limit_blowup C hcanonical
    halpha halphaSmall (fun n => gamma n t) (fun n => gamma n (ell n)) (g t)
    t.property.1 t.property.2 hcompact ht (hconv t) hblow ell hell hdist hbase hsourceNecks

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood
end

end

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Manifold.Background

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_spatial_necks_on_limit_segment_of_windowed_models (kappa : ℝ)
    {alpha : ℝ} (halpha : 0 < alpha) (halphaSmall : alpha < 1 / 11) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ X : Compactness.Foundations.FlowSequence.{u},
      ∀ (f : ℕ → ℕ) (L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
        (F : Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) L f)
        (C : Convergence.MetricConvergenceData F),
      (∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n) →
      ∀ rho : ℝ, 0 < rho → ∀ ell : ℕ → ℝ, Tendsto ell atTop (𝓝 rho) →
      (∀ R : ℝ, 0 ≤ R → R < rho →
        IsCompact (riemannianClosedBallOf L.metric L.basepoint R)) →
      ∀ gamma : ∀ n, ℝ → (X.term (f n)).M,
      (∀ n, gamma n 0 = (X.term (f n)).basepoint) →
      (∀ n, ∀ s ∈ Icc 0 (ell n), ∀ t ∈ Icc 0 (ell n),
        riemannianEDistOf ((X.term (f n)).S.metric 0) (gamma n s) (gamma n t) =
          ENNReal.ofReal |s - t|) →
      ∀ g : Ico 0 rho → L.M,
      (∀ t : Ico 0 rho,
        Tendsto (fun n => (F.partialDiffeomorph n).symm (gamma n t)) atTop (𝓝 (g t))) →
      Tendsto (fun n => (X.term (f n)).S.scalar 0 (gamma n (ell n))) atTop atTop →
      Tendsto (fun t => metricScalarAt L.metric (g t))
        (comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho)) atTop →
      ∀ eps : ℝ, eps ≤ epsStar →
      (∀ t : Ico 0 rho, ∀ᶠ n in atTop,
        2 ≤ (X.term (f n)).S.scalar 0 (gamma n t) → ∃ W : WindowedModelWitness eps kappa (X.term (f n)).S (X.interval (f n)) (gamma n t) 0,
          (∀ s ∈ Ioo (-modelDepth eps) 0,
            parabolicTime 0 ((X.term (f n)).S.scalar 0 (gamma n t)) s ∈
              (X.interval (f n)).regular) ∧
          Nonempty (TangentOrientationSection W.model.M)) →
      ∀ᶠ t : Ico 0 rho in comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho),
        Nonempty (Geometry.Neck.SpatialNeck L.metric alpha (g t)) := by
  let beta := min (Geometry.Neck.neckModelTolerance (alpha / 26000)) ((alpha / 26000) / 64)
  have hbeta : 0 < beta := lt_min (Geometry.Neck.neckModelTolerance_pos (by positivity)) (by positivity)
  have hbetaSmall : beta / 2 < 1 / 32 := by
    have h := min_le_right (Geometry.Neck.neckModelTolerance (alpha / 26000)) ((alpha / 26000) / 64)
    dsimp only [beta]
    linarith only [h, halphaSmall]
  obtain ⟨epsStar, hepsStar, hsource⟩ :=
    exists_eventually_windowed_strongNeck_near_scalar_blowup_endpoint.{u} kappa
      (alpha := beta / 2) (div_pos hbeta (by norm_num)) hbetaSmall
  refine ⟨epsStar, hepsStar, ?_⟩
  intro X f L F C hcanonical rho hrho ell hell hcompact gamma hstart hmin g hconv
    hblow hscalar eps heps hgood
  have hsourceScalar (t : Ico 0 rho) : Tendsto
      (fun n => (X.term (f n)).S.scalar 0 (gamma n t)) atTop
      (𝓝 (metricScalarAt L.metric (g t))) := by
    have hwithin : ∀ᶠ n in atTop, (t : ℝ) < ell n := hell.eventually (Ioi_mem_nhds t.property.2)
    have hbase : ∀ᶠ n in atTop,
        riemannianEDistOf ((X.atTime 0).obj (f n)).metric ((X.atTime 0).obj (f n)).basepoint (gamma n t) ≤
          ENNReal.ofReal (t : ℝ) := by
      refine hwithin.mono ?_
      intro n hn
      change riemannianEDistOf ((X.term (f n)).S.metric 0)
        (X.term (f n)).basepoint (gamma n t) ≤ ENNReal.ofReal (t : ℝ)
      rw [← hstart n, hmin n 0 ⟨le_rfl, t.property.1.trans hn.le⟩ t ⟨t.property.1, hn.le⟩]
      simp only [zero_sub, abs_neg, abs_of_nonneg t.property.1, le_refl]
    have hstay : ∀ᶠ n in atTop, gamma n t ∈ F.target n := by
      let r := ((t : ℝ) + rho) / 2
      let R := (r + rho) / 2
      let factor := (r + R) / (2 * r)
      have hr : 0 < r := by dsimp only [r]; linarith only [hrho, t.property.1]
      have hrR : r < R := by dsimp only [R, r]; linarith only [t.property.2]
      have hRrho : R < rho := by dsimp only [R, r]; linarith only [t.property.2]
      have hfactor : 1 < factor := by
        dsimp only [factor]
        apply (lt_div_iff₀ (mul_pos (by norm_num) hr)).mpr
        linarith only [hrR]
      have hbuffer : factor * r < R := by
        have heq : factor * r = (r + R) / 2 := by
          dsimp only [factor]
          rw [← div_div, div_mul_cancel₀ _ (ne_of_gt hr)]
        rw [heq]
        linarith only [hrR]
      have hc := hcompact R (hr.trans hrR).le hRrho
      have hm : Convergence.metricSourceConvergesOn F (CanonicalMetricCompactness.canonicalSourceData F)
          (riemannianClosedBallOf L.metric L.basepoint R) 0 := by
        rw [← funext hcanonical]
        exact C.converges _ hc 0
      refine ((Convergence.pointed_metric_eventually_inverse_ball_capture L.basepoint hr.le
        hfactor hbuffer hc hm).and hbase).mono ?_
      rintro n ⟨hn, hb⟩
      apply (hn.2 (gamma n t) ?_).1
      change riemannianEDistOf ((X.atTime 0).obj (f n)).metric ((F.partialDiffeomorph n) L.basepoint)
        (gamma n t) ≤ ENNReal.ofReal r
      rw [F.basepoint_map]
      exact hb.trans (ENNReal.ofReal_le_ofReal
        (by dsimp only [r]; linarith only [t.property.2]))
    exact Convergence.pointedScalar_tendsto_of_inverse_tendsto C hcanonical
      (fun n => gamma n t) hstay (hconv t)
  have hgood' (t : Ico 0 rho) (ht : 2 < metricScalarAt L.metric (g t)) :
      ∀ᶠ n in atTop, ∃ W : WindowedModelWitness eps kappa (X.term (f n)).S (X.interval (f n)) (gamma n t) 0,
        (∀ s ∈ Ioo (-modelDepth eps) 0,
          parabolicTime 0 ((X.term (f n)).S.scalar 0 (gamma n t)) s ∈
            (X.interval (f n)).regular) ∧ Nonempty (TangentOrientationSection W.model.M) := by
    exact ((hgood t).and ((hsourceScalar t).eventually (Ioi_mem_nhds ht))).mono
      (fun _ h => h.1 h.2.le)
  have hneck := hsource (fun n => (X.term (f n)).M)
    (fun n => X.interval (f n)) (fun n => (X.term (f n)).S)
    (fun n => (X.term (f n)).isSolution) eps heps (fun _ => 0) gamma ell rho hrho hell
    (fun t => metricScalarAt L.metric (g t)) hmin hsourceScalar hscalar hblow hgood'
  have hspatial : ∀ᶠ t : Ico 0 rho in comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho),
      ∀ᶠ n in atTop, 2 < metricScalarAt ((X.atTime 0).obj (f n)).metric (gamma n t) →
        Nonempty (Geometry.Neck.SpatialNeck ((X.atTime 0).obj (f n)).metric beta (gamma n t)) := by
    refine hneck.mono ?_
    intro t ht
    refine ht.mono ?_
    intro n hn _
    obtain ⟨nk⟩ := hn
    have nk' := nk.toSpatialNeck
    change Nonempty (Geometry.Neck.SpatialNeck ((X.term (f n)).S.metric 0) beta (gamma n t))
    simpa only [mul_div_cancel₀ beta (two_ne_zero : (2 : ℝ) ≠ 0)] using
      (show Nonempty (Geometry.Neck.SpatialNeck ((X.term (f n)).S.metric 0)
        (2 * (beta / 2)) (gamma n t)) from ⟨nk'⟩)
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.eventually_spatial_neck_on_limit_ray_of_source_necks C hcanonical halpha halphaSmall
    ell hell hcompact gamma hstart hmin g hconv hblow hscalar hspatial

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
