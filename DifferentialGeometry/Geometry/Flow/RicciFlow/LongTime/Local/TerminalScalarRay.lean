module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.TerminalCurvatureEscape

public section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime.Local
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem localGradientBound
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n)
    (q : ℕ → ℝ) (qbar : ℝ)
    (C : ℝ≥0) (U : ∀ n, Set (P n).Carrier)
    (hgradient : ∀ n, ∀ x ∈ U n, ∀ t ∈ Ioo (a n) (s n),
      q n < (G n).flow.scalar t x → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      |Evolution.Curvature.scalarDifferential (G n).flow t x v| ≤ C * (G n).flow.scalar t x *
        Real.sqrt ((G n).flow.scalar t x) * Real.sqrt (((G n).flow.metric t).inner x v v))
    {rho : ℝ}
    (gamma : ∀ n, Ico 0 rho → (G n).terminalRegularOpen)
    (t : Ico 0 rho) (n : ℕ) (hqn : q n ≤ qbar * Q n)
    (hUn : ∀ᶠ τ in 𝓝[<] s n,
      riemannianBallOf ((G n).flow.metric τ) (gamma n t).val
        (2 * (localPropagationRadius C / Real.sqrt (2 * Q n))) ⊆ U n) :
    DifferentialGeometry.Geometry.Comparison.LocalGradientBound
      (fun x y => riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) x y)
      (fun x => metricScalarAt (L n).metric x / Q n) (gamma n t)
      (localPropagationRadius C / 2) qbar := by
  intro A hA hb y hy
  have hA1 : 1 ≤ A := (le_max_left 1 qbar).trans hA
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  have hqA : qbar ≤ A := (le_max_right 1 qbar).trans hA
  have hqAQ : q n ≤ A * Q n := hqn.trans (mul_le_mul_of_nonneg_right hqA (hQ n).le)
  have hbL : metricScalarAt (L n).metric (gamma n t) ≤ A * Q n :=
    (div_le_iff₀ (hQ n)).mp hb
  have hclosed : y ∈ riemannianClosedBallOf
      (scaleMetric (Q n) (hQ n) (L n).metric) (gamma n t)
      ((localPropagationRadius C / 2) / Real.sqrt (2 * A)) := hy.le
  have hradius : (localPropagationRadius C / 2) / Real.sqrt (2 * A) =
      Real.sqrt (Q n) *
        (localPropagationRadius C / (2 * Real.sqrt (2 * (A * Q n)))) := by
    rw [show 2 * (A * Q n) = (2 * A) * Q n by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * A)]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (hQ n)),
      ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < 2 * A))]
  rw [hradius, DifferentialGeometry.riemannianClosedBallOf_scaleMetric] at hclosed
  have hradle : 2 * (localPropagationRadius C / Real.sqrt (2 * (A * Q n))) ≤
      2 * (localPropagationRadius C / Real.sqrt (2 * Q n)) := by
    have hlpr : 0 ≤ localPropagationRadius C := (localPropagationRadius_pos C.coe_nonneg).le
    have hsq : Real.sqrt (2 * Q n) ≤ Real.sqrt (2 * (A * Q n)) :=
      Real.sqrt_le_sqrt (by nlinarith [hQ n, hA1])
    have hdiv := div_le_div_of_nonneg_left hlpr
      (Real.sqrt_pos.mpr (by linarith [hQ n])) hsq
    linarith
  have hUn' : ∀ᶠ τ in 𝓝[<] s n,
      riemannianBallOf ((G n).flow.metric τ) (gamma n t).val
        (2 * (localPropagationRadius C / Real.sqrt (2 * (A * Q n)))) ⊆ U n :=
    hUn.mono fun τ hτ =>
      (DifferentialGeometry.riemannianBallOf_mono _ _ hradle).trans hτ
  have hlocal := (L n).scalar_le_on_small_ball_of_gradient_bound_local C
    (mul_pos hApos (hQ n)) hqAQ (U n) (hgradient n) (gamma n t) hUn' hbL y hclosed
  apply (div_le_iff₀ (hQ n)).mpr
  nlinarith only [hlocal]

theorem terminal_scalar_limit_tendsto_atTop_of_normalized_scalar_blowup
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n)
    (q : ℕ → ℝ) (qbar : ℝ) (hq : ∀ᶠ n in atTop, q n ≤ qbar * Q n)
    (C : ℝ≥0)
    (U : ∀ n, Set (P n).Carrier)
    (hgradient : ∀ n, ∀ x ∈ U n, ∀ t ∈ Ioo (a n) (s n),
      q n < (G n).flow.scalar t x → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      |Evolution.Curvature.scalarDifferential (G n).flow t x v| ≤ C * (G n).flow.scalar t x *
        Real.sqrt ((G n).flow.scalar t x) * Real.sqrt (((G n).flow.metric t).inner x v v))
    (p : ∀ n, (G n).terminalRegularOpen)
    (hp : Tendsto (fun n => metricScalarAt (L n).metric (p n) / Q n) atTop atTop)
    (rho : ℝ) (ell : ℕ → ℝ) (hell : Tendsto ell atTop (𝓝 rho))
    (γ : ∀ n, Ico 0 rho → (G n).terminalRegularOpen)
    (hdist : ∀ t : Ico 0 rho, ∀ᶠ n in atTop,
      riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (γ n t) (p n) ≤
        ENNReal.ofReal (ell n - t))
    (f : Ico 0 rho → ℝ)
    (hscalar : ∀ t, Tendsto (fun n => metricScalarAt (L n).metric (γ n t) / Q n)
      atTop (𝓝 (f t)))
    (hU : ∀ t : Ico 0 rho, ∀ᶠ n in atTop, ∀ᶠ τ in 𝓝[<] s n,
      riemannianBallOf ((G n).flow.metric τ) (γ n t).val
        (2 * (localPropagationRadius C / Real.sqrt (2 * Q n))) ⊆ U n) :
    Tendsto f (comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho)) atTop := by
  apply DifferentialGeometry.Geometry.Comparison.tendsto_of_endpoint_blowup_along_minimizing_rays
    (M := fun n => (G n).terminalRegularOpen)
    (fun n x y => riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) x y)
    (fun n x => metricScalarAt (L n).metric x / Q n)
    (C := localPropagationRadius C / 2) (rho := rho) (qbar := qbar)
    (hC := div_pos (localPropagationRadius_pos C.coe_nonneg) (by norm_num))
    (p := p) ell hell γ f
  · exact hdist
  · exact hscalar
  · exact hp
  · intro t
    filter_upwards [hq, hU t] with n hqn hUn
    exact localGradientBound P a s G L Q hQ q qbar C U hgradient γ t n hqn hUn

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem terminal_pointed_scalar_tendsto_atTop_of_normalized_scalar_blowup
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n)
    (q : ℕ → ℝ) (qbar : ℝ) (hq : ∀ᶠ n in atTop, q n ≤ qbar * Q n)
    (C : ℝ≥0)
    (U : ∀ n, Set (P n).Carrier)
    (hgradient : ∀ n, ∀ x ∈ U n, ∀ t ∈ Ioo (a n) (s n),
      q n < (G n).flow.scalar t x → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      |Evolution.Curvature.scalarDifferential (G n).flow t x v| ≤ C * (G n).flow.scalar t x *
        Real.sqrt ((G n).flow.scalar t x) * Real.sqrt (((G n).flow.metric t).inner x v v))
    (basepoint p : ∀ n, (G n).terminalRegularOpen)
    (hp : Tendsto (fun n => metricScalarAt (L n).metric (p n) / Q n) atTop atTop)
    (rho : ℝ) (ell : ℕ → ℝ) (hell : Tendsto ell atTop (𝓝 rho))
    (γ : ∀ n, Ico 0 rho → (G n).terminalRegularOpen)
    (hdist : ∀ t : Ico 0 rho, ∀ᶠ n in atTop,
      riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (γ n t) (p n) ≤
        ENNReal.ofReal (ell n - t))
    (limit : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (maps : Convergence.PointedRiemannianConvergenceMaps
      ({ obj := fun n =>
          { M := (G n).terminalRegularOpen
            topology := inferInstance
            charted := inferInstance
            smooth := inferInstance
            sigmaCompact := inferInstance
            t2 := inferInstance
            t2TangentBundle := inferInstance
            basepoint := basepoint n
            metric := scaleMetric (Q n) (hQ n) (L n).metric } } :
        PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) limit id)
    (metricConvergence : Convergence.MetricConvergenceData maps)
    (hcanonical : ∀ n,
      metricConvergence.domain n = CanonicalMetricCompactness.canonicalSourceData maps n)
    (curve : Ico 0 rho → limit.M)
    (hstay : ∀ t : Ico 0 rho, ∀ᶠ n in atTop, γ n t ∈ maps.target n)
    (hconv : ∀ t : Ico 0 rho, Tendsto (fun n => (maps.partialDiffeomorph n).symm (γ n t))
      atTop (𝓝 (curve t)))
    (hU : ∀ t : Ico 0 rho, ∀ᶠ n in atTop, ∀ᶠ τ in 𝓝[<] s n,
      riemannianBallOf ((G n).flow.metric τ) (γ n t).val
        (2 * (localPropagationRadius C / Real.sqrt (2 * Q n))) ⊆ U n) :
    Tendsto (fun t => metricScalarAt limit.metric (curve t))
      (comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho)) atTop := by
  refine terminal_scalar_limit_tendsto_atTop_of_normalized_scalar_blowup P a s G L Q hQ q qbar hq C
    U hgradient p hp rho ell hell γ hdist _ ?_ hU
  intro t
  have ht := Convergence.pointedScalar_tendsto_of_inverse_tendsto metricConvergence hcanonical
    (fun n => γ n t) (hstay t) (hconv t)
  convert ht using 1
  funext n
  change metricScalarAt (L n).metric (γ n t) / Q n =
    metricScalarAt (scaleMetric (Q n) (hQ n) (L n).metric) (γ n t)
  rw [metricScalarAt_scaleMetric]
  ring

theorem exists_isometric_terminal_scalar_blowup_curve_of_minimizing_segments_local
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n)
    (q : ℕ → ℝ) (qbar : ℝ) (hq : ∀ᶠ n in atTop, q n ≤ qbar * Q n)
    (C : ℝ≥0)
    (U : ∀ n, Set (P n).Carrier)
    (hgradient : ∀ n, ∀ x ∈ U n, ∀ t ∈ Ioo (a n) (s n),
      q n < (G n).flow.scalar t x → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      |Evolution.Curvature.scalarDifferential (G n).flow t x v| ≤ C * (G n).flow.scalar t x *
        Real.sqrt ((G n).flow.scalar t x) * Real.sqrt (((G n).flow.metric t).inner x v v))
    (basepoint : ∀ n, (G n).terminalRegularOpen)
    (limit : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (maps : Convergence.PointedRiemannianConvergenceMaps
      ({ obj := fun n =>
          { M := (G n).terminalRegularOpen
            basepoint := basepoint n
            metric := scaleMetric (Q n) (hQ n) (L n).metric } } :
        PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) limit σ)
    (Mconv : Convergence.MetricConvergenceData maps)
    (hcanonical : ∀ n, Mconv.domain n = CanonicalMetricCompactness.canonicalSourceData maps n)
    {rho : ℝ} (hrho : 0 < rho)
    (r ell : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hell : ∀ n, 0 ≤ ell n)
    (hrconv : Tendsto r atTop (𝓝 rho)) (hellconv : Tendsto ell atTop (𝓝 rho))
    (htarget : ∀ n, riemannianBallOf (scaleMetric (Q (σ n)) (hQ (σ n)) (L (σ n)).metric)
      (basepoint (σ n)) (r n) ⊆ maps.target n)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ x ∈ maps.source n, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        (1 - ε) * limit.metric.inner x v v ≤
          (scaleMetric (Q (σ n)) (hQ (σ n)) (L (σ n)).metric).inner (maps.partialDiffeomorph n x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (maps.partialDiffeomorph n) x v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (maps.partialDiffeomorph n) x v))
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf limit.metric limit.basepoint R))
    (hradial : ∀ x : limit.M, riemannianEDistOf limit.metric limit.basepoint x < ENNReal.ofReal rho)
    (γ : ∀ n, ℝ → (G (σ n)).terminalRegularOpen)
    (hγ : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 (γ n) (Icc 0 (ell n)))
    (hstart : ∀ n, γ n 0 = basepoint (σ n))
    (hmin : ∀ n, ∀ t ∈ Icc 0 (ell n), ∀ u ∈ Icc 0 (ell n),
      riemannianEDistOf (scaleMetric (Q (σ n)) (hQ (σ n)) (L (σ n)).metric)
        (γ n t) (γ n u) = ENNReal.ofReal |t - u|)
    (hhigh : Tendsto (fun n => metricScalarAt (L (σ n)).metric (γ n (ell n)) / Q (σ n))
      atTop atTop)
    (hU : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (ell n), ∀ᶠ τ in 𝓝[<] s (σ n),
      riemannianBallOf ((G (σ n)).flow.metric τ) (γ n t).val
        (2 * (localPropagationRadius C / Real.sqrt (2 * Q (σ n)))) ⊆ U (σ n)) :
    let _ : EMetricSpace limit.M := limit.emetricSpace
    ∃ (φ : ℕ → ℕ) (g : C(Ico 0 rho, limit.M)), StrictMono φ ∧ Isometry g ∧
      g ⟨0, le_rfl, hrho⟩ = limit.basepoint ∧
      (∀ K : Set (Ico 0 rho), IsCompact K →
        TendstoUniformlyOn (fun n (t : Ico 0 rho) =>
          (maps.partialDiffeomorph (φ n)).symm (γ (φ n) t)) g atTop K) ∧
      (∀ t : Ico 0 rho, ∀ᶠ n in atTop, γ (φ n) t ∈ maps.target (φ n)) ∧
      (∀ t : Ico 0 rho, Tendsto (fun n => metricScalarAt (L (σ (φ n))).metric
        (γ (φ n) t) / Q (σ (φ n))) atTop (𝓝 (metricScalarAt limit.metric (g t)))) ∧
      Tendsto g (comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho)) (cocompact limit.M) ∧
      (∀ x : limit.M, ¬ Tendsto g (comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho)) (𝓝 x)) ∧
      Tendsto (fun t => metricScalarAt limit.metric (g t))
        (comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho)) atTop := by
  let _ : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]⟩
  have hupper : ∀ K : Set limit.M, IsCompact K → ∀ D : ℝ, 1 < D → ∀ᶠ n in atTop,
      ∀ x ∈ K, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        (scaleMetric (Q (σ n)) (hQ (σ n)) (L (σ n)).metric).inner (maps.partialDiffeomorph n x)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (maps.partialDiffeomorph n) x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (maps.partialDiffeomorph n) x v) ≤
            D ^ 2 * limit.metric.inner x v v := by
    intro K hK D hD
    obtain ⟨N, hN⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.exists_pointed_full_ambient_quadratic_control
      Mconv (fun n => by rw [hcanonical n]; rfl) K hK (D ^ 2 - 1) (by nlinarith)
    filter_upwards [eventually_ge_atTop N] with n hn
    intro x hx v
    have hh := (abs_le.mp ((hN n hn).2 x hx v)).2
    change (scaleMetric (Q (σ n)) (hQ (σ n)) (L (σ n)).metric).inner (maps.partialDiffeomorph n x)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (maps.partialDiffeomorph n) x v)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (maps.partialDiffeomorph n) x v) - limit.metric.inner x v v ≤
        (D ^ 2 - 1) * limit.metric.inner x v v at hh
    nlinarith
  let _ : EMetricSpace limit.M := limit.emetricSpace
  obtain ⟨φ, g, hφ, hg, hbase, hconv, hescape, hmissing⟩ :=
    maps.exists_isometric_segment_subseq_limit_with_missing_endpoint hrho r ell hr hell hrconv
      hellconv
      htarget hlower hupper hcompact hradial γ hγ hstart hmin
  have hstay (t : Ico 0 rho) : ∀ᶠ n in atTop, γ (φ n) t ∈ maps.target (φ n) := by
    filter_upwards [hφ.tendsto_atTop (hrconv.eventually_const_lt t.property.2),
      hφ.tendsto_atTop (hellconv.eventually_const_lt t.property.2)] with n hn hn'
    apply htarget (φ n)
    change riemannianEDistOf (scaleMetric (Q (σ (φ n))) (hQ (σ (φ n))) (L (σ (φ n))).metric)
      (basepoint (σ (φ n))) (γ (φ n) t) < ENNReal.ofReal (r (φ n))
    have hd := hmin (φ n) 0 ⟨le_rfl, t.property.1.trans hn'.le⟩ t ⟨t.property.1, hn'.le⟩
    rw [hstart] at hd
    simp only [zero_sub, abs_neg, abs_of_nonneg t.property.1] at hd
    rw [hd]
    exact (ENNReal.ofReal_lt_ofReal_iff (hr (φ n))).mpr hn
  let maps' := maps.compSubseq φ hφ
  have hcanonical' (n : ℕ) : (Mconv.compSubseq φ hφ).domain n =
      CanonicalMetricCompactness.canonicalSourceData maps' n := by
    change (Mconv.domain (φ n)).compSubseq φ hφ n = _
    rw [hcanonical (φ n)]
    rfl
  have hlimit (t : Ico 0 rho) : Tendsto (fun n => metricScalarAt (L (σ (φ n))).metric
      (γ (φ n) t) / Q (σ (φ n))) atTop (𝓝 (metricScalarAt limit.metric (g t))) := by
    have ht := Convergence.pointedScalar_tendsto_of_inverse_tendsto (Mconv.compSubseq φ hφ) hcanonical'
      (fun n => γ (φ n) t) (hstay t)
      ((hconv {t} isCompact_singleton).tendsto_at (mem_singleton t))
    convert ht using 1
    funext n
    change metricScalarAt (L (σ (φ n))).metric (γ (φ n) t) / Q (σ (φ n)) =
      metricScalarAt (scaleMetric (Q (σ (φ n))) (hQ (σ (φ n))) (L (σ (φ n))).metric) (γ (φ n) t)
    rw [metricScalarAt_scaleMetric]
    ring
  have hdist (t : Ico 0 rho) : ∀ᶠ n in atTop,
      riemannianEDistOf (scaleMetric (Q (σ (φ n))) (hQ (σ (φ n))) (L (σ (φ n))).metric)
        (γ (φ n) t) (γ (φ n) (ell (φ n))) ≤ ENNReal.ofReal (ell (φ n) - t) := by
    filter_upwards [hφ.tendsto_atTop (hellconv.eventually_const_lt t.property.2)] with n hn
    change (t : ℝ) < ell (φ n) at hn
    have hd := hmin (φ n) t ⟨t.property.1, hn.le⟩ (ell (φ n)) ⟨hell (φ n), le_rfl⟩
    simpa only [abs_of_nonpos (sub_nonpos.mpr hn.le), neg_sub] using hd.le
  refine ⟨φ, g, hφ, hg, hbase, hconv, hstay, hlimit, hescape, hmissing, ?_⟩
  have hUφ : ∀ t : Ico 0 rho, ∀ᶠ k in atTop, ∀ᶠ τ in 𝓝[<] s (σ (φ k)),
      riemannianBallOf ((G (σ (φ k))).flow.metric τ) (γ (φ k) t).val
        (2 * (localPropagationRadius C / Real.sqrt (2 * Q (σ (φ k))))) ⊆ U (σ (φ k)) := by
    intro t
    filter_upwards [hφ.tendsto_atTop.eventually hU,
      hφ.tendsto_atTop (hellconv.eventually_const_lt t.property.2)] with k hk hk'
    change (t : ℝ) < ell (φ k) at hk'
    exact hk t ⟨t.property.1, hk'.le⟩
  exact terminal_scalar_limit_tendsto_atTop_of_normalized_scalar_blowup
    (fun n => P (σ (φ n))) (fun n => a (σ (φ n))) (fun n => s (σ (φ n)))
    (fun n => G (σ (φ n))) (fun n => L (σ (φ n)))
    (fun n => Q (σ (φ n))) (fun n => hQ (σ (φ n)))
    (fun n => q (σ (φ n))) qbar ((hσ.comp hφ).tendsto_atTop.eventually hq) C
    (fun n => U (σ (φ n))) (fun n => hgradient (σ (φ n))) (fun n => γ (φ n) (ell (φ n)))
    (hhigh.comp hφ.tendsto_atTop) rho (ell ∘ φ) (hellconv.comp hφ.tendsto_atTop)
    (fun n t => γ (φ n) t) hdist (fun t => metricScalarAt limit.metric (g t)) hlimit hUφ

theorem exists_isometric_terminal_scalar_blowup_curve_of_scalar_escape_local
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n)
    (q : ℕ → ℝ) (qbar : ℝ) (hq : ∀ᶠ n in atTop, q n ≤ qbar * Q n)
    (C : ℝ≥0)
    (U : ∀ n, Set (P n).Carrier)
    (hgradient : ∀ n, ∀ x ∈ U n, ∀ t ∈ Ioo (a n) (s n),
      q n < (G n).flow.scalar t x → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      |Evolution.Curvature.scalarDifferential (G n).flow t x v| ≤ C * (G n).flow.scalar t x *
        Real.sqrt ((G n).flow.scalar t x) * Real.sqrt (((G n).flow.metric t).inner x v v))
    (basepoint : ∀ n, (G n).terminalRegularOpen)
    (limit : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (maps : Convergence.PointedRiemannianConvergenceMaps
      ({ obj := fun n =>
          { M := (G n).terminalRegularOpen
            basepoint := basepoint n
            metric := scaleMetric (Q n) (hQ n) (L n).metric } } :
        PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) limit σ)
    (Mconv : Convergence.MetricConvergenceData maps)
    (hcanonical : ∀ n, Mconv.domain n = CanonicalMetricCompactness.canonicalSourceData maps n)
    {rho : ℝ} (hrho : 0 < rho)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrconv : Tendsto r atTop (𝓝 rho))
    (htarget : ∀ n, riemannianBallOf (scaleMetric (Q (σ n)) (hQ (σ n)) (L (σ n)).metric)
      (basepoint (σ n)) (r n) ⊆ maps.target n)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ x ∈ maps.source n, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        (1 - ε) * limit.metric.inner x v v ≤
          (scaleMetric (Q (σ n)) (hQ (σ n)) (L (σ n)).metric).inner (maps.partialDiffeomorph n x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (maps.partialDiffeomorph n) x v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (maps.partialDiffeomorph n) x v))
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf limit.metric limit.basepoint R))
    (hradial : ∀ x : limit.M, riemannianEDistOf limit.metric limit.basepoint x < ENNReal.ofReal rho)
    (hbaseScalar : ∀ n, metricScalarAt (L n).metric (basepoint n) ≤ Q n)
    (z : ∀ n, (G (σ n)).terminalRegularOpen)
    (hfinite : ∀ n, riemannianEDistOf (scaleMetric (Q (σ n)) (hQ (σ n)) (L (σ n)).metric)
      (basepoint (σ n)) (z n) ≠ ⊤)
    (hdist : Tendsto (fun n => (riemannianEDistOf
      (scaleMetric (Q (σ n)) (hQ (σ n)) (L (σ n)).metric) (basepoint (σ n)) (z n)).toReal)
      atTop (𝓝 rho))
    (hhigh : Tendsto (fun n => metricScalarAt (L (σ n)).metric (z n) / Q (σ n)) atTop atTop)
    (hinner : ∀ R : ℝ, 0 < R → R < rho → ∃ B : ℝ,
      ∀ᶠ n in atTop, ∀ y : (G (σ n)).terminalRegularOpen,
        riemannianEDistOf (scaleMetric (Q (σ n)) (hQ (σ n)) (L (σ n)).metric)
          (basepoint (σ n)) y < ENNReal.ofReal R →
            metricScalarAt (L (σ n)).metric y / Q (σ n) ≤ B)
    {Rad : ℝ} (hRad : rho < Rad)
    (hU : ∀ n, ∀ y : (G n).terminalRegularOpen,
      riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (basepoint n) y <
        ENNReal.ofReal Rad → ∀ᶠ τ in 𝓝[<] s n,
        riemannianBallOf ((G n).flow.metric τ) y.val
          (2 * (localPropagationRadius C / Real.sqrt (2 * Q n))) ⊆ U n) :
    let _ : EMetricSpace limit.M := limit.emetricSpace
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ (A ell : ℕ → ℝ) (y : ∀ n, (G (σ (κ n))).terminalRegularOpen)
        (γ : ∀ n, ℝ → (G (σ (κ n))).terminalRegularOpen),
        (∀ n, A n = min ((n : ℝ) + 2)
          (metricScalarAt (L (σ (κ n))).metric (z (κ n)) / Q (σ (κ n)))) ∧
        Tendsto A atTop atTop ∧ Tendsto ell atTop (𝓝 rho) ∧
        (∀ n, 0 < ell n) ∧
        (∀ n, metricScalarAt (L (σ (κ n))).metric (y n) / Q (σ (κ n)) = A n) ∧
        (∀ n, riemannianEDistOf (scaleMetric (Q (σ (κ n))) (hQ (σ (κ n))) (L (σ (κ n))).metric)
          (basepoint (σ (κ n))) (y n) = ENNReal.ofReal (ell n)) ∧
        (∀ n, ENNReal.ofReal (ell n) ≤ riemannianEDistOf
          (scaleMetric (Q (σ (κ n))) (hQ (σ (κ n))) (L (σ (κ n))).metric)
          (basepoint (σ (κ n))) (z (κ n))) ∧
        (∀ n, γ n 0 = basepoint (σ (κ n)) ∧ γ n (ell n) = y n) ∧
        (∀ n, ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (γ n) (Icc 0 (ell n))) ∧
        (∀ n, ∀ t ∈ Ico 0 (ell n),
          metricScalarAt (L (σ (κ n))).metric (γ n t) / Q (σ (κ n)) < A n) ∧
        (∀ n, ∀ t ∈ Icc 0 (ell n),
          metricScalarAt (L (σ (κ n))).metric (γ n t) / Q (σ (κ n)) ≤ A n) ∧
        (∀ n, ∀ t ∈ Icc 0 (ell n), ∀ u ∈ Icc 0 (ell n),
          riemannianEDistOf (scaleMetric (Q (σ (κ n))) (hQ (σ (κ n))) (L (σ (κ n))).metric)
            (γ n t) (γ n u) = ENNReal.ofReal |t - u|) ∧
        ∃ (φ : ℕ → ℕ) (g : C(Ico 0 rho, limit.M)), StrictMono φ ∧ Isometry g ∧
          g ⟨0, le_rfl, hrho⟩ = limit.basepoint ∧
          (∀ K : Set (Ico 0 rho), IsCompact K →
            TendstoUniformlyOn (fun n (t : Ico 0 rho) =>
              (maps.partialDiffeomorph (κ (φ n))).symm (γ (φ n) t)) g atTop K) ∧
          (∀ t : Ico 0 rho, ∀ᶠ n in atTop, γ (φ n) t ∈ maps.target (κ (φ n))) ∧
          (∀ t : Ico 0 rho, Tendsto (fun n => metricScalarAt (L (σ (κ (φ n)))).metric
            (γ (φ n) t) / Q (σ (κ (φ n)))) atTop (𝓝 (metricScalarAt limit.metric (g t)))) ∧
          Tendsto g (comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho)) (cocompact limit.M) ∧
          (∀ x : limit.M, ¬ Tendsto g (comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho)) (𝓝 x)) ∧
          Tendsto (fun t => metricScalarAt limit.metric (g t))
            (comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho)) atTop := by
  obtain ⟨κ, hκ, A, ell, y, γ, hA, hAlim, helllim, hell, hy, hlength, hshort,
      hends, hγ, hbelow, hbound, hmin⟩ :=
    exists_terminal_minimizing_segments_at_scalar_escape_radius_of_distance_limit
      (fun n => P (σ n)) (fun n => a (σ n)) (fun n => s (σ n))
      (fun n => G (σ n)) (fun n => L (σ n)) (fun n => basepoint (σ n)) z
      (fun n => Q (σ n)) (fun n => hQ (σ n))
      (fun n => hbaseScalar (σ n)) hfinite hdist hhigh hinner
  let maps' := maps.compSubseq κ hκ
  have hcanonical' (n : ℕ) : (Mconv.compSubseq κ hκ).domain n =
      CanonicalMetricCompactness.canonicalSourceData maps' n := by
    change (Mconv.domain (κ n)).compSubseq κ hκ n = _
    rw [hcanonical (κ n)]
    rfl
  have hhigh' : Tendsto (fun n => metricScalarAt (L (σ (κ n))).metric (γ n (ell n)) / Q (σ (κ n)))
      atTop atTop := by
    simpa only [(hends _).2, hy] using hAlim
  have hU' : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (ell n), ∀ᶠ τ in 𝓝[<] s (σ (κ n)),
      riemannianBallOf ((G (σ (κ n))).flow.metric τ) (γ n t).val
        (2 * (localPropagationRadius C / Real.sqrt (2 * Q (σ (κ n))))) ⊆ U (σ (κ n)) := by
    filter_upwards [helllim.eventually_lt_const hRad] with n hn t ht
    apply hU (σ (κ n)) (γ n t)
    have hd := hmin n 0 ⟨le_rfl, (hell n).le⟩ t ht
    rw [(hends n).1] at hd
    rw [hd, zero_sub, abs_neg, abs_of_nonneg ht.1]
    exact (ENNReal.ofReal_lt_ofReal_iff (hrho.trans hRad)).mpr (ht.2.trans_lt hn)
  let _ : EMetricSpace limit.M := limit.emetricSpace
  refine ⟨κ, hκ, A, ell, y, γ, hA, hAlim, helllim, hell, hy, hlength, hshort,
    hends, hγ, hbelow, hbound, hmin, ?_⟩
  exact exists_isometric_terminal_scalar_blowup_curve_of_minimizing_segments_local
      P a s G L Q hQ q qbar hq C U hgradient basepoint limit (σ ∘ κ) (hσ.comp hκ)
      maps' (Mconv.compSubseq κ hκ) hcanonical' hrho (r ∘ κ) ell
      (fun n => hr (κ n)) (fun n => (hell n).le) (hrconv.comp hκ.tendsto_atTop) helllim
      (fun n => htarget (κ n))
      (fun ε hε => hκ.tendsto_atTop.eventually (hlower ε hε)) hcompact hradial
      γ (fun n => (hγ n).of_le (by simp)) (fun n => (hends n).1) hmin hhigh' hU'

end DifferentialGeometry.RicciFlow.LongTime.Local
