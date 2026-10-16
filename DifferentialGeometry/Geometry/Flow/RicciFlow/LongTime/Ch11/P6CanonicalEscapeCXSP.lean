import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Local.BoundedCurvatureAtDistanceTracedLimit2Window_P6WB
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6FiniteDepthCompactnessCXSP
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6ClosedSlabVolumeSequenceCXSP

set_option autoImplicit false

/-!
# CX-SPINE G14：canonical base 供给下的实际 fixed-depth scalar escape

保留 G3 的固定深度、空间逃逸、低阈值微分控制与实际 trace buffer。
volume 分支改为调用 G3 jets → G12 closed-slab hvol；输入是同一 endpoint 上的
canonical base、capTube chart 和同分支 scalar gap，不需要额外全中心 tested κ 窗。
旧 G3 文件与接口冻结；本 consumer 不生产 Good、trace 或同 A footprint。
-/

noncomputable section

open Set Filter
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private theorem canonical_endpoint_scalar_eq_CXSP {P : OrientedThreeStage.{u}} {a s : ℝ}
    (A : P.ClosedSlab a s)
    (x : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) :
    metricScalarAt (A.endpointTerminalLimitMetric P).metric x = A.flow.scalar s x.val :=
  metricScalarAt_restrictOpen _ _ _

/-- 成员关系桥（rev1a C2.1）：若 scaled 终端极限球 `B_{Q·L}(x, Rad)` 的点都在 `U`，且 `√Q·r ≤ Rad`，
则 closed slab 端点度量球 `B_s(x, r) ⊆ U`（`terminalRegularRegion = univ`，距离相等）。 -/
private theorem canonical_endpoint_ball_subset_CXSP {P : OrientedThreeStage.{u}}
    {a s : ℝ} (A : P.ClosedSlab a s) {Q : ℝ} (hQ : 0 < Q)
    (x : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) (U : Set P.Carrier)
    {Rad r : ℝ} (hr : Real.sqrt Q * r ≤ Rad)
    (hU : ∀ y ∈ riemannianBallOf (scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric) x
      Rad, y.val ∈ U) :
    riemannianBallOf (A.flow.base.metric s) x.val r ⊆ U := by
  intro w hw
  have hmem : w ∈ (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen := by
    change w ∈ (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularRegion
    rw [A.terminalRegularRegion_eq_univ _]
    trivial
  apply hU ⟨w, hmem⟩
  change riemannianEDistOf (scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric) x
    ⟨w, hmem⟩ < ENNReal.ofReal Rad
  rw [DifferentialGeometry.edistOf_scale, A.riemannianEDistOf_endpointTerminalLimitMetric]
  have hw' : riemannianEDistOf (A.flow.base.metric s) x.val w < ENNReal.ofReal r := hw
  have hsq : ENNReal.ofReal (Real.sqrt Q) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hQ)).ne'
  calc ENNReal.ofReal (Real.sqrt Q) * riemannianEDistOf (A.flow.base.metric s) x.val w
      < ENNReal.ofReal (Real.sqrt Q) * ENNReal.ofReal r := by
        have h := ENNReal.mul_lt_mul_left hsq ENNReal.ofReal_ne_top hw'
        rwa [mul_comm, mul_comm (ENNReal.ofReal r)] at h
    _ = ENNReal.ofReal (Real.sqrt Q * r) :=
        (ENNReal.ofReal_mul (Real.sqrt_nonneg Q)).symm
    _ ≤ ENNReal.ofReal Rad := ENNReal.ofReal_le_ofReal hr

/-- 固定正深度下，scalar escape 生产实际 pointed limit 及趋近有限半径的坏点。 -/
theorem RetainedCoreHistory.exists_pointed_scalar_escape_of_canonical_base_CXSP
    (H : ℕ → RetainedCoreHistory.{u}) (time : ℕ → ℝ)
    (A : ∀ i, ((H i).stage (Fin.last (H i).eventCount)).ClosedSlab
      ((H i).time (Fin.last (H i).eventCount)) (time i)) :
    let G := fun i => (A i).restrictIncoming le_rfl (A i).lt le_rfl;
    let L := fun i => (A i).endpointTerminalLimitMetric ((H i).stage (Fin.last (H i).eventCount));
    ∀ (_ : ∀ i, (A i).flow.base.metric ((H i).time (Fin.last (H i).eventCount)) =
      (H i).initialMetric (Fin.last (H i).eventCount)),
    ∀ (Ctime Cgrad : ℝ≥0) (q : ℕ → ℝ), (∀ i, 0 < q i) →
    ∀ (U : ∀ i, Set ((H i).stage (Fin.last (H i).eventCount)).Carrier),
    ∀ (a : ℕ → ℝ), (∀ i, a i < time i) →
    (∀ i, ∀ j : Fin (H i).eventCount,
      ∀ (first : Fin ((H i).eventCount + 1)) (hf : first ≤ j.castSucc),
      ∀ z ∈ U i, ∀ B : BackwardPointTrace (H i).toHistory first (Fin.last (H i).eventCount)
        (Fin.le_last first) z,
      ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ), a i ≤ t →
      q i < ((H i).toHistory.event j).incoming.flow.scalar t
        (B.point j.castSucc hf (Fin.le_last _)) →
      |derivWithin (fun v => ((H i).toHistory.event j).incoming.flow.scalar v
        (B.point j.castSucc hf (Fin.le_last _))) (Iic t) t| ≤
        Ctime * ((H i).toHistory.event j).incoming.flow.scalar t
          (B.point j.castSucc hf (Fin.le_last _)) ^ 2) →
    (∀ i, ∀ y ∈ U i, ∀ t ∈ Ioo ((H i).time (Fin.last (H i).eventCount)) (time i),
      a i ≤ t → q i < (A i).flow.scalar t y →
      |derivWithin (fun v => (A i).flow.scalar v y) (Iic t) t| ≤
        Ctime * (A i).flow.scalar t y ^ 2) →
    (∀ i, ∀ y ∈ U i, ∀ t ∈ Ioo ((H i).time (Fin.last (H i).eventCount)) (time i),
      a i ≤ t → q i < (G i).flow.scalar t y → ∀ v : TangentSpace ThreeModel y,
        |Perelman.CanonicalNeighborhood.scalarDifferential (G i).flow t y v| ≤
          Cgrad * (G i).flow.scalar t y * Real.sqrt ((G i).flow.scalar t y) *
            Real.sqrt (((G i).flow.base.metric t).inner y v v)) →
    ∀ (x : ∀ i, (G i).terminalRegularOpen) (hQ : ∀ i, 1 ≤ (A i).flow.scalar (time i) (x i).val),
    (∀ i, q i ≤ (A i).flow.scalar (time i) (x i).val) →
    ∀ β : ℝ, 0 < β →
    (∀ᶠ i in atTop, β ≤ (A i).flow.scalar (time i) (x i).val * (time i - a i)) →
    ∀ (Rad : ℝ), (∀ i, ∀ y ∈ riemannianBallOf
      (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i))
        (L i).metric) (x i) Rad, y.val ∈ U i) →
    (∀ R ε B : ℝ, 0 < R → 0 < ε → (∀ᶠ i in atTop, ∀ y ∈ riemannianClosedBallOf
        (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i))
          (L i).metric) (x i) (R + ε),
        metricScalarAt (L i).metric y ≤ B * (A i).flow.scalar (time i) (x i).val) →
      ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ i in atTop, ∃ first : Fin ((H i).eventCount + 1),
        (H i).time first ≤ time i - θ / (A i).flow.scalar (time i) (x i).val ∧
        ∀ y ∈ riemannianClosedBallOf
          (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i))
            (L i).metric) (x i) R,
          Nonempty (BackwardPointTrace (H i).toHistory first (Fin.last (H i).eventCount)
            (Fin.le_last first) y.val)) →
    (∃ R : ℝ, 0 < R ∧ R + 2 ≤ Rad ∧ ¬ ∃ B : ℝ, ∀ᶠ i in atTop,
      ∀ y : (G i).terminalRegularOpen,
        riemannianEDistOf (scaleMetric ((A i).flow.scalar (time i) (x i).val)
          (zero_lt_one.trans_le (hQ i)) (L i).metric) (x i) y < ENNReal.ofReal R →
        metricScalarAt (L i).metric y / (A i).flow.scalar (time i) (x i).val ≤ B) →
    ∀ (Phi : ℝ → ℝ), Perelman.AdmissiblePinchingFunction Phi →
    (∀ i j, Perelman.PhiAlmostNonnegative ((H i).toHistory.event j).incoming.flow
      (Ico ((H i).time j.castSucc) ((H i).time j.succ) ∩ Ici (a i)) Phi) →
    (∀ i, Perelman.PhiAlmostNonnegative (G i).flow
      (Ico ((H i).time (Fin.last (H i).eventCount)) (time i) ∩ Ici (a i)) Phi) →
    ∀ ε C1 C2 : ℝ,
    (∀ᶠ i in atTop,
      ∃ W : Perelman.CanonicalNeighborhood.FiniteHorn.SpatialCanonicalWitness
          ((A i).flow.base.metric (time i)) ε C1 C2 (x i).val,
        W.capTubeHasNeckChart ε ∧ ∃ y ∈ connectedComponent (x i).val,
          C2 * metricScalarAt ((A i).flow.base.metric (time i)) y <
            metricScalarAt ((A i).flow.base.metric (time i)) (x i).val) →
    ∃ (rho : ℝ), 0 < rho ∧ rho + 2 ≤ Rad ∧ ∃ (ind : ℕ → ℕ), StrictMono ind ∧
      ∃ z : ∀ i, (G (ind i)).terminalRegularOpen,
      let X : PointedRiemannianSeq.{u, 0, 0} ThreeModel :=
        { obj := fun i =>
            { M := (G (ind i)).terminalRegularOpen
              basepoint := x (ind i)
              metric := scaleMetric ((A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val)
                (zero_lt_one.trans_le (hQ (ind i))) (L (ind i)).metric } };
      ∃ (f : ℕ → ℕ), StrictMono f ∧
        ∃ (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n < rho) ∧ Tendsto r atTop (𝓝 rho) ∧
        ∃ (P : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
          (F : PointedRiemannianConvergenceMaps X.connectedComponent P f),
          let U := fun i => connectedComponentOpen (I := ThreeModel) (X.obj i).basepoint;
          let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i);
          let F' := F.liftTargetOpen U hp;
          ∃ M : MetricConvergenceData F',
            metricScalarAt P.metric P.basepoint = 1 ∧
            (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F' n) ∧
            (∀ z : P.M, riemannianEDistOf P.metric P.basepoint z < ENNReal.ofReal rho) ∧
            (∀ R : ℝ, 0 ≤ R → R < rho →
              IsCompact (riemannianClosedBallOf P.metric P.basepoint R)) ∧
            (∀ n, riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint (r n) ⊆
              F'.target n) ∧
            (∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop, ∀ y ∈ F'.source n,
              ∀ v : TangentSpace ThreeModel y,
              (1 - eps) * P.metric.inner y v v ≤
                  (X.obj (f n)).metric.inner (F'.map n y)
                    (mfderiv ThreeModel ThreeModel (F'.map n) y v)
                    (mfderiv ThreeModel ThreeModel (F'.map n) y v) ∧
                (X.obj (f n)).metric.inner (F'.map n y)
                  (mfderiv ThreeModel ThreeModel (F'.map n) y v)
                  (mfderiv ThreeModel ThreeModel (F'.map n) y v) ≤
                    (1 + eps) * P.metric.inner y v v) ∧
            (∀ n, riemannianEDistOf (X.obj (f n)).metric (X.obj (f n)).basepoint (z (f n)) ≠ ⊤) ∧
            Tendsto (fun n => (riemannianEDistOf (X.obj (f n)).metric (X.obj (f n)).basepoint
              (z (f n))).toReal) atTop (𝓝 rho) ∧
            Tendsto (fun n => metricScalarAt (L (ind (f n))).metric (z (f n)) /
              (A (ind (f n))).flow.scalar (time (ind (f n))) (x (ind (f n))).val)
              atTop atTop := by
  intro G L hinit Ctime Cgrad q hq U a ha hderiv hfinal hgradient x hQ hqQ β hβ
    hdepth Rad hU htrace
    hfailure Phi hPhi hpinch hpinchFinal ε C1 C2 hcan
  have hQpos : ∀ i, 0 < (A i).flow.scalar (time i) (x i).val :=
    fun i => zero_lt_one.trans_le (hQ i)
  obtain ⟨R₀, hR₀, hR₀Rad, hfail₀⟩ := hfailure
  have hUt : ∀ i, ∀ᶠ t in 𝓝[<] time i, riemannianBallOf ((G i).flow.base.metric t) (x i).val
      (2 * (Perelman.CanonicalNeighborhood.localPropagationRadius Cgrad /
        Real.sqrt (2 * (A i).flow.scalar (time i) (x i).val))) ⊆ U i := by
    intro i
    have hlpr := Perelman.CanonicalNeighborhood.localPropagationRadius_pos Cgrad.coe_nonneg
    have hlpr' := Perelman.CanonicalNeighborhood.localPropagationRadius_le Cgrad.coe_nonneg
    have hsQ : 0 < Real.sqrt ((A i).flow.scalar (time i) (x i).val) :=
      Real.sqrt_pos.mpr (hQpos i)
    have hs2 : Real.sqrt ((A i).flow.scalar (time i) (x i).val) ≤
        Real.sqrt (2 * (A i).flow.scalar (time i) (x i).val) :=
      Real.sqrt_le_sqrt (by linarith only [hQpos i])
    have h1 := div_le_div_of_nonneg_left hlpr.le hsQ hs2
    have h2 : Real.sqrt ((A i).flow.scalar (time i) (x i).val) *
        (Perelman.CanonicalNeighborhood.localPropagationRadius Cgrad /
          Real.sqrt ((A i).flow.scalar (time i) (x i).val)) =
        Perelman.CanonicalNeighborhood.localPropagationRadius Cgrad :=
      mul_div_cancel₀ _ hsQ.ne'
    have h3 := mul_le_mul_of_nonneg_left h1 hsQ.le
    have hrad : Real.sqrt ((A i).flow.scalar (time i) (x i).val) *
        (2 * (2 * (Perelman.CanonicalNeighborhood.localPropagationRadius Cgrad /
          Real.sqrt (2 * (A i).flow.scalar (time i) (x i).val)))) ≤ Rad := by
      nlinarith only [h3, h2, hlpr', hR₀Rad, hR₀]
    have hρ : 0 < 2 * (Perelman.CanonicalNeighborhood.localPropagationRadius Cgrad /
        Real.sqrt (2 * (A i).flow.scalar (time i) (x i).val)) := by
      have : 0 < Real.sqrt (2 * (A i).flow.scalar (time i) (x i).val) := hsQ.trans_le hs2
      exact mul_pos two_pos (div_pos hlpr this)
    exact (A i).eventually_moving_ball_subset_of_terminal_ball_P6L (U i) (x i).val hρ
      (canonical_endpoint_ball_subset_CXSP (A i) (hQpos i) (x i) (U i) hrad (hU i))
  obtain ⟨rho, ind, hrho, hind, hinner, z, hfinite, hdist, hscalarEscape⟩ :=
    exists_terminal_scalar_escape_radius_of_derivative_bounds_window_P6WB
      (fun i => (H i).stage (Fin.last (H i).eventCount))
      (fun i => (H i).time (Fin.last (H i).eventCount)) time G L x
      (fun i => (A i).flow.scalar (time i) (x i).val) hQpos Cgrad q hqQ U a ha hgradient hUt
      (fun i => (canonical_endpoint_scalar_eq_CXSP (A i) (x i)).le) ⟨R₀, hR₀, hfail₀⟩
  have hrhoR : rho ≤ R₀ := by
    by_contra hlt
    have hlt : R₀ < rho := lt_of_not_ge hlt
    obtain ⟨B, hB⟩ :=
      hinner ((R₀ + rho) / 2) (by linarith only [hR₀, hlt]) (by linarith only [hlt])
    apply hfail₀
    refine ⟨B, hB.mono fun i hi y hy => hi.2 y ?_⟩
    exact (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [hlt]))).le
  have hUrho : ∀ i, ∀ y ∈ riemannianBallOf
      (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i))
        (L i).metric) (x i) rho, y.val ∈ U i :=
    fun i y hy => hU i y (DifferentialGeometry.riemannianBallOf_mono _ _
      (by linarith only [hrhoR, hR₀Rad]) hy)
  have hbuf : ∀ R : ℝ, 0 < R → R < rho → ∃ r Amax θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ Amax ∧ 0 < θ ∧ 6 * Ctime * (Amax * θ) ≤ 1 ∧
      ∀ᶠ i in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric ((A i).flow.scalar (time i) (x i).val) (hQpos i) (L i).metric)
            (x i) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric ((A i).flow.scalar (time i) (x i).val) (hQpos i) (L i).metric)
            (x i) (R + r),
          metricScalarAt (L i).metric y ≤ 2 * (Amax * (A i).flow.scalar (time i) (x i).val)) ∧
        ∃ first : Fin ((H i).eventCount + 1),
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric ((A i).flow.scalar (time i) (x i).val) (hQpos i) (L i).metric)
              (x i) (R + r),
            Nonempty (BackwardPointTrace (H i).toHistory first (Fin.last (H i).eventCount)
              (Fin.le_last first) y.val)) ∧
          (H i).time first ≤ time i - θ / (A i).flow.scalar (time i) (x i).val := by
    intro R hR hRrho
    let r := (rho - R) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr hRrho)
    have hRr : R + r < rho := by dsimp [r]; linarith only [hRrho]
    obtain ⟨B, hB⟩ := hinner (R + r) (by linarith only [hR, hr]) hRr
    let Amax := max 1 B
    have hAmax : 1 ≤ Amax := le_max_left _ _
    have hBA : B ≤ Amax := le_max_right _ _
    obtain ⟨B', hB'⟩ :=
      hinner (R + r + r / 2) (by linarith only [hR, hr]) (by dsimp only [r]; linarith only [hRrho])
    obtain ⟨θ₀, hθ₀, htr⟩ := htrace (R + r) (r / 2) (max 1 B') (by linarith only [hR, hr])
      (by linarith only [hr])
      (hB'.mono fun i hi y hy => by
        have hb := (div_le_iff₀ (hQpos i)).mp (hi.2 y hy)
        exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right 1 B') (hQpos i).le))
    let θ := min θ₀ (1 / (6 * ((Ctime : ℝ) + 1) * Amax))
    have hθ : 0 < θ :=
      lt_min hθ₀
        (one_div_pos.mpr (mul_pos (mul_pos (by norm_num) (by linarith only [Ctime.coe_nonneg]))
          (by linarith only [hAmax])))
    have hθθ₀ : θ ≤ θ₀ := min_le_left _ _
    have hθbudget : θ * (6 * ((Ctime : ℝ) + 1) * Amax) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hbudget : 6 * (Ctime : ℝ) * (Amax * θ) ≤ 1 := by
      nlinarith only [hθbudget, mul_nonneg (zero_le_one.trans hAmax) hθ.le]
    refine ⟨r, Amax, θ, hr, hRr, hAmax, hθ, hbudget, ?_⟩
    filter_upwards [hB, htr] with i hi hti
    obtain ⟨first, hfirst, htrf⟩ := hti
    refine ⟨hi.1, ?_, first, htrf, ?_⟩
    · intro y hy
      have hb := (div_le_iff₀ (hQpos i)).mp (hi.2 y hy)
      have hQi := hQpos i
      have hBQ : B * (A i).flow.scalar (time i) (x i).val ≤
          Amax * (A i).flow.scalar (time i) (x i).val :=
        mul_le_mul_of_nonneg_right hBA hQi.le
      have hAmaxQ : (0 : ℝ) ≤ Amax * (A i).flow.scalar (time i) (x i).val :=
        mul_nonneg (zero_le_one.trans hAmax) hQi.le
      have hdouble : Amax * (A i).flow.scalar (time i) (x i).val ≤
          2 * (Amax * (A i).flow.scalar (time i) (x i).val) := by
        linarith only [hAmaxQ]
      linarith only [hb, hBQ, hdouble]
    · have hdiv : θ / (A i).flow.scalar (time i) (x i).val ≤
          θ₀ / (A i).flow.scalar (time i) (x i).val :=
        div_le_div_of_nonneg_right hθθ₀ (hQpos i).le
      linarith only [hfirst, hdiv]
  have hbufR : ∀ R : ℝ, 0 < R → R < rho → ∃ r Amax θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ Amax ∧ 0 < θ ∧ 6 * Ctime * (Amax * θ) ≤ 1 ∧
      ∀ᶠ i in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric ((A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val)
            (hQpos (ind i)) (L (ind i)).metric) (x (ind i)) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric ((A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val)
            (hQpos (ind i)) (L (ind i)).metric) (x (ind i)) (R + r),
          metricScalarAt (L (ind i)).metric y ≤
            2 * (Amax * (A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val)) ∧
        ∃ first : Fin ((H (ind i)).eventCount + 1),
          ∃ hfirst : first ≤ Fin.last (H (ind i)).eventCount,
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric ((A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val)
              (hQpos (ind i)) (L (ind i)).metric) (x (ind i)) (R + r),
            Nonempty (BackwardPointTrace (H (ind i)).toHistory first
              (Fin.last (H (ind i)).eventCount) hfirst y.val)) ∧
          (H (ind i)).time first ≤
            time (ind i) - θ / (A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val := by
    intro R hR hRrho
    obtain ⟨r, Amax, θ, hrr, hrrho, hAmax, hθ, hbudget, hb⟩ := hbuf R hR hRrho
    refine ⟨r, Amax, θ, hrr, hrrho, hAmax, hθ, hbudget, ?_⟩
    filter_upwards [hind.tendsto_atTop.eventually hb] with i hi
    obtain ⟨first, htrace, hstart⟩ := hi.2.2
    exact ⟨hi.1, hi.2.1, first, Fin.le_last first, htrace, hstart⟩
  let HH := fun i => (H (ind i)).toHistory
  let EE := fun i => Fin.last (H (ind i)).eventCount
  let TT := fun i => time (ind i)
  let GG := fun i => G (ind i)
  let LL := fun i => L (ind i)
  let NN := fun i => hinit (ind i)
  let XX := fun i => x (ind i)
  let QQ := fun i => q (ind i)
  let SS := fun i => (A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val
  let hqI := fun i => hq (ind i)
  let hqQI := fun i => hqQ (ind i)
  let hQI := fun i => hQ (ind i)
  let UI := fun i => U (ind i)
  let aI := fun i => a (ind i)
  let hsI := fun i => (H (ind i)).stage (Fin.last (H (ind i)).eventCount)
  let htI := fun i => (H (ind i)).time (Fin.last (H (ind i)).eventCount)
  let AI := fun i => A (ind i)
  let hfI := fun i => hfinal (ind i)
  let hpFI := fun i => hpinchFinal (ind i)
  let hsQ := fun i => hQpos (ind i)
  let hrI := fun i => hUrho (ind i)
  have hjets :=
    ObservedHistory.exists_terminal_derivative_bounds_of_fixed_depth_CXSP
      Phi hPhi HH EE TT GG LL NN XX QQ SS hqI hqQI hQI UI aI
      hβ (hind.tendsto_atTop.eventually hdepth)
      (fun i j first _ hf _ => hderiv (ind i) j first hf) hfI
      (fun i j _ => hpinch (ind i) j) hpFI hrI hbufR
  have hvol := GC.LongTime.Ch11.closed_slab_volume_window_of_jets_CXSP
    hsI htI TT AI SS hsQ XX ε C1 C2
    (hind.tendsto_atTop.eventually hcan) hjets
  refine ⟨rho, hrho, by linarith only [hrhoR, hR₀Rad], ind, hind, z, ?_⟩
  dsimp only
  have hconv :=
    ObservedHistory.exists_terminal_pointed_convergence_of_fixed_depth_CXSP
      Phi hPhi HH EE TT GG LL NN XX QQ SS hqI hqQI hQI UI aI
      hβ (hind.tendsto_atTop.eventually hdepth)
      (fun i j first _ hf _ => hderiv (ind i) j first hf) hfI
      (fun i j _ => hpinch (ind i) j) hpFI hrho hrI hbufR hvol
  dsimp only at hconv
  obtain ⟨f, hf, r, hr, hrlim, P, F, M, hcanonicalDomain, hradial, hcompact, hcapture,
      hmetric⟩ := hconv
  have hscalarOne : metricScalarAt P.metric P.basepoint = 1 :=
    Perelman.KappaSolutions.pointedScalar_base_eq_of_metricCG_canonical_domains M
      hcanonicalDomain (by
        intro n
        change metricScalarAt (scaleMetric
          ((A (ind (f n))).flow.scalar (time (ind (f n))) (x (ind (f n))).val)
          (hQpos (ind (f n))) (L (ind (f n))).metric) (x (ind (f n))) = 1
        rw [metricScalarAt_scaleMetric, canonical_endpoint_scalar_eq_CXSP, inv_mul_cancel₀]
        exact (hQpos (ind (f n))).ne')
  exact ⟨f, hf, r, hr, hrlim, P, F, M, hscalarOne, hcanonicalDomain, hradial, hcompact,
    hcapture, hmetric, fun n => hfinite (f n), hdist.comp hf.tendsto_atTop,
    hscalarEscape.comp hf.tendsto_atTop⟩


end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
