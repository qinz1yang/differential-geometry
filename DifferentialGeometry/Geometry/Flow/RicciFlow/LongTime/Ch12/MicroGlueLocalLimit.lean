import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.MicroGlueLocalLeaf
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceLimit

/-!
# CH12-O3, group 1b: scalar-escape pointed convergence with a local terminal volume test

Copy of `RetainedCoreHistory.exists_pointed_convergence_at_scalar_escape_of_final_slab_window`
(`ST/BoundedCurvatureAtDistanceLimit.lean:182`); the history noncollapsing test `htested`
(with `σ₀ ≤ σ i √Q i`) is replaced by the local terminal volume test `hloc` around `x i` at scale
`σ i`, with `σ i √Q i → ∞`.  Only the volume step changes (`normalized_inner_ball_volume_local_O3`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace GC.LongTime.Ch12

universe u

private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private theorem endpoint_scalar_eq' {P : OrientedThreeStage.{u}} {a s : ℝ}
    (A : P.ClosedSlab a s)
    (x : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) :
    metricScalarAt (A.endpointTerminalLimitMetric P).metric x = A.flow.scalar s x.val :=
  metricScalarAt_restrictOpen _ _ _

theorem exists_pointed_convergence_at_scalar_escape_local_O3
    (H : ℕ → RetainedCoreHistory.{u}) (time : ℕ → ℝ)
    (A : ∀ i, ((H i).stage (Fin.last (H i).eventCount)).ClosedSlab
      ((H i).time (Fin.last (H i).eventCount)) (time i)) :
    let G := fun i => (A i).restrictIncoming le_rfl (A i).lt le_rfl;
    let L := fun i => (A i).endpointTerminalLimitMetric ((H i).stage (Fin.last (H i).eventCount));
    ∀ (hinit : ∀ i, (A i).flow.base.metric ((H i).time (Fin.last (H i).eventCount)) =
      (H i).initialMetric (Fin.last (H i).eventCount)),
    (∀ i, (H i).horizon < time i) →
    ∀ (Ctime Cgrad : ℝ≥0) (q : ℕ → ℝ), (∀ i, 0 < q i) →
    (∀ i (j : Fin (H i).eventCount) (y : ((H i).stage j.castSucc).Carrier),
      ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ),
        q i < ((H i).toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => ((H i).toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * ((H i).toHistory.event j).incoming.flow.scalar t y ^ 2) →
    (∀ i y, ∀ t ∈ Ioo ((H i).time (Fin.last (H i).eventCount)) (time i),
      q i < (A i).flow.scalar t y →
      |derivWithin (fun v => (A i).flow.scalar v y) (Iic t) t| ≤
        Ctime * (A i).flow.scalar t y ^ 2) →
    (∀ i y, ∀ t ∈ Ioo ((H i).time (Fin.last (H i).eventCount)) (time i),
      q i < (G i).flow.scalar t y → ∀ v : TangentSpace ThreeModel y,
        |Perelman.CanonicalNeighborhood.scalarDifferential (G i).flow t y v| ≤
          Cgrad * (G i).flow.scalar t y * Real.sqrt ((G i).flow.scalar t y) *
            Real.sqrt (((G i).flow.base.metric t).inner y v v)) →
    ∀ (x : ∀ i, (G i).terminalRegularOpen) (hQ : ∀ i, 1 ≤ (A i).flow.scalar (time i) (x i).val),
    (∀ i, q i ≤ (A i).flow.scalar (time i) (x i).val) →
    ∀ θ₀ : ℝ, 0 < θ₀ →
    (∀ i, (H i).time (Fin.last (H i).eventCount) ≤
      time i - θ₀ / (A i).flow.scalar (time i) (x i).val) →
    (∃ R : ℝ, 0 < R ∧ ¬ ∃ B : ℝ, ∀ᶠ i in atTop,
      ∀ y : (G i).terminalRegularOpen,
        riemannianEDistOf (scaleMetric ((A i).flow.scalar (time i) (x i).val)
          (zero_lt_one.trans_le (hQ i)) (L i).metric) (x i) y < ENNReal.ofReal R →
        metricScalarAt (L i).metric y / (A i).flow.scalar (time i) (x i).val ≤ B) →
    ∀ (Phi : ℝ → ℝ), Perelman.AdmissiblePinchingFunction Phi →
    (∀ i j, Perelman.PhiAlmostNonnegative ((H i).toHistory.event j).incoming.flow
      (Ico ((H i).time j.castSucc) ((H i).time j.succ)) Phi) →
    (∀ i, Perelman.PhiAlmostNonnegative (G i).flow
      (Ico ((H i).time (Fin.last (H i).eventCount)) (time i)) Phi) →
    ∀ (κ : ℝ) (σ : ℕ → ℝ), 0 < κ →
    Tendsto (fun i => σ i * Real.sqrt ((A i).flow.scalar (time i) (x i).val)) atTop atTop →
    (∀ i (z : (G i).terminalRegularOpen),
      riemannianEDistOf (L i).metric (x i) z < ENNReal.ofReal (σ i) →
      ∀ b : ℝ, 0 < b → b ≤ σ i →
        ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
          riemannianVolumeMeasure ThreeModel (G i).terminalRegularOpen (L i).metric
            (riemannianBallOf (L i).metric z b)) →
    ∃ (rho : ℝ), 0 < rho ∧ ∃ (ind : ℕ → ℕ), StrictMono ind ∧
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
  intro G L hinit hs Ctime Cgrad q hq hderiv hfinal hgradient x hQ hqQ θ₀ hθ₀ hwindow hfailure
    Phi hPhi hpinch hpinchFinal κ σ hκ hσlim hloc
  let Q := fun i => (A i).flow.scalar (time i) (x i).val
  have hQpos : ∀ i, 0 < Q i := fun i => zero_lt_one.trans_le (hQ i)
  obtain ⟨rho, ind, hrho, hind, hinner, z, hfinite, hdist, hscalarEscape⟩ :=
    exists_terminal_scalar_escape_radius_of_derivative_bounds
      (fun i => (H i).stage (Fin.last (H i).eventCount))
      (fun i => (H i).time (Fin.last (H i).eventCount)) time G L x
      Q hQpos Cgrad q hqQ hgradient
      (fun _ => Ctime) hfinal (fun i => (endpoint_scalar_eq' (A i) (x i)).le) hfailure
  have hvolLoc := normalized_inner_ball_volume_local_O3
    (M := fun i => (G (ind i)).terminalRegularOpen) (fun i => (L (ind i)).metric)
    (fun i => x (ind i)) (fun i => Q (ind i))
    (fun i => hQ (ind i)) hκ (fun i => σ (ind i)) (hσlim.comp hind.tendsto_atTop)
    (Eventually.of_forall fun i => hloc (ind i))
  refine ⟨rho, hrho, ind, hind, z, ?_⟩
  dsimp only
  have hconv :=
    ObservedHistory.exists_terminal_pointed_convergence_of_buffered_backward_traces
      Phi hPhi (fun i => (H (ind i)).toHistory) (fun i => Fin.last (H (ind i)).eventCount)
      (fun i => time (ind i)) (fun i => G (ind i)) (fun i => L (ind i))
      (fun i => hinit (ind i)) (fun i => x (ind i)) (fun i => q (ind i))
      (fun i => Q (ind i)) (fun i => hq (ind i))
      (fun i => hqQ (ind i)) (fun i => hQ (ind i))
      (fun i j _ => hderiv (ind i) j) (fun i => hfinal (ind i))
      (fun i j _ => hpinch (ind i) j) (fun i => hpinchFinal (ind i)) hrho (by
        intro R hR hRrho
        let r := (rho - R) / 2
        have hr : 0 < r := half_pos (sub_pos.mpr hRrho)
        have hRr : R + r < rho := by dsimp [r]; linarith only [hRrho]
        obtain ⟨B, hB⟩ := hinner (R + r) (by positivity) hRr
        let Amax := max 1 B
        have hAmax : 1 ≤ Amax := le_max_left _ _
        have hBA : B ≤ Amax := le_max_right _ _
        let θ := min θ₀ (1 / (6 * ((Ctime : ℝ) + 1) * Amax))
        have hθ : 0 < θ := lt_min hθ₀ (by positivity)
        have hθθ₀ : θ ≤ θ₀ := min_le_left _ _
        have hθbudget : θ * (6 * ((Ctime : ℝ) + 1) * Amax) ≤ 1 :=
          (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
        have hbudget : 6 * (Ctime : ℝ) * (Amax * θ) ≤ 1 := by
          calc
            6 * (Ctime : ℝ) * (Amax * θ) ≤
                6 * ((Ctime : ℝ) + 1) * (Amax * θ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by norm_num))
                (mul_nonneg (zero_le_one.trans hAmax) hθ.le)
            _ = θ * (6 * ((Ctime : ℝ) + 1) * Amax) := by ring
            _ ≤ 1 := hθbudget
        refine ⟨r, Amax, θ, hr, hRr, hAmax, hθ, hbudget, ?_⟩
        filter_upwards [hind.tendsto_atTop.eventually hB] with i hi
        refine ⟨hi.1, ?_, Fin.last (H (ind i)).eventCount, Fin.le_last (Fin.last (H (ind i)).eventCount), ?_, ?_⟩
        · intro y hy
          have hb := (div_le_iff₀ (hQpos (ind i))).mp (hi.2 y hy)
          exact hb.trans
            ((mul_le_mul_of_nonneg_right hBA (hQpos (ind i)).le).trans
              (le_mul_of_one_le_left
                (mul_nonneg (zero_le_one.trans hAmax) (hQpos (ind i)).le) (by norm_num)))
        · intro y _
          exact ⟨BackwardPointTrace.singleton (H (ind i)).toHistory (Fin.last (H (ind i)).eventCount) y.val⟩
        · have hdiv : θ / Q (ind i) ≤ θ₀ / Q (ind i) :=
            div_le_div_of_nonneg_right hθθ₀ (hQpos (ind i)).le
          exact le_trans (hwindow (ind i)) (sub_le_sub_left hdiv (time (ind i)))
        )
      (fun r R hr hrR _ J hJ => hvolLoc r R hr hrR J hJ)
  dsimp only at hconv
  obtain ⟨f, hf, r, hr, hrlim, P, F, M, hcanonicalDomain, hradial, hcompact, hcapture,
      hmetric⟩ := hconv
  have hscalarOne :=
    Perelman.KappaSolutions.pointedScalar_base_eq_of_metricCG_canonical_domains M
      hcanonicalDomain (by
        intro n
        change metricScalarAt (scaleMetric
          ((A (ind (f n))).flow.scalar (time (ind (f n))) (x (ind (f n))).val)
          (hQpos (ind (f n))) (L (ind (f n))).metric) (x (ind (f n))) = 1
        rw [metricScalarAt_scaleMetric, endpoint_scalar_eq', inv_mul_cancel₀]
        exact (hQpos (ind (f n))).ne')
  exact ⟨f, hf, r, hr, hrlim, P, F, M, hscalarOne, hcanonicalDomain, hradial, hcompact,
    hcapture, hmetric, fun n => hfinite (f n), hdist.comp hf.tendsto_atTop,
    hscalarEscape.comp hf.tendsto_atTop⟩

end GC.LongTime.Ch12
