module

public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.VaryingPullback

public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Topology.Manifold.Background

namespace DifferentialGeometry.Geometry.Metric.Convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] [SigmaCompactSpace X]
  [IsManifold I 1 X] [IsManifold I 2 X]
  [VectorBundle ℝ E (TangentSpace I : X → Type _)]
  [ContMDiffVectorBundle 1 E (TangentSpace I : X → Type _) I]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
  [IsManifold ThreeModel ∞ N] [T2Space N] [SigmaCompactSpace N]

omit [I.Boundaryless] [VectorBundle ℝ E (TangentSpace I : X → Type _)]
  [ContMDiffVectorBundle 1 E (TangentSpace I : X → Type _) I] in
theorem eventually_metricDerivNormSupOn_scale_pullback_lt
    {K : Set N} (p : ℕ)
    (gSeq : ℕ → SmoothRiemannianMetric ThreeModel N) (gInf : SmoothRiemannianMetric ThreeModel N)
    (hconv : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ j ≤ p, ∀ y ∈ K,
      metricDerivNorm j (gSeq n) gInf gInf y < δ)
    (V : ℕ → TopologicalSpace.Opens N)
    (Φ : ∀ n, X ≃ₘ⟮I, ThreeModel⟯ V n)
    (T : Set X) (_hT : IsCompact T) (U : ℕ → Set X) (hU : ∀ n, IsOpen (U n))
    (hTU : ∀ n, T ⊆ U n)
    (himage : ∀ᶠ n in atTop, ∀ x ∈ T, (Φ n x).1 ∈ interior K)
    (gSource gTerm : ℕ → SmoothRiemannianMetric I X)
    (hgSource : ∀ n, gSource n = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      ((gSeq n).restrictOpen (V n)) (Φ n))
    (hgTerm : ∀ n, gTerm n = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (gInf.restrictOpen (V n)) (Φ n))
    (gRef : SmoothRiemannianMetric I X)
    {Q Q' : ℕ → ℝ} (hQ : ∀ n, 0 < Q n) (hQ' : ∀ n, 0 < Q' n)
    {qmin qmax : ℝ} (hqmin : 0 < qmin)
    (hrange : ∀ᶠ n in atTop, qmin ≤ Q n ∧ Q n ≤ qmax)
    (hscale : Tendsto (fun n => Q' n - Q n) atTop (𝓝 0))
    (hsource : ∀ᶠ n in atTop, ∀ x ∈ U n, ∀ j ≤ p,
      metricDerivNorm j (scaleMetric (Q n) (hQ n) (gSource n)) gRef gRef x ≤ 1 / 4) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      metricDerivNormSupOn T p
        (scaleMetric (Q n) (hQ n) (gSource n))
        (scaleMetric (Q' n) (hQ' n) (gTerm n)) gRef < ε := by
  intro ε hε
  obtain ⟨C, B, hC, hB, hcontrol⟩ :=
    Convergence.CovariantDerivative.Norm.exists_uniform_reference_bounds_of_scaled_metric_jets (I := I) (M := X) p hqmin
  have hequiv : ∀ᶠ n in atTop, ∀ x ∈ U n, ∀ v : TangentSpace I x,
      C⁻¹ * (gSource n).inner x v v ≤ gRef.inner x v v ∧
        gRef.inner x v v ≤ C * (gSource n).inner x v v := by
    filter_upwards [hrange, hsource] with n hn hc
    exact (hcontrol (U n) (hU n) (gSource n) gRef (Q n) (hQ n) hn.1 hn.2 hc).1
  have hjets : ∀ᶠ n in atTop, ∀ x ∈ U n, ∀ j : ℕ, 1 ≤ j → j ≤ p →
      Real.sqrt (normSq0S gRef x (2 + j)
        (iterCov (gSource n) 2 (Connection.MetricCompatibility.Tensor.metricTensorField gRef) j x)) ≤ B := by
    filter_upwards [hrange, hsource] with n hn hc
    exact (hcontrol (U n) (hU n) (gSource n) gRef (Q n) (hQ n) hn.1 hn.2 hc).2
  have hterminal := Naturality.eventually_metricDerivNorm_pullbackCross_of_uniform_jets
    (I := I) p gSeq gInf hconv V Φ T _hT U hU hTU himage
    gSource hgSource gRef hC hB hQ (hrange.mono fun _ hn => hn.2) hequiv hjets
  let Z := (2 + Real.sqrt (Module.finrank ℝ E : ℝ)) / qmin
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hweight : Tendsto (fun n => |Q n - Q' n| * Z) atTop (𝓝 0) := by
    simpa only [abs_sub_comm (Q' _) (Q _), abs_zero, zero_mul] using hscale.abs.mul_const Z
  have hsmall : ∀ᶠ n in atTop, |Q n - Q' n| * Z < ε / 4 :=
    hweight.eventually_lt_const (by positivity)
  filter_upwards [hterminal (ε / 4) (by positivity), hterminal 1 (by norm_num),
    hsource, hrange, hsmall] with n ht htone hc hr hs
  have hcov : ∀ j ≤ p, ∀ x ∈ T, Bounds.metricCovDerivNorm j (gTerm n) gRef x ≤ Z := by
    intro j hj x hx
    have hb := covNorm_le_add j (scaleMetric (Q n) (hQ n) (gSource n)) gRef gRef x
    have hself : Bounds.metricCovDerivNorm j gRef gRef x ≤ Real.sqrt (Module.finrank ℝ E : ℝ) := by
      cases j with
      | zero => rw [metricCovDerivNorm_self_zero]
      | succ j => rw [covNorm_self_succ]; positivity
    have hscaled : Bounds.metricCovDerivNorm j (scaleMetric (Q n) (hQ n) (gSource n)) gRef x ≤
        1 + Real.sqrt (Module.finrank ℝ E : ℝ) := by
      have hpoint := hc x (hTU n hx) j hj
      linarith
    have hdiff : metricDerivNorm j (scaleMetric (Q n) (hQ n) (gTerm n))
        (scaleMetric (Q n) (hQ n) (gSource n)) gRef x < 1 := by
      rw [hgTerm n]
      have h := htone j hj x hx
      rw [metricDerivNorm_symm j
        (scaleMetric (Q n) (hQ n) (gSource n))
        (scaleMetric (Q n) (hQ n)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gInf.restrictOpen (V n)) (Φ n))) gRef x] at h
      exact h
    have hbound := covNorm_le_add j (scaleMetric (Q n) (hQ n) (gTerm n))
      (scaleMetric (Q n) (hQ n) (gSource n)) gRef x
    rw [metricCovDerivNorm_scaleMetric_left] at hbound
    have hterm : Q n * Bounds.metricCovDerivNorm j (gTerm n) gRef x ≤
        2 + Real.sqrt (Module.finrank ℝ E : ℝ) := by linarith
    have hn : 0 ≤ Bounds.metricCovDerivNorm j (gTerm n) gRef x := Real.sqrt_nonneg _
    apply (le_div_iff₀ hqmin).mpr
    have hlow := mul_le_mul_of_nonneg_right hr.1 hn
    nlinarith
  apply lt_of_le_of_lt (Convergence.Time.metricDerivNormSupOn_le_of_forall T p _ _ gRef (ε / 2)
    (half_pos hε).le ?_) (by linarith)
  intro j hj x hx
  have hchange : metricDerivNorm j (scaleMetric (Q n) (hQ n) (gTerm n))
      (scaleMetric (Q' n) (hQ' n) (gTerm n)) gRef x < ε / 4 := by
    rw [metricDerivNorm_scaleMetric_same_metric]
    exact (mul_le_mul_of_nonneg_left (hcov j hj x hx) (abs_nonneg _)).trans_lt hs
  have hlim : metricDerivNorm j (scaleMetric (Q n) (hQ n) (gSource n))
      (scaleMetric (Q n) (hQ n) (gTerm n)) gRef x < ε / 4 := by
    rw [hgTerm n]
    exact ht j hj x hx
  have htri := metricDerivNorm_triangle j
    (scaleMetric (Q n) (hQ n) (gSource n)) (scaleMetric (Q n) (hQ n) (gTerm n))
    (scaleMetric (Q' n) (hQ' n) (gTerm n)) gRef x
  linarith

end DifferentialGeometry.Geometry.Metric.Convergence
