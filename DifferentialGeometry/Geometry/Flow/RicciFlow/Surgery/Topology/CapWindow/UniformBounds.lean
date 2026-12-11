module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarDerivativeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.InitialTimeConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.InitialTipCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.MarkedScalarBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.WindowFlowDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.WindowMetricComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventCutScaleProtection
public import DifferentialGeometry.Analysis.Calculus.Derivative.Bounds
public import DifferentialGeometry.Geometry.Curvature.ScalarGradientTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.ScalarDerivativeTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncoming
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence
public import DifferentialGeometry.Topology.Order.FiniteMonotone
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurvivorInitialCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFirstLossIncoming
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorChartFlow
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphImmersion
public import DifferentialGeometry.Geometry.Neck.ProductCapExclusion
public import DifferentialGeometry.Geometry.Neck.StandardCap.MarkedWindow
public import DifferentialGeometry.Geometry.Submanifold.EqualDimensionImmersion
import all DifferentialGeometry.Geometry.Metric.Sphere.Isometry.KillingHopf
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

section
noncomputable section
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
universe uE uH uM

private theorem window_inclusion_isSmoothEmbedding {D D' : ℝ} (hDD : D ≤ D') :
    IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (TopologicalSpace.Opens.inclusion
        (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow D' from
          by
          intro x hx
          change ‖x‖ < D' + 1
          change ‖x‖ < D + 1 at hx
          linarith only [hx, hDD])) := by
  let inc := TopologicalSpace.Opens.inclusion
    (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow D' from
      by
          intro x hx
          change ‖x‖ < D' + 1
          change ‖x‖ < D + 1 at hx
          linarith only [hx, hDD])
  have hc : ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ inc := contMDiff_inclusion _
  have hl := DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
    inc hc (fun x => by rw [mfderiv_opens_incl]; exact fun v w h => h) rfl
  apply Topology.Manifold.localDiffeomorph_isSmoothEmbedding_of_injective hl
  intro x y h
  exact Subtype.ext (congrArg (fun z : StaticCap.standardCapWindow D' => z.val) h)

theorem prepared_window_restriction_bounds
    {D Dbig : ℝ} (hD : 0 < D) (hmargin : D + 1 ≤ Dbig)
    {E : Type uE} {H : Type uH} {M : Type uM} {N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N]
    {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
    {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
    (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA Dbig m ζ) (hζ : ζ ≤ 1 / 2)
    (h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel N)
    (Jbig : StaticCap.standardCapWindow Dbig → N) (hJbig : IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Jbig)
    {q C₀ : ℝ}
    (hzero : ∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
      q * h.inner (Jbig x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Jbig x v)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Jbig x z))
    (hscalarbig : ∀ x : StaticCap.standardCapWindow Dbig, ‖x.val‖ < Dbig → metricScalarAt h (Jbig x) ≤ C₀*q) :
    let hDD : D ≤ Dbig := by linarith only [hmargin];
    let inc := TopologicalSpace.Opens.inclusion
      (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow Dbig from by
        intro x hx
        change ‖x‖ < Dbig+1
        change ‖x‖ < D+1 at hx
        linarith only [hx,hmargin]);
    let ws := w.restrictWindow hD hDD;
    let J := Jbig ∘ inc;
    IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J ∧
    (∀ x : StaticCap.standardCapWindow D, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      ws.windowMetric.inner x v v ≤ (3/2:ℝ)*DifferentialGeometry.Geometry.Neck.metric.inner x.val v v) ∧
    (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), ws.windowMetric.inner x v z =
      q*h.inner (J x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x z)) ∧
    ∀ x : StaticCap.standardCapWindow D, metricScalarAt h (J x) ≤ C₀*q := by
  intro hDD inc ws J
  have hJ := hJbig.comp (window_inclusion_isSmoothEmbedding hDD) (by simp)
  have hpoint (x : StaticCap.standardCapWindow D) : ‖(inc x).val‖ < Dbig := x.property.trans_le hmargin
  refine ⟨hJ,?_,?_,fun x => hscalarbig (inc x) (hpoint x)⟩
  · intro x v
    rw [Surgery.StandardCap.CanonicalStaticInsertionWitness.restrictWindow_windowMetric]
    change w.windowMetric.inner (inc x) v v ≤ _
    have hb := (w.window_inner_bounds hζ (hpoint x) v).2
    rw [standardCapMetric_eq_metric] at hb
    change w.windowMetric.inner (inc x) v v ≤ (3/2:ℝ)*DifferentialGeometry.Geometry.Neck.metric.inner x.val v v at hb
    exact hb
  · intro x v z
    rw [Surgery.StandardCap.CanonicalStaticInsertionWitness.restrictWindow_windowMetric]
    change w.windowMetric.inner (inc x) v z = _
    have hz := hzero (inc x) (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (inc x) from v)
      (show TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (inc x) from z)
    let hs : StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow Dbig := by
      intro y hy
      change ‖y‖ < Dbig + 1
      change ‖y‖ < D + 1 at hy
      linarith only [hy,hmargin]
    have hd := mfderiv_comp x (hJbig.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_inclusion (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (n := ∞) hs).mdifferentiableAt (by simp))
    simp only [mfderiv_opens_incl] at hd
    dsimp only [TangentSpace] at hd hz ⊢
    rw [hd]
    exact hz

private theorem terminal_chart_metric
    (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) {D q : ℝ} (hq : 0 < q)
    (Ξ : StaticCap.standardCapWindow D → H.backwardSurvivorTerminalFace first i hf)
    (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorTerminalFace first i hf))
    (hlast : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      G t = H.backwardSurvivorTerminalFaceMetric first i hf t)
    (L : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D))
    (hmetric : ∀ t, L.metric t =
      localPullMetric (scaleMetric q hq (G (H.time first + t / q))) Ξ hΞ) :
    ∀ x (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      (L.metric (q * (H.time i.succ - H.time first))).inner x v w =
        (scaleMetric q hq (H.event i).terminal.metric).inner
          ((H.backwardSurvivorTerminalFaceMap first i hf ∘ Ξ) x)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorTerminalFaceMap first i hf ∘ Ξ) x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorTerminalFaceMap first i hf ∘ Ξ) x w) := by
  intro x v w
  rw [hmetric, mul_div_cancel_left₀ _ hq.ne', add_sub_cancel,
    hlast _ ⟨(H.time_strictMono i.castSucc_lt_succ).le, le_rfl⟩,
    H.backwardSurvivorTerminalFaceMetric_terminal]
  rw [localPullMetric_inner, scaleMetric_inner, localPullMetric_inner, scaleMetric_inner]
  rw [mfderiv_comp x
    ((H.backwardSurvivorTerminalFaceMap_isLocalDiffeomorph first i hf).contMDiff.mdifferentiableAt (by simp))
    (hΞ.contMDiff.mdifferentiableAt (by simp))]
  rfl

private theorem terminal_ricci_lower_bound_of_pull_metric
    {D q : ℝ} {N : Type*} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N] [T2Space N]
    (hq : 0 < q) (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel N)
    (g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (StaticCap.standardCapWindow D))
    (Φ : StaticCap.standardCapWindow D → N) (hΦ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ)
    (tip : StaticCap.standardCapWindow D)
    (hpull : g₀ = localPullMetric (scaleMetric q hq g) Φ hΦ)
    (htipRic : ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel tip,
      (1 / 2 : ℝ) * g₀.inner tip w w ≤ ricciTensor g₀ tip w w) :
    ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ tip),
      (1 / 2 : ℝ) * q * g.inner (Φ tip) v v ≤ ricciTensor g (Φ tip) v v := by
  intro v
  obtain ⟨w, hw⟩ := (hΦ.mfderivToContinuousLinearEquiv (by simp) tip).surjective v
  have hd : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Φ tip w = v := hw
  have hh := htipRic w
  rw [hpull, localPullMetric_inner, ricciTensor_localPull] at hh
  change (1 / 2 : ℝ) * (scaleMetric q hq g).inner (Φ tip)
    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Φ tip w) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Φ tip w) ≤
    ricciTensor (scaleMetric q hq g) (Φ tip)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Φ tip w) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Φ tip w) at hh
  rw [hd, ricciTensor_scaleMetric, scaleMetric_inner] at hh
  simpa only [mul_assoc] using hh

private theorem scalar_upper_bound_of_pull_metric_curvature
    {D : ℝ} {N : Type*} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N] [T2Space N]
    (g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (StaticCap.standardCapWindow D))
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel N)
    (Φ : StaticCap.standardCapWindow D → N) (hΦ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ)
    (hΦinj : Injective Φ)
    (hmet : ∀ x (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      g₀.inner x v w = g.inner (Φ x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Φ x v)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Φ x w))
    (K : ℝ) (hRm : ∀ x, normSq0S g₀ x 4 (metricRm04At g₀ x) ≤ K) :
    ∀ y ∈ range Φ, metricScalarAt g y ≤ 9 * Real.sqrt K + 1 := by
  rintro _ ⟨x, rfl⟩
  have hscal := scalar_abs_le_rm g₀ x
  have hdim : Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) = 3 := by
    change Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3
    simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  rw [hdim] at hscal
  have hnorm : Real.sqrt (normSq0S g₀ x 4 (metricRm04At g₀ x)) ≤ Real.sqrt K :=
    Real.sqrt_le_sqrt (hRm x)
  have heq := (curvature_of_injective_local_isometry g₀ g Φ hΦ hΦinj hmet x).1
  rw [← heq]
  norm_num only [Nat.cast_ofNat, show (3 : ℝ)^2=9 by norm_num] at hscal
  exact ((le_abs_self (metricScalarAt g₀ x)).trans
    (hscal.trans (mul_le_mul_of_nonneg_left hnorm (by norm_num)))).trans
    (le_add_of_nonneg_right (by norm_num))

theorem exists_uniform_cap_window_survival_time_of_radius_lower_bound
    (C₀ : ℝ) (C : ℝ≥0) (hC₀ : 0 < C₀) :
    ∃ η ε₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      ∀ D : ℝ, 65 ≤ D → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ζ),
      4 ≤ m → ζ ≤ ε₀ →
      (∀ x : StaticCap.standardCapWindow D, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        w.windowMetric.inner x v v ≤ (3/2 : ℝ) * DifferentialGeometry.Geometry.Neck.metric.inner x.val v v) →
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (J : StaticCap.standardCapWindow D → (H.stage first).Carrier),
      IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J →
      ∀ (q q₀ a₀ : ℝ), 0 < q → 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (J x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x z)) →
      (∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ C₀ * q) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      q * (H.time last - H.time first) ≤ η →
      ∀ (z : StaticCap.standardCapWindow D) (endpoint : (H.stage last).Carrier)
        (A : Surgery.Topology.BackwardPointTrace H first last hle endpoint), A.point first le_rfl hle = J z →
      ∃ Ψ : StaticCap.standardCapWindow D → H.backwardSurvivorDomain first last hle,
        IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ ∧
        ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ψ x) = J x := by
  let K := (2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4))) ^ 2
  let Cs := 9 * Real.sqrt K + 1
  have hCs : 0 < Cs := by dsimp [Cs]; positivity
  obtain ⟨ηtip, ε₀, hηtip, hηtip1, hε₀, hεhalf, htip⟩ :=
    Surgery.StandardCap.exists_uniform_initial_tip_ricci_lower_bound_of_local_curvature 1 K (by norm_num)
  obtain ⟨ηdist, hηdist, hdist⟩ :=
    Surgery.StandardCap.exists_uniform_window_flow_edist_bound_of_initial_metric_upper K
  let η := min ηtip (min ηdist (8 * C * C₀ + 1)⁻¹)
  have hη : 0 < η := lt_min hηtip (lt_min hηdist (by positivity))
  refine ⟨η, ε₀, hη, hε₀, hεhalf, ?_⟩
  intro D hD65
  have hD : 0 < D := by linarith only [hD65]
  obtain ⟨δ₀, hδ₀, hprotect⟩ := Surgery.Topology.exists_cutoff_protection_tolerance_of_ricci_lower_bound
    hCs (by positivity : 0 ≤ 4 * (D + 1)) (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨δ₀, hδ₀, ?_⟩
  intro E H0 M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA m ζ w hm hζ hupper
    H first last hle J hJ q q₀ a₀ hq hq₀ hq₀Q haq hzero hscalar parameters records
    hfixed hlower hδ hderiv htime z endpoint Atrace hanchor
  have htime8 : 8 * C * (H.time last - H.time first) * (C₀ * q) ≤ 1 := by
    have hh := htime.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hden : 0 < 8 * (C : ℝ) * C₀ + 1 := by positivity
    have hm := (le_div_iff₀ hden).mp (show q * (H.time last - H.time first) ≤
      1 / (8 * (C : ℝ) * C₀ + 1) from by simpa only [one_div] using hh)
    have ht0 := H.time_strictMono.monotone hle
    calc
      8 * C * (H.time last - H.time first) * (C₀ * q) =
          (q * (H.time last - H.time first)) * (8 * (C : ℝ) * C₀) := by ring
      _ ≤ (q * (H.time last - H.time first)) * (8 * (C : ℝ) * C₀ + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num))
          (mul_nonneg hq.le (sub_nonneg.mpr ht0))
      _ ≤ 1 := hm
  have hsurvive : range J ⊆ range (H.backwardSurvivorMap first last hle first le_rfl hle) := by
    by_contra hnot
    obtain ⟨i, hf, hl, _, Ξ, hΞs, hbirth, xbad, hbad⟩ :=
      H.exists_first_event_incoming_chart_of_initial_scalar_bound first last hle J hJ
        hq₀ hq₀Q hscalar hderiv htime8 hnot
    have hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ := fun x =>
      DifferentialGeometry.Geometry.isLocalDiffeomorphAt_of_isImmersionAt_of_finrank_eq rfl
        (hΞs.isImmersion.isImmersionAt x)
    let θ := q * (H.time i.succ - H.time first)
    have hθ : 0 < θ := mul_pos hq (sub_pos.mpr (H.time_strictMono (hf.trans_lt i.castSucc_lt_succ)))
    have hθη : θ ≤ η :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (H.time_strictMono.monotone hl) _) hq.le).trans htime
    have hθcap : θ ≤ ηtip := hθη.trans (min_le_left _ _)
    have hθdist : θ ≤ ηdist := hθη.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hθ1 : θ ≤ 1 := hθcap.trans hηtip1
    have htime2 : 2 * C * C₀ * θ ≤ 1 := by
      have hθle : θ ≤ q * (H.time last - H.time first) :=
        mul_le_mul_of_nonneg_left
          (sub_le_sub_right (H.time_strictMono.monotone hl) _) hq.le
      have hc : 0 ≤ (C : ℝ) * C₀ := mul_nonneg C.coe_nonneg hC₀.le
      have hlarge := mul_le_mul_of_nonneg_left hθle hc
      have hnonneg := mul_nonneg hc hθ.le
      have hsmall : 2 * C * C₀ * θ ≤
          8 * C * (H.time last - H.time first) * (C₀ * q) := by
        nlinarith only [hlarge, hnonneg]
      exact hsmall.trans htime8
    obtain ⟨G, hslabs, hlast, L, hL, hLzero, hmetric, hgram, hRm⟩ :=
      exists_normalized_backwardSurvivor_chart_solution_curvature_bound Ξ hΞ J hbirth
        hq₀ hq hq₀Q w.windowMetric hzero haq
        (fun x j hj hji => hderiv j hj (by
          exact (Fin.succ_le_succ_iff.mpr (show j ≤ i from hji)).trans hl) _)
        hscalar records hfixed hlower htime2
    have hcurv : ∀ t ∈ Icc 0 θ, ∀ x : StaticCap.standardCapWindow D,
        nablaKRm04NormSqIntrinsic L 0 t x ≤ K := by
      simpa only [nablaKRm04NormSqIntrinsic, Family.nablaKRm04Field_zero, Nat.add_zero] using hRm
    let Φ := H.backwardSurvivorTerminalFaceMap first i hf ∘ Ξ
    have hΦ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ :=
      isLocalDiffeomorph_comp (H.backwardSurvivorTerminalFaceMap_isLocalDiffeomorph first i hf) hΞ
    have hΦinj : Injective Φ :=
      (H.backwardSurvivorTerminalFaceMap_injective first i hf).comp hΞs.isEmbedding.injective
    let h := scaleMetric q hq (H.event i).terminal.metric
    have hmet := terminal_chart_metric H first i hf hq Ξ hΞ G hlast L hmetric
    let tip : StaticCap.standardCapWindow D := ⟨0, by change ‖(0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ < D + 1; simpa using (by linarith only [hD65] : (0 : ℝ) < D + 1)⟩
    have htipRic := htip w hD65 hm hζ _ θ hθ hθ1 (fun _ ht => ht) (fun _ ht => ht)
      L hL hLzero hgram (fun t ht x _ => hcurv t ht x) θ
      ⟨hθ.le, le_min hθcap le_rfl⟩ tip rfl
    have hpull : L.metric θ = localPullMetric h Φ hΦ := by
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      exact (hmet x v w).trans (localPullMetric_inner h Φ hΦ x v w).symm
    have hRic : ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ tip),
        (1 / 2 : ℝ) * q * (H.event i).terminal.metric.inner (Φ tip) v v ≤
          ricciTensor (H.event i).terminal.metric (Φ tip) v v :=
      terminal_ricci_lower_bound_of_pull_metric hq (H.event i).terminal.metric
        (L.metric θ) Φ hΦ tip hpull htipRic
    have hconnected : IsPreconnected (range Φ) := by
      let : PreconnectedSpace (StaticCap.standardCapWindow D) := by
        apply isPreconnected_iff_preconnectedSpace.mp
        change IsPreconnected {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace | ‖x‖ < D+1}
        simpa only [Metric.ball, dist_zero_right] using
          (convex_ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (D+1)).isPreconnected
      exact isPreconnected_range hΦ.contMDiff.continuous
    have hscalarouter : ∀ y ∈ range Φ, metricScalarAt h y ≤ Cs :=
      scalar_upper_bound_of_pull_metric_curvature (L.metric θ) h Φ hΦ hΦinj hmet K
        (hRm θ ⟨hθ.le, le_rfl⟩)
    have hdiam : ∀ x ∈ range Φ, ∀ y ∈ range Φ,
        riemannianEDistOf h x y ≤ ENNReal.ofReal (4 * (D+1)) := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      have hmapdist := edistOf_le_of_quad_of_localDiffeomorph (L.metric θ) h Φ hΦ
        (by norm_num : (0 : ℝ) < 1) (fun a v => by rw [← hmet]; simp only [one_mul]; rfl) x y
      have hlocaldist := hdist D _ θ hθdist (fun _ ht => ht) (fun _ ht => ht) L hL
        (fun x v => by rw [hLzero]; exact hupper x v) hcurv θ ⟨hθ.le, le_rfl⟩ x y
      have hx : ‖x.val‖ < D+1 := x.property
      have hy : ‖y.val‖ < D+1 := y.property
      simp only [Real.sqrt_one, _root_.ENNReal.ofReal_one, one_mul] at hmapdist
      exact hmapdist.trans (hlocaldist.trans (ENNReal.ofReal_le_ofReal (by linarith only [hx, hy])))
    have hcross := H.exists_regularCrossing_of_backwardSurvivor_initial_eq first last hle J i hf hl
      Ξ hbirth z endpoint Atrace hanchor
    have hscalarraw : ∀ y ∈ range Φ, metricScalarAt (H.event i).terminal.metric y ≤ Cs * q := by
      intro y hy
      have hh := hscalarouter y hy
      rw [metricScalarAt_scaleMetric, ← div_eq_inv_mul] at hh
      exact (div_le_iff₀ hq).mp hh
    have hKold := hprotect H i parameters (records i) (records i).old_eq_retained (hδ i hf hl)
      (range Φ) hconnected q hq hscalarraw hdiam (Φ tip) (mem_range_self tip) hRic
      (Φ z) (mem_range_self z) _ hcross
    obtain ⟨old, _, _, hcrossbad⟩ := (H.event i).exists_oldTerminal_eq_of_mem_interior_old
      (Φ xbad) (hKold (Φ xbad) (mem_range_self xbad))
    exact hbad ((H.event i).oldOutput old) hcrossbad
  have hF := H.backwardSurvivorMap_isSmoothEmbedding first last hle first le_rfl hle
  exact ⟨hF.lift J hsurvive, hF.isSmoothEmbedding_lift hJ (by simp) hsurvive,
    hF.comp_lift hsurvive⟩

theorem exists_uniform_incoming_cap_window_survival_time_of_radius_lower_bound
    (C₀ : ℝ) (C : ℝ≥0) (hC₀ : 0 < C₀) :
    ∃ η ε₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      ∀ D : ℝ, 65 ≤ D → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ζ),
      4 ≤ m → ζ ≤ ε₀ →
      (∀ x : StaticCap.standardCapWindow D, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        w.windowMetric.inner x v v ≤ (3/2 : ℝ) * DifferentialGeometry.Geometry.Neck.metric.inner x.val v v) →
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (J : StaticCap.standardCapWindow D → (H.stage first).Carrier),
      IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J →
      ∀ (q q₀ a₀ : ℝ), 0 < q → 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (J x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x z)) →
      (∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ C₀ * q) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      q * (s - H.time first) ≤ η →
      ∀ (z : StaticCap.standardCapWindow D) (endpoint : (H.stage last).Carrier)
        (A : Surgery.Topology.BackwardPointTrace H first last hle endpoint), A.point first le_rfl hle = J z →
      ∃ Ψ : StaticCap.standardCapWindow D → H.backwardSurvivorIncomingDomain first last hle G,
        IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ ∧
        ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ψ x).val = J x := by
  obtain ⟨η₀, ε₀, hη₀, hε₀, hεhalf, hsurvive⟩ :=
    exists_uniform_cap_window_survival_time_of_radius_lower_bound C₀ C hC₀
  let η := min η₀ (8 * C * C₀ + 1)⁻¹
  have hη : 0 < η := lt_min hη₀ (by positivity)
  refine ⟨η, ε₀, hη, hε₀, hεhalf, ?_⟩
  intro D hD
  obtain ⟨δ₀, hδ₀, hsurvive⟩ := hsurvive D hD
  refine ⟨δ₀, hδ₀, ?_⟩
  intro E H0 M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA m ζ w hm hζ hupper
    H first last hle s G hinit J hJ q q₀ a₀ hq hq₀ hq₀Q haq hzero hscalar parameters records
    hfixed hlower hδ hderiv hfinal htime z endpoint Atrace hanchor
  have hprior : q * (H.time last - H.time first) ≤ η₀ :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right G.lt.le _) hq.le).trans
      (htime.trans (min_le_left _ _))
  obtain ⟨Ψ, hΨ, hbirth⟩ := hsurvive w hm hζ hupper H first last hle J hJ
    q q₀ a₀ hq hq₀ hq₀Q haq hzero hscalar parameters records hfixed hlower hδ hderiv
    hprior z endpoint Atrace hanchor
  have htime8 : 8 * C * (s - H.time first) * (C₀ * q) ≤ 1 := by
    have hh := htime.trans (min_le_right _ _)
    have hden : 0 < 8 * (C : ℝ) * C₀ + 1 := by positivity
    have hm := (le_div_iff₀ hden).mp (show q * (s - H.time first) ≤
      1 / (8 * (C : ℝ) * C₀ + 1) from by simpa only [one_div] using hh)
    have ht0 := (H.time_strictMono.monotone hle).trans G.lt.le
    nlinarith [mul_nonneg hq.le (sub_nonneg.mpr ht0)]
  have hregular (x : StaticCap.standardCapWindow D) : (Ψ x).val ∈ G.terminalRegularRegion := by
    let B : Surgery.Topology.BackwardPointTrace H first last hle (Ψ x).val := Classical.choice (Ψ x).property
    apply B.mem_incoming_terminalRegularRegion_of_initial_scalar_bound G hinit (Ψ x).val hq₀ hq₀Q
      (fun j hf hl => hderiv j hf hl _) isOpen_univ (mem_univ _)
      (fun y _ => hfinal y) ?_ htime8
    rw [← H.backwardSurvivorMap_eq_point first last hle first le_rfl hle (Ψ x) B, hbirth]
    exact hscalar x
  let Ξ : StaticCap.standardCapWindow D → H.backwardSurvivorIncomingDomain first last hle G :=
    fun x => ⟨Ψ x, hregular x⟩
  exact ⟨Ξ, DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    (H.backwardSurvivorIncomingDomain first last hle G) Ξ hΨ, hbirth⟩

theorem exists_uniform_incoming_cap_window_survival_time
    (D r eps C₀ : ℝ) (C : ℝ≥0) (hC₀ : 0 < C₀)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ η ε₀ δ₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ζ),
      ⌈eps⁻¹⌉₊ + 2 ≤ m → ζ ≤ ε₀ →
      (∀ x : StaticCap.standardCapWindow D, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        w.windowMetric.inner x v v ≤ (3/2 : ℝ) * DifferentialGeometry.Geometry.Neck.metric.inner x.val v v) →
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (J : StaticCap.standardCapWindow D → (H.stage first).Carrier),
      IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J →
      ∀ (q q₀ a₀ : ℝ), 0 < q → 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (J x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x z)) →
      (∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ C₀ * q) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      q * (s - H.time first) ≤ η →
      ∀ (z : StaticCap.standardCapWindow D) (endpoint : (H.stage last).Carrier)
        (A : Surgery.Topology.BackwardPointTrace H first last hle endpoint), A.point first le_rfl hle = J z →
      ∃ Ψ : StaticCap.standardCapWindow D → H.backwardSurvivorIncomingDomain first last hle G,
        IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ ∧
        ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ψ x).val = J x := by
  have hinv : 1000 ≤ eps⁻¹ := by
    have hh := inv_anti₀ heps hepssmall
    norm_num at hh
    exact hh
  have hD : 65 ≤ D := by linarith [DifferentialGeometry.Geometry.Neck.transitionEnd_pos]
  obtain ⟨η, ε₀, hη, hε₀, hεhalf, hsurvive⟩ :=
    exists_uniform_incoming_cap_window_survival_time_of_radius_lower_bound C₀ C hC₀
  obtain ⟨δ₀, hδ₀, hsurvive⟩ := hsurvive D hD
  refine ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA m ζ w hm
  have hceil : 2 ≤ ⌈eps⁻¹⌉₊ := by
    exact_mod_cast (show (2 : ℝ) ≤ (⌈eps⁻¹⌉₊ : ℝ) from
      (by linarith : (2 : ℝ) ≤ eps⁻¹).trans (Nat.le_ceil _))
  exact hsurvive w (by omega)

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end

section
noncomputable section
open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
private theorem exists_uniform_incoming_cap_geometry
    (D r eps C₀ : ℝ) (C : ℝ≥0) (hC₀ : 0 < C₀)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ η ε₀ δ₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ζ),
      ⌈eps⁻¹⌉₊ + 2 ≤ m → ζ ≤ ε₀ →
      (∀ x : StaticCap.standardCapWindow D, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        w.windowMetric.inner x v v ≤ (3/2 : ℝ) * DifferentialGeometry.Geometry.Neck.metric.inner x.val v v) →
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (J : StaticCap.standardCapWindow D → (H.stage first).Carrier),
      IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J →
      ∀ (q q₀ a₀ : ℝ) (hq : 0 < q), 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (J x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x z)) →
      (∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ C₀ * q) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      q * (s - H.time first) ≤ η →
      ∀ (z : StaticCap.standardCapWindow D) (x : G.terminalRegularOpen)
        (A : Surgery.Topology.BackwardPointTrace H first last hle x.val), ‖z.val‖ < r →
        A.point first le_rfl hle = J z →
      ∃ (Ξ : StaticCap.standardCapWindow D → H.backwardSurvivorIncomingDomain first last hle G),
        IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ ∧
        (∀ y, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ y).val = J y) ∧
        ∃ (p tip : StaticCap.standardCapWindow D), p.val = r • (spherePoint : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∧ tip.val = 0 ∧
          ∃ (nk : SpatialNeck (scaleMetric q hq L.metric) eps
              (H.backwardSurvivorIncomingMap first last hle G (Ξ p)))
            (K : CompactDomain G.terminalRegularOpen),
            x ∈ interior K.carrier ∧ Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
            K.carrier = (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) ''
              {y : StaticCap.standardCapWindow D | ‖y.val‖ ≤ r} ∧
            frontier K.carrier = range (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (y, 0)) ∧
            |metricScalarAt (scaleMetric q hq L.metric)
              (H.backwardSurvivorIncomingMap first last hle G (Ξ p)) - 1| < 1/8 ∧
            K.carrier ⊆ riemannianBallOf (scaleMetric q hq L.metric)
              (H.backwardSurvivorIncomingMap first last hle G (Ξ tip)) (2*r) := by
  let K₀ := (2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4))) ^ 2
  obtain ⟨η₁, ε₁, δ₀, hη₁, hε₁, hε₁half, hδ₀, hsurvive⟩ :=
    exists_uniform_incoming_cap_window_survival_time D r eps C₀ C hC₀ heps hepssmall hr hfit
  obtain ⟨η₂, ε₂, Ccap, hη₂, hη₂one, hε₂, hε₂half, _, hcap⟩ :=
    Surgery.StandardCap.exists_uniform_spatial_cap_frontier_of_local_curvature D r 1 K₀ eps heps
      (hepssmall.trans_lt (by norm_num)) hr hfit (by norm_num)
  let η := min η₁ (min η₂ (2 * C * C₀ + 1)⁻¹)
  refine ⟨η, min ε₁ ε₂, δ₀, lt_min hη₁ (lt_min hη₂ (by positivity)),
    lt_min hε₁ hε₂, (min_le_left _ _).trans hε₁half, hδ₀, ?_⟩
  intro E H0 M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA m ζ w hm hζ hupper
    H first last hle s G L hinit J hJ q q₀ a₀ hq hq₀ hq₀Q haq hzero hscalar parameters records
    hfixed hlower hδ hderiv hfinal htime z x Atrace hz hanchor
  obtain ⟨Ξ, hΞs, hbirth⟩ := hsurvive w hm (hζ.trans (min_le_left _ _)) hupper
    H first last hle s G hinit J hJ q q₀ a₀ hq hq₀ hq₀Q haq hzero hscalar parameters records
    hfixed hlower hδ hderiv hfinal (htime.trans (min_le_left _ _)) z x.val Atrace hanchor
  have hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ := fun y =>
    DifferentialGeometry.Geometry.isLocalDiffeomorphAt_of_isImmersionAt_of_finrank_eq rfl
      (hΞs.isImmersion.isImmersionAt y)
  let θ := q * (s - H.time first)
  have hθ : 0 < θ := mul_pos hq (sub_pos.mpr ((H.time_strictMono.monotone hle).trans_lt G.lt))
  have hθ₂ : θ ≤ η₂ := htime.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθone : θ ≤ 1 := hθ₂.trans hη₂one
  have htime2 : 2 * C * C₀ * θ ≤ 1 := by
    have hh := htime.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hden : 0 < 2 * (C : ℝ) * C₀ + 1 := by positivity
    have hm := (le_div_iff₀ hden).mp (show θ ≤ 1 / (2 * (C : ℝ) * C₀ + 1) from
      by simpa only [one_div] using hh)
    nlinarith only [hm, hθ.le]
  obtain ⟨gflow, hslabs, hlast, S, hS, hSzero, hmetric, hgram, hRm⟩ :=
    exists_normalized_backwardSurvivorIncoming_chart_solution_curvature_bound G L hinit Ξ hΞ J hbirth
      hq₀ hq hq₀Q w.windowMetric hzero haq
      (fun y j hf hl => hderiv j hf hl _) (fun y => hfinal _) hscalar records hfixed hlower htime2
  let Φ : StaticCap.standardCapWindow D → G.terminalRegularOpen :=
    H.backwardSurvivorIncomingMap first last hle G ∘ Ξ
  have hΦ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ :=
    isLocalDiffeomorph_comp (H.backwardSurvivorIncomingMap_isLocalDiffeomorph first last hle G) hΞ
  have hΦinj : Injective Φ :=
    (H.backwardSurvivorIncomingMap_injective first last hle G).comp hΞs.isEmbedding.injective
  let h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen := scaleMetric q hq L.metric
  have hmet : ∀ (y : StaticCap.standardCapWindow D) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y), (S.metric θ).inner y v w =
      h.inner (Φ y) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Φ y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Φ y w) := by
    intro y v w
    rw [hmetric]
    have hclock : H.time first + θ / q = s := by
      dsimp only [θ]
      rw [mul_div_cancel_left₀ _ hq.ne', add_sub_cancel]
    rw [hclock, hlast s ⟨G.lt.le, le_rfl⟩, H.backwardSurvivorIncomingMetric_terminal]
    rw [localPullMetric_inner, scaleMetric_inner, localPullMetric_inner]
    dsimp only [h]
    rw [scaleMetric_inner]
    dsimp only [Φ]
    rw [mfderiv_comp y
      ((H.backwardSurvivorIncomingMap_isLocalDiffeomorph first last hle G).contMDiff.mdifferentiableAt (by simp))
      (hΞ.contMDiff.mdifferentiableAt (by simp))]
    rfl
  have hcurv : ∀ (t : ℝ), t ∈ Icc 0 θ → ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ 64*(r+eps⁻¹) →
      nablaKRm04NormSqIntrinsic (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D) S 0 t y ≤ K₀ := by
    intro t ht y _
    simpa only [nablaKRm04NormSqIntrinsic, Family.nablaKRm04Field_zero, Nat.add_zero] using hRm t ht y
  obtain ⟨_, hinner⟩ := hcap w hm (hζ.trans (min_le_right _ _)) _ θ hθ hθone
    (fun _ ht => ht) (fun _ ht => ht) S hS hSzero hgram hcurv θ
      ⟨hθ.le, le_min hθ₂ le_rfl⟩ h Φ hΦ hΦinj hmet
  obtain ⟨p, tip, hp, htip, nk, K, hK, hcore, _, hint, _, hfront, _, _, hsc, hball⟩ :=
    hinner 0 ⟨neg_lt_zero.mpr (inv_pos.mpr heps), inv_pos.mpr heps⟩
  have hpoint : Φ z = x :=
    H.backwardSurvivorIncomingMap_eq_of_initial_point_eq first last hle G J Ξ hbirth x Atrace z hanchor.symm
  refine ⟨Ξ, hΞs, hbirth, p, tip, hp, htip, nk, K, ?_, hcore, ?_, hfront, hsc, ?_⟩
  · rw [← hpoint]
    exact hint z (by simpa only [add_zero] using hz)
  · simpa only [add_zero] using hK
  · simpa only [add_zero, h, Φ, Function.comp_apply] using hball

private theorem exists_uniform_incoming_cap_product_exclusion
    (D r eps C₀ : ℝ) (C : ℝ≥0) (hC₀ : 0 < C₀)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ η ε₀ δ₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ζ),
      ⌈eps⁻¹⌉₊ + 2 ≤ m → ζ ≤ ε₀ →
      (∀ x : StaticCap.standardCapWindow D, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        w.windowMetric.inner x v v ≤ (3/2 : ℝ) * DifferentialGeometry.Geometry.Neck.metric.inner x.val v v) →
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (J : StaticCap.standardCapWindow D → (H.stage first).Carrier),
      IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J →
      ∀ (q q₀ a₀ : ℝ), 0 < q → 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (J x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x z)) →
      (∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ C₀ * q) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      q * (s - H.time first) ≤ η →
      ∀ (z : StaticCap.standardCapWindow D) (x : G.terminalRegularOpen)
        (A : Surgery.Topology.BackwardPointTrace H first last hle x.val), ‖z.val‖ < r →
        A.point first le_rfl hle = J z →
      ∀ (Q A : ℝ) (hQ : 0 < Q), Q / q ≤ A →
      ∀ {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        [TopologicalSpace H'] {Jp : ModelWithCorners ℝ F H'} [Jp.Boundaryless]
        {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold Jp ∞ N]
        [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]
        (hprod : SmoothRiemannianMetric Jp N), Module.finrank ℝ F = 2 →
      ∀ (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens G.terminalRegularOpen)
        (Φ : O ≃ₘ⟮Jp.prod 𝓘(ℝ), DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ V),
      riemannianBallOf (scaleMetric Q hQ L.metric) x (4 * Real.sqrt A * r) ⊆ V →
      ∀ δprod : ℝ, δprod ≤ 1/4 → 720 * δprod < ((7/8 : ℝ) / A) / 16 →
      (∀ y : V, ∀ n : ℕ, n ≤ 2 →
        Convergence.metricDerivNorm n (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross ((scaleMetric Q hQ L.metric).restrictOpen V) Φ)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ δprod) → False := by
  obtain ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, hgeometry⟩ :=
    exists_uniform_incoming_cap_geometry D r eps C₀ C hC₀ heps hepssmall hr hfit
  refine ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro E H0 M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA m ζ w hm hζ hupper
    H first last hle s G L hinit J hJ q q₀ a₀ hq hq₀ hq₀Q haq hzero hscalar parameters records
    hfixed hlower hδ hderiv hfinal htime z x Atrace hz hanchor Q Aratio hQ hratio
    F H' _ _ _ _ Jp _ N _ _ _ _ _ _ hprod hdim O V Φ hcapture δprod hδprod hδsmall hproduct
  obtain ⟨Ξ, _, _, p, tip, _, _, nk, K, hx, _, _, hfront, hsc, hball⟩ :=
    hgeometry w hm hζ hupper H first last hle s G L hinit J hJ q q₀ a₀ hq hq₀ hq₀Q haq
      hzero hscalar parameters records hfixed hlower hδ hderiv hfinal htime z x Atrace hz hanchor
  apply nk.not_mem_interior_of_frontier_in_scaled_product_chart L.metric hq hQ
    (by norm_num : (0 : ℝ) ≤ 7/8) hratio hepssmall
    (s := 0) ⟨neg_lt_zero.mpr (inv_pos.mpr heps), inv_pos.mpr heps⟩ K.compact hfront
    (by linarith [(abs_lt.mp hsc).1] : (7/8:ℝ) ≤ metricScalarAt (scaleMetric q hq L.metric)
      (H.backwardSurvivorIncomingMap first last hle G (Ξ p))) hball hprod hdim O V Φ
      (by convert hcapture using 2; ring) hδprod hδsmall (fun y _ n hn => hproduct y n hn) hx

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end

section
noncomputable section
open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

private theorem exists_uniform_incoming_cap_window_flow_with_uniform_curvature_derivative_bounds
    (N : ℕ) (D r eps C₀ : ℝ) (hC₀ : 0 < C₀)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ C : ℝ≥0,
      ∃ η ε₀ δ₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ζ),
      max ⌈eps⁻¹⌉₊ N + 2 ≤ m → ζ ≤ ε₀ →
      (∀ x : StaticCap.standardCapWindow D, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        w.windowMetric.inner x v v ≤ (3/2 : ℝ) * DifferentialGeometry.Geometry.Neck.metric.inner x.val v v) →
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (J : StaticCap.standardCapWindow D → (H.stage first).Carrier),
      IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J →
      ∀ (q q₀ a₀ : ℝ) (hq : 0 < q), 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (J x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x z)) →
      (∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ C₀ * q) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      q * (s - H.time first) ≤ η →
      ∀ (z : StaticCap.standardCapWindow D) (x : G.terminalRegularOpen)
        (A : Surgery.Topology.BackwardPointTrace H first last hle x.val),
        A.point first le_rfl hle = J z →
      ∃ Ξ : StaticCap.standardCapWindow D → H.backwardSurvivorIncomingDomain first last hle G,
        IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ ∧
        (∀ y, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ y).val = J y) ∧
        H.backwardSurvivorIncomingMap first last hle G (Ξ z) = x ∧
        ∃ (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
          (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (H.backwardSurvivorIncomingDomain first last hle G))
          (S : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D)),
          (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
            ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
              gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
                (H.backwardSurvivorIncomingDomain first last hle G)) ∧
          (∀ t ∈ Icc (H.time last) s,
            gflow t = H.backwardSurvivorIncomingMetric first last hle G L t) ∧
          IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 (q * (s - H.time first))
              (by have ht := (H.time_strictMono.monotone hle).trans_lt G.lt; positivity)) ∧ S.metric 0 = w.windowMetric ∧
          (∀ t, S.metric t = localPullMetric
            (scaleMetric q hq (gflow (H.time first + t / q))) Ξ hΞ) ∧
          (∀ (y : StaticCap.standardCapWindow D) (j k : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
            ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ) ∞
              (fun z : ℝ × StaticCap.standardCapWindow D => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
                (S.metric z.1) y z.2 j k)
              (Icc 0 (q * (s - H.time first)) ×ˢ
                (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) y).baseSet)) ∧
          (∀ j ≤ N, ∀ t ∈ Icc 0 (q * (s - H.time first)),
            ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ r → curvDerivNormSq j (S.metric t) y ≤ B) ∧
          (∀ y (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y),
            (S.metric (q * (s - H.time first))).inner y v z =
              (scaleMetric q hq L.metric).inner
                (H.backwardSurvivorIncomingMap first last hle G (Ξ y))
                (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v)
                (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y z)) ∧
        (∀ y : StaticCap.standardCapWindow D, ‖y.val‖ < D → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          (1/4:ℝ)*DifferentialGeometry.Geometry.Neck.metric.inner y.val v v ≤
            (scaleMetric q hq L.metric).inner (H.backwardSurvivorIncomingMap first last hle G (Ξ y))
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v) ∧
          (scaleMetric q hq L.metric).inner (H.backwardSurvivorIncomingMap first last hle G (Ξ y))
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v) ≤
            4*DifferentialGeometry.Geometry.Neck.metric.inner y.val v v) ∧
        ∀ j ≤ N, ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ r →
          curvDerivNormSq j L.metric (H.backwardSurvivorIncomingMap first last hle G (Ξ y)) ≤
            q^(j+2)*B := by
  let K₀ := (2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4))) ^ 2
  have hrpos : 0 < r := by
    linarith only [hr, DifferentialGeometry.Geometry.Neck.transitionEnd_pos, inv_pos.mpr heps]
  have hfit32 : 32 * r < D := by
    linarith only [hfit, hrpos, inv_pos.mpr heps]
  have hradius : 32 * r / 32 = r := by ring
  obtain ⟨B,hB,hjets⟩ :=
    Surgery.StandardCap.exists_uniform_window_flow_curvature_derivative_bound_of_local_curvature_bounded_horizon
      N (32*r) 1 K₀ (by positivity)
  refine ⟨B, hB, ?_⟩
  intro C
  obtain ⟨η₁,ε₀,δ₀,hη₁,hε₀,hεhalf,hδ₀,hsurvive⟩ :=
    exists_uniform_incoming_cap_window_survival_time D r eps C₀ C hC₀ heps hepssmall hr hfit
  obtain ⟨τ,hτ,hmetricBound⟩ :=
    Surgery.StandardCap.exists_uniform_window_flow_inner_bounds_of_local_curvature K₀
  let η := min η₁ (min τ (min 1 (2*C*C₀+1)⁻¹))
  refine ⟨η,ε₀,δ₀,lt_min hη₁ (lt_min hτ (lt_min (by norm_num) (by positivity))),hε₀,hεhalf,hδ₀,?_⟩
  intro E H0 M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA m ζ w hm hζ hupper
    H first last hle s G L hinit J hJ q q₀ a₀ hq hq₀ hq₀Q haq hzero hscalar parameters records
    hfixed hlower hδ hderiv hfinal htime z x Atrace hanchor
  obtain ⟨Ξ, hΞs, hbirth⟩ := hsurvive w (by omega) (hζ) hupper
    H first last hle s G hinit J hJ q q₀ a₀ hq hq₀ hq₀Q haq hzero hscalar parameters records
    hfixed hlower hδ hderiv hfinal (htime.trans (min_le_left _ _)) z x.val Atrace hanchor
  have hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ := fun y =>
    DifferentialGeometry.Geometry.isLocalDiffeomorphAt_of_isImmersionAt_of_finrank_eq rfl
      (hΞs.isImmersion.isImmersionAt y)
  let θ := q * (s - H.time first)
  have hθ : 0 < θ := mul_pos hq (sub_pos.mpr ((H.time_strictMono.monotone hle).trans_lt G.lt))
  have hθτ : θ ≤ τ := htime.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθone : θ ≤ 1 := htime.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htime2 : 2 * C * C₀ * θ ≤ 1 := by
    have hh := htime.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hden : 0 < 2 * (C : ℝ) * C₀ + 1 := by positivity
    have hm := (le_div_iff₀ hden).mp (show θ ≤ 1 / (2 * (C : ℝ) * C₀ + 1) from
      by simpa only [one_div] using hh)
    nlinarith only [hm, hθ.le]
  obtain ⟨gflow, hslabs, hlast, S, hS, hSzero, hmetric, hgram, hRm⟩ :=
    exists_normalized_backwardSurvivorIncoming_chart_solution_curvature_bound G L hinit Ξ hΞ J hbirth
      hq₀ hq hq₀Q w.windowMetric hzero haq
      (fun y j hf hl => hderiv j hf hl _) (fun y => hfinal _) hscalar records hfixed hlower htime2
  let Φ := H.backwardSurvivorIncomingMap first last hle G ∘ Ξ
  have hΦ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ :=
    isLocalDiffeomorph_comp (H.backwardSurvivorIncomingMap_isLocalDiffeomorph first last hle G) hΞ
  let h := scaleMetric q hq L.metric
  have hclock : H.time first + θ / q = s := by
    dsimp only [θ]
    rw [mul_div_cancel_left₀ _ hq.ne']
    ring
  have hmet : ∀ y (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y), (S.metric θ).inner y v w =
      h.inner (Φ y) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Φ y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Φ y w) := by
    intro y v w
    rw [hmetric θ, hclock, hlast s ⟨G.lt.le, le_rfl⟩,
      H.backwardSurvivorIncomingMetric_terminal]
    rw [localPullMetric_inner, scaleMetric_inner, localPullMetric_inner]
    dsimp only [h]
    rw [scaleMetric_inner]
    dsimp only [Φ]
    rw [mfderiv_comp y
      ((H.backwardSurvivorIncomingMap_isLocalDiffeomorph first last hle G).contMDiff.mdifferentiableAt (by simp))
      (hΞ.contMDiff.mdifferentiableAt (by simp))]
    rfl
  have hcurv : ∀ t ∈ Icc 0 θ, ∀ y : StaticCap.standardCapWindow D,
      nablaKRm04NormSqIntrinsic S 0 t y ≤ K₀ := by
    intro t ht y
    simpa only [nablaKRm04NormSqIntrinsic, Family.nablaKRm04Field_zero, Nat.add_zero] using hRm t ht y
  have hmjets : N + 2 ≤ m :=
    (Nat.add_le_add_right (le_max_right ⌈eps⁻¹⌉₊ N) 2).trans hm
  have hjetsS := hjets w (hζ.trans hεhalf) hmjets hfit32
    _ θ hθ hθone (fun _ ht => ht) (fun _ ht => ht) S hS hSzero hgram
    (fun t ht y _ => hcurv t ht y)
  have hpoint : Φ z = x :=
    H.backwardSurvivorIncomingMap_eq_of_initial_point_eq first last hle G J Ξ hbirth x Atrace z hanchor.symm
  have hmetricControl := hmetricBound w (hζ.trans hεhalf) _ θ hθτ
    (fun _ ht => ht) (fun _ ht => ht) S hS hSzero
    (fun t ht y _ => hcurv t ht y)
    θ ⟨hθ.le,le_rfl⟩
  have halljets : ∀ j ≤ N, ∀ t ∈ Icc 0 θ,
      ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ r → curvDerivNormSq j (S.metric t) y ≤ B := by
    intro j hj t ht y hy
    rw [DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.curvNormSq_eq]
    apply hjetsS j hj t ht y
    rw [hradius]
    exact hy
  refine ⟨Ξ, hΞs, hbirth, hpoint, hΞ, gflow, S, hslabs, hlast, hS, hSzero,
    hmetric, hgram, halljets, hmet, ?_, ?_⟩
  · intro y hy v
    have hb := hmetricControl y hy v
    rwa [hmet y v v] at hb
  intro j hj y hy
  have hnorm : curvDerivNormSq j (S.metric θ) y ≤ B :=
    halljets j hj θ ⟨hθ.le, le_rfl⟩ y hy
  apply curvDerivNormSq_le_of_scaled_local_isometry
    (S.metric θ) L.metric Φ hΦ hq ?_ rfl hnorm
  intro a v w
  simpa only [h,scaleMetric_inner] using hmet a v w

private theorem exists_uniform_incoming_cap_window_flow_with_curvature_derivative_bounds_of_radius_lower_bound
    (C₀ : ℝ) (C : ℝ≥0) (hC₀ : 0 < C₀) :
    ∃ η ε₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      ∀ (N : ℕ) (D r : ℝ), 65 ≤ D → 0 < r → 32 * r < D →
      ∃ δ₀ B : ℝ, 1 ≤ B ∧ 0 < δ₀ ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ζ),
      max 2 N + 2 ≤ m → ζ ≤ ε₀ →
      (∀ x : StaticCap.standardCapWindow D, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        w.windowMetric.inner x v v ≤ (3/2 : ℝ) * DifferentialGeometry.Geometry.Neck.metric.inner x.val v v) →
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (J : StaticCap.standardCapWindow D → (H.stage first).Carrier),
      IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J →
      ∀ (q q₀ a₀ : ℝ) (hq : 0 < q), 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (J x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x z)) →
      (∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ C₀ * q) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      q * (s - H.time first) ≤ η →
      ∀ (z : StaticCap.standardCapWindow D) (x : G.terminalRegularOpen)
        (A : Surgery.Topology.BackwardPointTrace H first last hle x.val),
        A.point first le_rfl hle = J z →
      ∃ Ξ : StaticCap.standardCapWindow D → H.backwardSurvivorIncomingDomain first last hle G,
        IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ ∧
        (∀ y, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ y).val = J y) ∧
        H.backwardSurvivorIncomingMap first last hle G (Ξ z) = x ∧
        ∃ (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
          (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (H.backwardSurvivorIncomingDomain first last hle G))
          (S : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D)),
          (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
            ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
              gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
                (H.backwardSurvivorIncomingDomain first last hle G)) ∧
          (∀ t ∈ Icc (H.time last) s,
            gflow t = H.backwardSurvivorIncomingMetric first last hle G L t) ∧
          IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 (q * (s - H.time first))
              (by have ht := (H.time_strictMono.monotone hle).trans_lt G.lt; positivity)) ∧ S.metric 0 = w.windowMetric ∧
          (∀ t, S.metric t = localPullMetric
            (scaleMetric q hq (gflow (H.time first + t / q))) Ξ hΞ) ∧
          (∀ (y : StaticCap.standardCapWindow D) (j k : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
            ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ) ∞
              (fun z : ℝ × StaticCap.standardCapWindow D => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
                (S.metric z.1) y z.2 j k)
              (Icc 0 (q * (s - H.time first)) ×ˢ
                (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) y).baseSet)) ∧
          (∀ j ≤ N, ∀ t ∈ Icc 0 (q * (s - H.time first)),
            ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ r → curvDerivNormSq j (S.metric t) y ≤ B) ∧
          (∀ y (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y),
            (S.metric (q * (s - H.time first))).inner y v z =
              (scaleMetric q hq L.metric).inner
                (H.backwardSurvivorIncomingMap first last hle G (Ξ y))
                (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v)
                (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y z)) ∧
        (∀ y : StaticCap.standardCapWindow D, ‖y.val‖ < D → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          (1/4:ℝ)*DifferentialGeometry.Geometry.Neck.metric.inner y.val v v ≤
            (scaleMetric q hq L.metric).inner (H.backwardSurvivorIncomingMap first last hle G (Ξ y))
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v) ∧
          (scaleMetric q hq L.metric).inner (H.backwardSurvivorIncomingMap first last hle G (Ξ y))
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v) ≤
            4*DifferentialGeometry.Geometry.Neck.metric.inner y.val v v) ∧
        ∀ j ≤ N, ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ r →
          curvDerivNormSq j L.metric (H.backwardSurvivorIncomingMap first last hle G (Ξ y)) ≤
            q^(j+2)*B := by
  let K₀ := (2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4))) ^ 2
  obtain ⟨η₁, ε₀, hη₁, hε₀, hεhalf, hsurvive⟩ :=
    exists_uniform_incoming_cap_window_survival_time_of_radius_lower_bound C₀ C hC₀
  obtain ⟨τ, hτ, hmetricBound⟩ :=
    Surgery.StandardCap.exists_uniform_window_flow_inner_bounds_of_local_curvature K₀
  let η := min η₁ (min τ (min 1 (2 * C * C₀ + 1)⁻¹))
  refine ⟨η, ε₀, lt_min hη₁ (lt_min hτ (lt_min (by norm_num) (by positivity))), hε₀, hεhalf, ?_⟩
  intro N D r hD hrpos hfit
  obtain ⟨δ₀, hδ₀, hsurvive⟩ := hsurvive D hD
  obtain ⟨B, hB, hjets⟩ :=
    Surgery.StandardCap.exists_uniform_window_flow_curvature_derivative_bound_of_local_curvature_bounded_horizon
      N (32 * r) 1 K₀ (by positivity)
  refine ⟨δ₀, B, hB, hδ₀, ?_⟩
  intro E H0 M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA m ζ w hm hζ hupper
    H first last hle s G L hinit J hJ q q₀ a₀ hq hq₀ hq₀Q haq hzero hscalar parameters records
    hfixed hlower hδ hderiv hfinal htime z x Atrace hanchor
  obtain ⟨Ξ, hΞs, hbirth⟩ := hsurvive w (by omega) (hζ) hupper
    H first last hle s G hinit J hJ q q₀ a₀ hq hq₀ hq₀Q haq hzero hscalar parameters records
    hfixed hlower hδ hderiv hfinal (htime.trans (min_le_left _ _)) z x.val Atrace hanchor
  have hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ := fun y =>
    DifferentialGeometry.Geometry.isLocalDiffeomorphAt_of_isImmersionAt_of_finrank_eq rfl
      (hΞs.isImmersion.isImmersionAt y)
  let θ := q * (s - H.time first)
  have hθ : 0 < θ := mul_pos hq (sub_pos.mpr ((H.time_strictMono.monotone hle).trans_lt G.lt))
  have hθτ : θ ≤ τ := htime.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθone : θ ≤ 1 := htime.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htime2 : 2 * C * C₀ * θ ≤ 1 := by
    have hh := htime.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hden : 0 < 2 * (C : ℝ) * C₀ + 1 := by positivity
    have hm := (le_div_iff₀ hden).mp (show θ ≤ 1 / (2 * (C : ℝ) * C₀ + 1) from
      by simpa only [one_div] using hh)
    nlinarith
  obtain ⟨gflow, hslabs, hlast, S, hS, hSzero, hmetric, hgram, hRm⟩ :=
    exists_normalized_backwardSurvivorIncoming_chart_solution_curvature_bound G L hinit Ξ hΞ J hbirth
      hq₀ hq hq₀Q w.windowMetric hzero haq
      (fun y j hf hl => hderiv j hf hl _) (fun y => hfinal _) hscalar records hfixed hlower htime2
  let Φ := H.backwardSurvivorIncomingMap first last hle G ∘ Ξ
  have hΦ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ :=
    isLocalDiffeomorph_comp (H.backwardSurvivorIncomingMap_isLocalDiffeomorph first last hle G) hΞ
  let h := scaleMetric q hq L.metric
  have hmet : ∀ y (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y), (S.metric θ).inner y v w =
      h.inner (Φ y) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Φ y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Φ y w) := by
    intro y v w
    rw [hmetric]
    have hclock : H.time first + θ / q = s := by dsimp only [θ]; field_simp; ring
    rw [hclock, hlast s ⟨G.lt.le, le_rfl⟩, H.backwardSurvivorIncomingMetric_terminal]
    rw [localPullMetric_inner, scaleMetric_inner, localPullMetric_inner]
    dsimp only [h]
    rw [scaleMetric_inner]
    dsimp only [Φ]
    rw [mfderiv_comp y
      ((H.backwardSurvivorIncomingMap_isLocalDiffeomorph first last hle G).contMDiff.mdifferentiableAt (by simp))
      (hΞ.contMDiff.mdifferentiableAt (by simp))]
    rfl
  have hcurv : ∀ t ∈ Icc 0 θ, ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ 32*r →
      nablaKRm04NormSqIntrinsic S 0 t y ≤ K₀ := by
    intro t ht y _
    simpa only [nablaKRm04NormSqIntrinsic, Family.nablaKRm04Field_zero, Nat.add_zero] using hRm t ht y
  have hjetsS := hjets w (hζ.trans hεhalf) (by omega) hfit
    _ θ hθ hθone (fun _ ht => ht) (fun _ ht => ht) S hS hSzero hgram hcurv
  have hpoint : Φ z = x :=
    H.backwardSurvivorIncomingMap_eq_of_initial_point_eq first last hle G J Ξ hbirth x Atrace z hanchor.symm
  have hmetricControl := hmetricBound w (hζ.trans hεhalf) _ θ hθτ
    (fun _ ht => ht) (fun _ ht => ht) S hS hSzero
    (fun t ht y _ => by
      simpa only [nablaKRm04NormSqIntrinsic,Family.nablaKRm04Field_zero,Nat.add_zero] using hRm t ht y)
    θ ⟨hθ.le,le_rfl⟩
  have halljets : ∀ j ≤ N, ∀ t ∈ Icc 0 θ,
      ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ r → curvDerivNormSq j (S.metric t) y ≤ B := by
    intro j hj t ht y hy
    rw [DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.curvNormSq_eq]
    apply hjetsS j hj t ht y
    have he : 32*r/32=r := by ring
    rw [he]
    exact hy
  refine ⟨Ξ, hΞs, hbirth, hpoint, hΞ, gflow, S, hslabs, hlast, hS, hSzero,
    hmetric, hgram, halljets, hmet, ?_, ?_⟩
  · intro y hy v
    have hb := hmetricControl y hy v
    rwa [hmet] at hb
  intro j hj y hy
  have hnorm : curvDerivNormSq j (S.metric θ) y ≤ B := by
    rw [DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.curvNormSq_eq]
    apply hjetsS j hj θ ⟨hθ.le,le_rfl⟩ y
    have he : 32*r/32=r := by ring
    rw [he]
    exact hy
  apply curvDerivNormSq_le_of_scaled_local_isometry
    (S.metric θ) L.metric Φ hΦ hq ?_ rfl hnorm
  intro a v w
  simpa only [h,scaleMetric_inner] using hmet a v w

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end

section
noncomputable section
open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u uE uH uM
theorem exists_uniform_prepared_incoming_cap_geometry
    (D r eps : ℝ) (C : ℝ≥0)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ (
      ∀ {E : Type uE} {H : Type uH} {M : Type uM} {N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold Background.ThreeModel ∞ N]
        [T2Space N]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ}
        {m : ℕ} {ε : ℝ} (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ε),
        ε ≤ 1 / 2 → 2 ≤ m →
        ∀ (h : SmoothRiemannianMetric Background.ThreeModel N) (J : StaticCap.standardCapWindow D → N),
        IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ J →
        ∀ q : ℝ, 0 < q →
        (∀ x v z, w.windowMetric.inner x v z =
          q * h.inner (J x) (mfderiv Background.ThreeModel Background.ThreeModel J x v)
            (mfderiv Background.ThreeModel Background.ThreeModel J x z)) →
        ∀ x : StaticCap.standardCapWindow D, ‖x.val‖ < D →
          |metricScalarAt h (J x)| ≤ C₀ * q) ∧
    ∃ η ε₀ δ₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {E : Type uE} {H : Type uH} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {Dbig : ℝ} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA Dbig m ζ)
        (hmargin : D + 1 ≤ Dbig),
      ⌈eps⁻¹⌉₊ + 2 ≤ m → ζ ≤ ε₀ →
      let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow Dbig := TopologicalSpace.Opens.inclusion
        (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow Dbig from by
          intro x hx
          change ‖x‖ < Dbig + 1
          change ‖x‖ < D + 1 at hx
          linarith only [hx, hmargin]);
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (Jbig : StaticCap.standardCapWindow Dbig → (H.stage first).Carrier),
      IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ Jbig →
      let J := Jbig ∘ inc;
      ∀ (q q₀ a₀ : ℝ) (hq : 0 < q), 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (Jbig x) (mfderiv Background.ThreeModel Background.ThreeModel Jbig x v)
          (mfderiv Background.ThreeModel Background.ThreeModel Jbig x z)) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      q * (s - H.time first) ≤ η →
      ∀ (z : StaticCap.standardCapWindow D) (x : G.terminalRegularOpen)
        (A : Surgery.Topology.BackwardPointTrace H first last hle x.val), ‖z.val‖ < r →
        A.point first le_rfl hle = J z →
      ∃ (Ξ : StaticCap.standardCapWindow D → H.backwardSurvivorIncomingDomain first last hle G),
        IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ Ξ ∧
        (∀ y, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ y).val = J y) ∧
        ∃ (p tip : StaticCap.standardCapWindow D), p.val = r • (spherePoint : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∧ tip.val = 0 ∧
          ∃ (nk : SpatialNeck (scaleMetric q hq L.metric) eps
              (H.backwardSurvivorIncomingMap first last hle G (Ξ p)))
            (K : CompactDomain G.terminalRegularOpen),
            x ∈ interior K.carrier ∧ Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
            K.carrier = (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) ''
              {y : StaticCap.standardCapWindow D | ‖y.val‖ ≤ r} ∧
            frontier K.carrier = range (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (y, 0)) ∧
            |metricScalarAt (scaleMetric q hq L.metric)
              (H.backwardSurvivorIncomingMap first last hle G (Ξ p)) - 1| < 1/8 ∧
            K.carrier ⊆ riemannianBallOf (scaleMetric q hq L.metric)
              (H.backwardSurvivorIncomingMap first last hle G (Ξ tip)) (2*r) := by
  obtain ⟨C₀,hC₀,hbound⟩ :=
    Surgery.StandardCap.exists_uniform_window_image_scalar_bound_of_scaled_pullback
  refine ⟨C₀,hC₀,hbound,?_⟩
  obtain ⟨η,ε₀,δ₀,hη,hε₀,hεhalf,hδ₀,hgeometry⟩ :=
    exists_uniform_incoming_cap_geometry D r eps C₀ C hC₀ heps hepssmall hr hfit
  refine ⟨η,ε₀,δ₀,hη,hε₀,hεhalf,hδ₀,?_⟩
  intro E H0 M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA Dbig m ζ w hmargin hm hζ
    inc H first last hle s G L hinit Jbig hJbig J q q₀ a₀ hq hq₀ hq₀Q haq hzero
    parameters records hfixed hlower hδ hderiv hfinal htime z x Atrace hz hanchor
  have hD : 0 < D := by
    have hi := inv_pos.mpr heps
    have ht := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    linarith
  have hDD : D ≤ Dbig := by linarith only [hmargin]
  obtain ⟨wsmall,hwsmall⟩ : ∃ ws : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ζ,
      ws = w.restrictWindow hD hDD := ⟨_,rfl⟩
  obtain ⟨hJ,hupperRaw,hmetricRaw,hscalar⟩ := prepared_window_restriction_bounds
    (E := E) (H := H0) (M := M) (N := (H.stage first).Carrier) (I := I)
    (g := g) (x₀ := x₀) (δ := δ) (k := k) (d := d) (A := A) (hA := hA) (m := m) (ζ := ζ)
    hD hmargin w
    (hζ.trans hεhalf) (H.initialMetric first) Jbig hJbig hzero
    (fun x hx => (le_abs_self _).trans (hbound (E := E) (H := H0) (M := M) (N := (H.stage first).Carrier) (I := I)
      (g := g) (x₀ := x₀) (δ := δ) (k := k) (d := d) (A := A) (hA := hA) (D := Dbig)
      (m := m) (ε := ζ) w (hζ.trans hεhalf) (by omega)
      (H.initialMetric first) Jbig hJbig q hq hzero x hx))
  have hupper : ∀ x : StaticCap.standardCapWindow D, ∀ v : TangentSpace Background.ThreeModel x,
      wsmall.windowMetric.inner x v v ≤ (3/2:ℝ)*DifferentialGeometry.Geometry.Neck.metric.inner x.val v v := by
    rw [hwsmall]
    exact hupperRaw
  have hmetric : ∀ x (v t : TangentSpace Background.ThreeModel x), wsmall.windowMetric.inner x v t =
      q*(H.initialMetric first).inner (J x)
        (mfderiv Background.ThreeModel Background.ThreeModel J x v) (mfderiv Background.ThreeModel Background.ThreeModel J x t) := by
    rw [hwsmall]
    exact hmetricRaw
  exact hgeometry (E := E) (H := H0) (M := M) (I := I)
    (g := g) (x₀ := x₀) (δ := δ) (k := k) (d := d) (A := A) (hA := hA)
    (m := m) (ζ := ζ) wsmall hm hζ hupper H first last hle s G L hinit J hJ
    q q₀ a₀ hq hq₀ hq₀Q haq hmetric hscalar parameters records hfixed hlower hδ hderiv hfinal
    htime z x Atrace hz hanchor

theorem exists_uniform_prepared_incoming_cap_product_exclusion
    (D r eps : ℝ) (C : ℝ≥0)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ (
      ∀ {E : Type uE} {H : Type uH} {M : Type uM} {N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold Background.ThreeModel ∞ N]
        [T2Space N]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ}
        {m : ℕ} {ε : ℝ} (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ε),
        ε ≤ 1 / 2 → 2 ≤ m →
        ∀ (h : SmoothRiemannianMetric Background.ThreeModel N) (J : StaticCap.standardCapWindow D → N),
        IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ J →
        ∀ q : ℝ, 0 < q →
        (∀ x v z, w.windowMetric.inner x v z =
          q * h.inner (J x) (mfderiv Background.ThreeModel Background.ThreeModel J x v)
            (mfderiv Background.ThreeModel Background.ThreeModel J x z)) →
        ∀ x : StaticCap.standardCapWindow D, ‖x.val‖ < D →
          |metricScalarAt h (J x)| ≤ C₀ * q) ∧
    ∃ η ε₀ δ₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {E : Type uE} {H : Type uH} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {Dbig : ℝ} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA Dbig m ζ)
        (hmargin : D + 1 ≤ Dbig),
      ⌈eps⁻¹⌉₊ + 2 ≤ m → ζ ≤ ε₀ →
      let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow Dbig := TopologicalSpace.Opens.inclusion
        (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow Dbig from by
          intro x hx
          change ‖x‖ < Dbig + 1
          change ‖x‖ < D + 1 at hx
          linarith only [hx, hmargin]);
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (Jbig : StaticCap.standardCapWindow Dbig → (H.stage first).Carrier),
      IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ Jbig →
      let J := Jbig ∘ inc;
      ∀ (q q₀ a₀ : ℝ), 0 < q → 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (Jbig x) (mfderiv Background.ThreeModel Background.ThreeModel Jbig x v)
          (mfderiv Background.ThreeModel Background.ThreeModel Jbig x z)) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      q * (s - H.time first) ≤ η →
      ∀ (z : StaticCap.standardCapWindow D) (x : G.terminalRegularOpen)
        (A : Surgery.Topology.BackwardPointTrace H first last hle x.val), ‖z.val‖ < r →
        A.point first le_rfl hle = J z →
      ∀ (Q A : ℝ) (hQ : 0 < Q), Q / q ≤ A →
      ∀ {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        [TopologicalSpace H'] {Jp : ModelWithCorners ℝ F H'} [Jp.Boundaryless]
        {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold Jp ∞ N]
        [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]
        (hprod : SmoothRiemannianMetric Jp N), Module.finrank ℝ F = 2 →
      ∀ (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens G.terminalRegularOpen)
        (Φ : O ≃ₘ⟮Jp.prod 𝓘(ℝ), DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ V),
      riemannianBallOf (scaleMetric Q hQ L.metric) x (4 * Real.sqrt A * r) ⊆ V →
      ∀ δprod : ℝ, δprod ≤ 1/4 → 720 * δprod < ((7/8 : ℝ) / A) / 16 →
      (∀ y : V, ∀ n : ℕ, n ≤ 2 →
        Convergence.metricDerivNorm n (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross ((scaleMetric Q hQ L.metric).restrictOpen V) Φ)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O)
          ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ δprod) → False := by
  obtain ⟨C₀,hC₀,hbound⟩ :=
    Surgery.StandardCap.exists_uniform_window_image_scalar_bound_of_scaled_pullback
  refine ⟨C₀,hC₀,hbound,?_⟩
  obtain ⟨η,ε₀,δ₀,hη,hε₀,hεhalf,hδ₀,hexclude⟩ :=
    exists_uniform_incoming_cap_product_exclusion D r eps C₀ C hC₀ heps hepssmall hr hfit
  refine ⟨η,ε₀,δ₀,hη,hε₀,hεhalf,hδ₀,?_⟩
  intro E H0 M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA Dbig m ζ w hmargin hm hζ
    inc H first last hle s G L hinit Jbig hJbig J q q₀ a₀ hq hq₀ hq₀Q haq hzero
    parameters records hfixed hlower hδ hderiv hfinal htime z x Atrace hz hanchor
  have hD : 0 < D := by
    have hi := inv_pos.mpr heps
    have ht := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    linarith
  have hDD : D ≤ Dbig := by linarith only [hmargin]
  obtain ⟨wsmall,hwsmall⟩ : ∃ ws : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ζ,
      ws = w.restrictWindow hD hDD := ⟨_,rfl⟩
  obtain ⟨hJ,hupperRaw,hmetricRaw,hscalar⟩ := prepared_window_restriction_bounds
    (E := E) (H := H0) (M := M) (N := (H.stage first).Carrier) (I := I)
    (g := g) (x₀ := x₀) (δ := δ) (k := k) (d := d) (A := A) (hA := hA) (m := m) (ζ := ζ)
    hD hmargin w
    (hζ.trans hεhalf) (H.initialMetric first) Jbig hJbig hzero
    (fun x hx => (le_abs_self _).trans (hbound (E := E) (H := H0) (M := M) (N := (H.stage first).Carrier) (I := I)
      (g := g) (x₀ := x₀) (δ := δ) (k := k) (d := d) (A := A) (hA := hA) (D := Dbig)
      (m := m) (ε := ζ) w (hζ.trans hεhalf) (by omega)
      (H.initialMetric first) Jbig hJbig q hq hzero x hx))
  have hupper : ∀ x : StaticCap.standardCapWindow D, ∀ v : TangentSpace Background.ThreeModel x,
      wsmall.windowMetric.inner x v v ≤ (3/2:ℝ)*DifferentialGeometry.Geometry.Neck.metric.inner x.val v v := by
    rw [hwsmall]
    exact hupperRaw
  have hmetric : ∀ x (v t : TangentSpace Background.ThreeModel x), wsmall.windowMetric.inner x v t =
      q*(H.initialMetric first).inner (J x)
        (mfderiv Background.ThreeModel Background.ThreeModel J x v) (mfderiv Background.ThreeModel Background.ThreeModel J x t) := by
    rw [hwsmall]
    exact hmetricRaw
  exact hexclude (E := E) (H := H0) (M := M) (I := I)
    (g := g) (x₀ := x₀) (δ := δ) (k := k) (d := d) (A := A) (hA := hA)
    (m := m) (ζ := ζ) wsmall hm hζ hupper H first last hle s G L hinit J hJ
    q q₀ a₀ hq hq₀ hq₀Q haq hmetric hscalar parameters records hfixed hlower hδ hderiv hfinal
    htime z x Atrace hz hanchor

theorem exists_uniform_prepared_incoming_cap_window_flow_with_uniform_curvature_derivative_bounds
    (N : ℕ) (D r eps : ℝ)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ (
      ∀ {E : Type uE} {H : Type uH} {M : Type uM} {N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold Background.ThreeModel ∞ N]
        [T2Space N]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ}
        {m : ℕ} {ε : ℝ} (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ε),
        ε ≤ 1 / 2 → 2 ≤ m →
        ∀ (h : SmoothRiemannianMetric Background.ThreeModel N) (J : StaticCap.standardCapWindow D → N),
        IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ J →
        ∀ q : ℝ, 0 < q →
        (∀ x v z, w.windowMetric.inner x v z =
          q * h.inner (J x) (mfderiv Background.ThreeModel Background.ThreeModel J x v)
            (mfderiv Background.ThreeModel Background.ThreeModel J x z)) →
        ∀ x : StaticCap.standardCapWindow D, ‖x.val‖ < D →
          |metricScalarAt h (J x)| ≤ C₀ * q) ∧
    ∃ B : ℝ, 1 ≤ B ∧ ∀ C : ℝ≥0,
      ∃ η ε₀ δ₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {E : Type uE} {H : Type uH} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {Dbig : ℝ} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA Dbig m ζ)
        (hmargin : D + 1 ≤ Dbig),
      max ⌈eps⁻¹⌉₊ N + 2 ≤ m → ζ ≤ ε₀ →
      let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow Dbig := TopologicalSpace.Opens.inclusion
        (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow Dbig from by
          intro x hx
          change ‖x‖ < Dbig + 1
          change ‖x‖ < D + 1 at hx
          linarith only [hx, hmargin]);
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (Jbig : StaticCap.standardCapWindow Dbig → (H.stage first).Carrier),
      IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ Jbig →
      let J := Jbig ∘ inc;
      ∀ (q q₀ a₀ : ℝ) (hq : 0 < q), 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (Jbig x) (mfderiv Background.ThreeModel Background.ThreeModel Jbig x v)
          (mfderiv Background.ThreeModel Background.ThreeModel Jbig x z)) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      q * (s - H.time first) ≤ η →
      ∀ (z : StaticCap.standardCapWindow D) (x : G.terminalRegularOpen)
        (A : Surgery.Topology.BackwardPointTrace H first last hle x.val),
        A.point first le_rfl hle = J z →
      ∃ Ξ : StaticCap.standardCapWindow D → H.backwardSurvivorIncomingDomain first last hle G,
        IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ Ξ ∧
        (∀ y, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ y).val = J y) ∧
        H.backwardSurvivorIncomingMap first last hle G (Ξ z) = x ∧
        ∃ (hΞ : IsLocalDiffeomorph Background.ThreeModel Background.ThreeModel ∞ Ξ)
          (gflow : ℝ → SmoothRiemannianMetric Background.ThreeModel
            (H.backwardSurvivorIncomingDomain first last hle G))
          (S : SolutionBasic.SolutionFamily (I := Background.ThreeModel) (M := StaticCap.standardCapWindow D)),
          (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
            ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
              gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
                (H.backwardSurvivorIncomingDomain first last hle G)) ∧
          (∀ t ∈ Icc (H.time last) s,
            gflow t = H.backwardSurvivorIncomingMetric first last hle G L t) ∧
          IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 (q * (s - H.time first))
              (by have ht := (H.time_strictMono.monotone hle).trans_lt G.lt; positivity)) ∧ S.metric 0 = w.windowMetric.restrictOpenOfSubset
            (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow Dbig from
              fun _ hx => hx.trans_le (add_le_add (show D ≤ Dbig by linarith) (le_refl 1))) ∧
          (∀ t, S.metric t = localPullMetric
            (scaleMetric q hq (gflow (H.time first + t / q))) Ξ hΞ) ∧
          (∀ (y : StaticCap.standardCapWindow D) (j k : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
            ContMDiffOn (𝓘(ℝ, ℝ).prod Background.ThreeModel) 𝓘(ℝ) ∞
              (fun z : ℝ × StaticCap.standardCapWindow D => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
                (S.metric z.1) y z.2 j k)
              (Icc 0 (q * (s - H.time first)) ×ˢ
                (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace Background.ThreeModel) y).baseSet)) ∧
          (∀ j ≤ N, ∀ t ∈ Icc 0 (q * (s - H.time first)),
            ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ r → curvDerivNormSq j (S.metric t) y ≤ B) ∧
          (∀ y (v z : TangentSpace Background.ThreeModel y),
            (S.metric (q * (s - H.time first))).inner y v z =
              (scaleMetric q hq L.metric).inner
                (H.backwardSurvivorIncomingMap first last hle G (Ξ y))
                (mfderiv Background.ThreeModel Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v)
                (mfderiv Background.ThreeModel Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y z)) ∧
        (∀ y : StaticCap.standardCapWindow D, ‖y.val‖ < D → ∀ v : TangentSpace Background.ThreeModel y,
          (1/4:ℝ)*DifferentialGeometry.Geometry.Neck.metric.inner y.val v v ≤
            (scaleMetric q hq L.metric).inner (H.backwardSurvivorIncomingMap first last hle G (Ξ y))
              (mfderiv Background.ThreeModel Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v)
              (mfderiv Background.ThreeModel Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v) ∧
          (scaleMetric q hq L.metric).inner (H.backwardSurvivorIncomingMap first last hle G (Ξ y))
              (mfderiv Background.ThreeModel Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v)
              (mfderiv Background.ThreeModel Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v) ≤
            4*DifferentialGeometry.Geometry.Neck.metric.inner y.val v v) ∧
        ∀ j ≤ N, ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ r →
          curvDerivNormSq j L.metric (H.backwardSurvivorIncomingMap first last hle G (Ξ y)) ≤
            q^(j+2)*B := by
  obtain ⟨C₀,hC₀,hbound⟩ :=
    Surgery.StandardCap.exists_uniform_window_image_scalar_bound_of_scaled_pullback
  refine ⟨C₀, hC₀, hbound, ?_⟩
  obtain ⟨B, hB, hflow⟩ :=
    exists_uniform_incoming_cap_window_flow_with_uniform_curvature_derivative_bounds
      N D r eps C₀ hC₀ heps hepssmall hr hfit
  refine ⟨B, hB, ?_⟩
  intro C
  obtain ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, hjets⟩ := hflow C
  refine ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro E H0 M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA Dbig m ζ w hmargin hm hζ
    inc H first last hle s G L hinit Jbig hJbig J q q₀ a₀ hq hq₀ hq₀Q haq hzero
    parameters records hfixed hlower hδ hderiv hfinal htime z x Atrace hanchor
  have hD : 0 < D := by
    have hi := inv_pos.mpr heps
    have ht := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    linarith only [hi, ht, hr, hfit]
  have hDD : D ≤ Dbig := (le_add_of_nonneg_right zero_le_one).trans hmargin
  let wsmall := w.restrictWindow hD hDD
  obtain ⟨hJ,hupper,hmetric,hscalar⟩ := prepared_window_restriction_bounds
    (E := E) (H := H0) (M := M) (N := (H.stage first).Carrier) (I := I)
    (g := g) (x₀ := x₀) (δ := δ) (k := k) (d := d) (A := A) (hA := hA) (m := m) (ζ := ζ)
    hD hmargin w
    (hζ.trans hεhalf) (H.initialMetric first) Jbig hJbig hzero
    (fun x hx => (le_abs_self _).trans (hbound (E := E) (H := H0) (M := M) (N := (H.stage first).Carrier) (I := I)
      (g := g) (x₀ := x₀) (δ := δ) (k := k) (d := d) (A := A) (hA := hA) (D := Dbig)
      (m := m) (ε := ζ) w (hζ.trans hεhalf) (by omega)
      (H.initialMetric first) Jbig hJbig q hq hzero x hx))
  have hwindowMetric : wsmall.windowMetric = w.windowMetric.restrictOpenOfSubset
      (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow Dbig from
        fun _ hx => hx.trans_le (add_le_add hDD (le_refl 1))) := by
    dsimp only [wsmall]
    rw [Surgery.StandardCap.CanonicalStaticInsertionWitness.restrictWindow_windowMetric]
  rw [← hwindowMetric]
  exact hjets (E := E) (H := H0) (M := M) (I := I)
    (g := g) (x₀ := x₀) (δ := δ) (k := k) (d := d) (A := A) (hA := hA)
    (m := m) (ζ := ζ) wsmall hm hζ hupper H first last hle s G L hinit J hJ
    q q₀ a₀ hq hq₀ hq₀Q haq hmetric hscalar parameters records hfixed hlower hδ hderiv hfinal
    htime z x Atrace hanchor

private theorem exists_uniform_prepared_incoming_cap_window_flow_with_curvature_derivative_bounds_of_radius_lower_bound
    (C : ℝ≥0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ (
      ∀ {E : Type uE} {H : Type uH} {M : Type uM} {N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold Background.ThreeModel ∞ N]
        [T2Space N]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ}
        {m : ℕ} {ε : ℝ} (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ε),
        ε ≤ 1 / 2 → 2 ≤ m →
        ∀ (h : SmoothRiemannianMetric Background.ThreeModel N) (J : StaticCap.standardCapWindow D → N),
        IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ J →
        ∀ q : ℝ, 0 < q →
        (∀ x v z, w.windowMetric.inner x v z =
          q * h.inner (J x) (mfderiv Background.ThreeModel Background.ThreeModel J x v)
            (mfderiv Background.ThreeModel Background.ThreeModel J x z)) →
        ∀ x : StaticCap.standardCapWindow D, ‖x.val‖ < D →
          |metricScalarAt h (J x)| ≤ C₀ * q) ∧
    ∃ η ε₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      ∀ (N : ℕ) (D r : ℝ), 65 ≤ D → 0 < r → 32 * r < D →
      ∃ δ₀ B : ℝ, 1 ≤ B ∧ 0 < δ₀ ∧
      ∀ {E : Type uE} {H : Type uH} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {Dbig : ℝ} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA Dbig m ζ)
        (hmargin : D + 1 ≤ Dbig),
      max 2 N + 2 ≤ m → ζ ≤ ε₀ →
      let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow Dbig := TopologicalSpace.Opens.inclusion
        (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow Dbig from by
          intro x hx
          change ‖x‖ < Dbig + 1
          change ‖x‖ < D + 1 at hx
          linarith only [hx, hmargin]);
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (Jbig : StaticCap.standardCapWindow Dbig → (H.stage first).Carrier),
      IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ Jbig →
      let J := Jbig ∘ inc;
      ∀ (q q₀ a₀ : ℝ) (hq : 0 < q), 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (Jbig x) (mfderiv Background.ThreeModel Background.ThreeModel Jbig x v)
          (mfderiv Background.ThreeModel Background.ThreeModel Jbig x z)) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      q * (s - H.time first) ≤ η →
      ∀ (z : StaticCap.standardCapWindow D) (x : G.terminalRegularOpen)
        (A : Surgery.Topology.BackwardPointTrace H first last hle x.val),
        A.point first le_rfl hle = J z →
      ∃ Ξ : StaticCap.standardCapWindow D → H.backwardSurvivorIncomingDomain first last hle G,
        IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ Ξ ∧
        (∀ y, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ y).val = J y) ∧
        H.backwardSurvivorIncomingMap first last hle G (Ξ z) = x ∧
        ∃ (hΞ : IsLocalDiffeomorph Background.ThreeModel Background.ThreeModel ∞ Ξ)
          (gflow : ℝ → SmoothRiemannianMetric Background.ThreeModel
            (H.backwardSurvivorIncomingDomain first last hle G))
          (S : SolutionBasic.SolutionFamily (I := Background.ThreeModel) (M := StaticCap.standardCapWindow D)),
          (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
            ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
              gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
                (H.backwardSurvivorIncomingDomain first last hle G)) ∧
          (∀ t ∈ Icc (H.time last) s,
            gflow t = H.backwardSurvivorIncomingMetric first last hle G L t) ∧
          IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 (q * (s - H.time first))
              (by have ht := (H.time_strictMono.monotone hle).trans_lt G.lt; positivity)) ∧ S.metric 0 = w.windowMetric.restrictOpenOfSubset
            (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow Dbig from
              fun _ hx => hx.trans_le (add_le_add (show D ≤ Dbig by linarith) (le_refl 1))) ∧
          (∀ t, S.metric t = localPullMetric
            (scaleMetric q hq (gflow (H.time first + t / q))) Ξ hΞ) ∧
          (∀ (y : StaticCap.standardCapWindow D) (j k : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
            ContMDiffOn (𝓘(ℝ, ℝ).prod Background.ThreeModel) 𝓘(ℝ) ∞
              (fun z : ℝ × StaticCap.standardCapWindow D => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
                (S.metric z.1) y z.2 j k)
              (Icc 0 (q * (s - H.time first)) ×ˢ
                (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace Background.ThreeModel) y).baseSet)) ∧
          (∀ j ≤ N, ∀ t ∈ Icc 0 (q * (s - H.time first)),
            ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ r → curvDerivNormSq j (S.metric t) y ≤ B) ∧
          (∀ y (v z : TangentSpace Background.ThreeModel y),
            (S.metric (q * (s - H.time first))).inner y v z =
              (scaleMetric q hq L.metric).inner
                (H.backwardSurvivorIncomingMap first last hle G (Ξ y))
                (mfderiv Background.ThreeModel Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v)
                (mfderiv Background.ThreeModel Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y z)) ∧
        (∀ y : StaticCap.standardCapWindow D, ‖y.val‖ < D → ∀ v : TangentSpace Background.ThreeModel y,
          (1/4:ℝ)*DifferentialGeometry.Geometry.Neck.metric.inner y.val v v ≤
            (scaleMetric q hq L.metric).inner (H.backwardSurvivorIncomingMap first last hle G (Ξ y))
              (mfderiv Background.ThreeModel Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v)
              (mfderiv Background.ThreeModel Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v) ∧
          (scaleMetric q hq L.metric).inner (H.backwardSurvivorIncomingMap first last hle G (Ξ y))
              (mfderiv Background.ThreeModel Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v)
              (mfderiv Background.ThreeModel Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v) ≤
            4*DifferentialGeometry.Geometry.Neck.metric.inner y.val v v) ∧
        ∀ j ≤ N, ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ r →
          curvDerivNormSq j L.metric (H.backwardSurvivorIncomingMap first last hle G (Ξ y)) ≤
            q^(j+2)*B := by
  obtain ⟨C₀,hC₀,hbound⟩ :=
    Surgery.StandardCap.exists_uniform_window_image_scalar_bound_of_scaled_pullback
  refine ⟨C₀,hC₀,hbound,?_⟩
  obtain ⟨η, ε₀, hη, hε₀, hεhalf, hjets⟩ :=
    exists_uniform_incoming_cap_window_flow_with_curvature_derivative_bounds_of_radius_lower_bound C₀ C hC₀
  refine ⟨η, ε₀, hη, hε₀, hεhalf, ?_⟩
  intro N D r hD65 hrpos hfit
  obtain ⟨δ₀, B, hB, hδ₀, hjets⟩ := hjets N D r hD65 hrpos hfit
  refine ⟨δ₀, B, hB, hδ₀, ?_⟩
  intro E H0 M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA Dbig m ζ w hmargin hm hζ
    inc H first last hle s G L hinit Jbig hJbig J q q₀ a₀ hq hq₀ hq₀Q haq hzero
    parameters records hfixed hlower hδ hderiv hfinal htime z x Atrace hanchor
  have hD : 0 < D := by linarith
  have hDD : D ≤ Dbig := by linarith only [hmargin]
  obtain ⟨wsmall,hwsmall⟩ : ∃ ws : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ζ,
      ws = w.restrictWindow hD hDD := ⟨_,rfl⟩
  obtain ⟨hJ,hupperRaw,hmetricRaw,hscalar⟩ := prepared_window_restriction_bounds
    (E := E) (H := H0) (M := M) (N := (H.stage first).Carrier) (I := I)
    (g := g) (x₀ := x₀) (δ := δ) (k := k) (d := d) (A := A) (hA := hA) (m := m) (ζ := ζ)
    hD hmargin w
    (hζ.trans hεhalf) (H.initialMetric first) Jbig hJbig hzero
    (fun x hx => (le_abs_self _).trans (hbound (E := E) (H := H0) (M := M) (N := (H.stage first).Carrier) (I := I)
      (g := g) (x₀ := x₀) (δ := δ) (k := k) (d := d) (A := A) (hA := hA) (D := Dbig)
      (m := m) (ε := ζ) w (hζ.trans hεhalf) (by omega)
      (H.initialMetric first) Jbig hJbig q hq hzero x hx))
  have hupper : ∀ x : StaticCap.standardCapWindow D, ∀ v : TangentSpace Background.ThreeModel x,
      wsmall.windowMetric.inner x v v ≤ (3/2:ℝ)*DifferentialGeometry.Geometry.Neck.metric.inner x.val v v := by
    rw [hwsmall]
    exact hupperRaw
  have hmetric : ∀ x (v t : TangentSpace Background.ThreeModel x), wsmall.windowMetric.inner x v t =
      q*(H.initialMetric first).inner (J x)
        (mfderiv Background.ThreeModel Background.ThreeModel J x v) (mfderiv Background.ThreeModel Background.ThreeModel J x t) := by
    rw [hwsmall]
    exact hmetricRaw
  obtain ⟨Ξ, hΞs, hbirth, hpoint, hΞ, gflow, S, hslabs, hlast, hS, hSzero,
    hmetricS, hgram, halljets, hterminal, hcontrol, hcurv⟩ := hjets (E := E) (H := H0) (M := M) (I := I)
    (g := g) (x₀ := x₀) (δ := δ) (k := k) (d := d) (A := A) (hA := hA)
    (m := m) (ζ := ζ) wsmall hm hζ hupper H first last hle s G L hinit J hJ
    q q₀ a₀ hq hq₀ hq₀Q haq hmetric hscalar parameters records hfixed hlower hδ hderiv hfinal
    htime z x Atrace hanchor
  refine ⟨Ξ, hΞs, hbirth, hpoint, hΞ, gflow, S, hslabs, hlast, hS, ?_,
    hmetricS, hgram, halljets, hterminal, hcontrol, hcurv⟩
  rw [hSzero, hwsmall, Surgery.StandardCap.CanonicalStaticInsertionWitness.restrictWindow_windowMetric]

theorem exists_uniform_prepared_incoming_cap_curvature_derivative_bound
    (N : ℕ) (D r eps : ℝ) (C : ℝ≥0)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ (
      ∀ {E : Type uE} {H : Type uH} {M : Type uM} {N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold Background.ThreeModel ∞ N]
        [T2Space N]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ}
        {m : ℕ} {ε : ℝ} (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ε),
        ε ≤ 1 / 2 → 2 ≤ m →
        ∀ (h : SmoothRiemannianMetric Background.ThreeModel N) (J : StaticCap.standardCapWindow D → N),
        IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ J →
        ∀ q : ℝ, 0 < q →
        (∀ x v z, w.windowMetric.inner x v z =
          q * h.inner (J x) (mfderiv Background.ThreeModel Background.ThreeModel J x v)
            (mfderiv Background.ThreeModel Background.ThreeModel J x z)) →
        ∀ x : StaticCap.standardCapWindow D, ‖x.val‖ < D →
          |metricScalarAt h (J x)| ≤ C₀ * q) ∧
    ∃ η ε₀ δ₀ B : ℝ, 1 ≤ B ∧ 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {E : Type uE} {H : Type uH} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {Dbig : ℝ} {m : ℕ} {ζ : ℝ}
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA Dbig m ζ)
        (hmargin : D + 1 ≤ Dbig),
      max ⌈eps⁻¹⌉₊ N + 2 ≤ m → ζ ≤ ε₀ →
      let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow Dbig := TopologicalSpace.Opens.inclusion
        (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow Dbig from by
          intro x hx
          change ‖x‖ < Dbig + 1
          change ‖x‖ < D + 1 at hx
          linarith only [hx, hmargin]);
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (Jbig : StaticCap.standardCapWindow Dbig → (H.stage first).Carrier),
      IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ Jbig →
      let J := Jbig ∘ inc;
      ∀ (q q₀ a₀ : ℝ) (hq : 0 < q), 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace Background.ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (Jbig x) (mfderiv Background.ThreeModel Background.ThreeModel Jbig x v)
          (mfderiv Background.ThreeModel Background.ThreeModel Jbig x z)) →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      q * (s - H.time first) ≤ η →
      ∀ (z : StaticCap.standardCapWindow D) (x : G.terminalRegularOpen)
        (A : Surgery.Topology.BackwardPointTrace H first last hle x.val),
        A.point first le_rfl hle = J z →
      ∃ Ξ : StaticCap.standardCapWindow D → H.backwardSurvivorIncomingDomain first last hle G,
        IsSmoothEmbedding Background.ThreeModel Background.ThreeModel ∞ Ξ ∧
        (∀ y, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ y).val = J y) ∧
        H.backwardSurvivorIncomingMap first last hle G (Ξ z) = x ∧
        (∀ y : StaticCap.standardCapWindow D, ‖y.val‖ < D → ∀ v : TangentSpace Background.ThreeModel y,
          (1/4:ℝ)*DifferentialGeometry.Geometry.Neck.metric.inner y.val v v ≤
            (scaleMetric q hq L.metric).inner (H.backwardSurvivorIncomingMap first last hle G (Ξ y))
              (mfderiv Background.ThreeModel Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v)
              (mfderiv Background.ThreeModel Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v) ∧
          (scaleMetric q hq L.metric).inner (H.backwardSurvivorIncomingMap first last hle G (Ξ y))
              (mfderiv Background.ThreeModel Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v)
              (mfderiv Background.ThreeModel Background.ThreeModel (H.backwardSurvivorIncomingMap first last hle G ∘ Ξ) y v) ≤
            4*DifferentialGeometry.Geometry.Neck.metric.inner y.val v v) ∧
        ∀ j ≤ N, ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ r →
          curvDerivNormSq j L.metric (H.backwardSurvivorIncomingMap first last hle G (Ξ y)) ≤
            q^(j+2)*B := by
  have hinv : 1000 ≤ eps⁻¹ := by
    have hh := inv_anti₀ heps hepssmall
    norm_num at hh
    exact hh
  have hD : 65 ≤ D := by linarith [DifferentialGeometry.Geometry.Neck.transitionEnd_pos]
  have hrpos : 0 < r := by linarith [DifferentialGeometry.Geometry.Neck.transitionEnd_pos]
  obtain ⟨C₀, hC₀, hscalar, η, ε₀, hη, hε₀, hεhalf, hflow⟩ :=
    exists_uniform_prepared_incoming_cap_window_flow_with_curvature_derivative_bounds_of_radius_lower_bound.{u, uE, uH, uM} C
  obtain ⟨δ₀, B, hB, hδ₀, hflow⟩ := hflow N D r hD hrpos (by linarith)
  refine ⟨C₀, hC₀, hscalar, η, ε₀, δ₀, B, hB, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro E H0 M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA Dbig m ζ w hmargin hm hζ
    inc H first last hle s G L hinit Jbig hJbig J q q₀ a₀ hq hq₀ hq₀Q haq hzero
    parameters records hfixed hlower hδ hderiv hfinal htime z x Atrace hanchor
  have hceil : 2 ≤ ⌈eps⁻¹⌉₊ := by
    exact_mod_cast (show (2 : ℝ) ≤ (⌈eps⁻¹⌉₊ : ℝ) from
      (by linarith : (2 : ℝ) ≤ eps⁻¹).trans (Nat.le_ceil _))
  obtain ⟨Ξ, hΞs, hbirth, hpoint, hΞ, gflow, S, hslabs, hlast, hS, hSzero,
    hmetric, hgram, halljets, hterminal, hcontrol, hcurv⟩ :=
    hflow w hmargin (by omega) hζ H first last hle s G L hinit Jbig hJbig q q₀ a₀ hq hq₀
      hq₀Q haq hzero parameters records hfixed hlower hδ hderiv hfinal htime z x Atrace hanchor
  exact ⟨Ξ, hΞs, hbirth, hpoint, hcontrol, hcurv⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end

section
noncomputable section
open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped Manifold ContDiff NNReal ENNReal
open scoped EuclideanSpace
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

private theorem exists_uniform_canonical_cap_window_flow_with_uniform_curvature_derivative_bounds
    (N : ℕ) (D r eps : ℝ)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ C₀ B : ℝ, 0 < C₀ ∧ 1 ≤ B ∧ ∀ C : ℝ≥0,
      ∃ η ε₀ δ₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ (H : ObservedHistory.{u}) (j : Fin H.eventCount) (last : Fin (H.eventCount + 1))
        (hle : j.succ ≤ last) (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s)
        (L : G.TerminalLimitMetric), G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ k : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H k parameters)
        (b : (H.event j).RetainedBoundaryIndex),
      ((records j).static b).hasCanonicalWindow → ∀ (hmargin : D + 1 ≤ parameters.modelRadius),
      max ⌈eps⁻¹⌉₊ N + 2 ≤ parameters.modelOrder → parameters.modelAccuracy ≤ ε₀ →
      ∀ q₀ a₀ : ℝ, 0 < q₀ → q₀ ≤ C₀ * ((records j).static b).neck.scale →
      1 ≤ a₀ * ((records j).static b).neck.scale →
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ k : Fin H.eventCount, j.succ ≤ k.castSucc → k.succ ≤ last → ∀ c, (records k).delta c ≤ δ₀) →
      (∀ k : Fin H.eventCount, j.succ ≤ k.castSucc → k.succ ≤ last →
        ∀ y : (H.stage k.castSucc).Carrier, ∀ t ∈ Ioo (H.time k.castSucc) (H.time k.succ),
          q₀ < (H.event k).incoming.flow.scalar t y →
          |derivWithin (fun v => (H.event k).incoming.flow.scalar v y) (Iic t) t| ≤
            C * (H.event k).incoming.flow.scalar t y ^ 2) →
      (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, q₀ < G.flow.scalar t y →
        |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2) →
      ((records j).static b).neck.scale * (s - H.time j.succ) ≤ η →
      ∀ (z : Topology.Manifold.ThreeBall) (x : G.terminalRegularOpen)
        (A : Surgery.Topology.BackwardPointTrace H j.succ last hle x.val),
      A.point j.succ le_rfl hle = ((records j).static b).inclusion (((records j).static b).witness.cap z) →
      let cap := (records j).static b
      let q := cap.neck.scale
      ∃ (x₀ : (H.event j).incoming.terminalRegularOpen) (δ : ℝ) (k : ℕ)
        (datum : normalizedDatum (H.event j).terminal.metric x₀ δ k)
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness datum parameters.fixed.collarLength
          parameters.fixed.collar_pos parameters.modelRadius parameters.modelOrder parameters.modelAccuracy),
        metricScalarAt (H.event j).terminal.metric x₀ = q ∧
        (∀ y (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y), w.windowMetric.inner y v z =
          q * (H.initialMetric j.succ).inner (cap.window y)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel cap.window y v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel cap.window y z)) ∧
        let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow parameters.modelRadius :=
          TopologicalSpace.Opens.inclusion (by
            intro y hy
            change ‖y‖ < parameters.modelRadius + 1
            change ‖y‖ < D + 1 at hy
            linarith)
        ∃ u : StaticCap.standardCapWindow D, ‖u.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
          cap.window (inc u) = cap.inclusion (cap.witness.cap z) ∧
          ∃ Ξ : StaticCap.standardCapWindow D → H.backwardSurvivorIncomingDomain j.succ last hle G,
            IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ ∧
            (∀ y, H.backwardSurvivorMap j.succ last hle j.succ le_rfl hle (Ξ y).val = cap.window (inc y)) ∧
            H.backwardSurvivorIncomingMap j.succ last hle G (Ξ u) = x ∧
            ∃ (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
              (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
                (H.backwardSurvivorIncomingDomain j.succ last hle G))
              (S : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D)),
              (∀ (l : Fin H.eventCount) (hf : j.succ ≤ l.castSucc) (hl : l.succ ≤ last),
                ∀ t ∈ Icc (H.time l.castSucc) (H.time l.succ),
                  gflow t = (H.backwardSurvivorSlabMetric j.succ last hle l hf hl t).restrictOpen
                    (H.backwardSurvivorIncomingDomain j.succ last hle G)) ∧
              (∀ t ∈ Icc (H.time last) s,
                gflow t = H.backwardSurvivorIncomingMetric j.succ last hle G L t) ∧
              IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 (q * (s - H.time j.succ))
                  (by
                    have ht := (H.time_strictMono.monotone hle).trans_lt G.lt
                    exact (mul_pos cap.neck.scale_pos (sub_pos.mpr ht)).le)) ∧ S.metric 0 = w.windowMetric.restrictOpenOfSubset
                (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow parameters.modelRadius from
                  fun _ hy => hy.trans_le (add_le_add (show D ≤ parameters.modelRadius by linarith) (le_refl 1))) ∧
              (∀ t, S.metric t = localPullMetric
                (scaleMetric q cap.neck.scale_pos (gflow (H.time j.succ + t / q))) Ξ hΞ) ∧
              (∀ (y : StaticCap.standardCapWindow D) (l k : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
                ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ) ∞
                  (fun z : ℝ × StaticCap.standardCapWindow D => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
                    (S.metric z.1) y z.2 l k)
                  (Icc 0 (q * (s - H.time j.succ)) ×ˢ
                    (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) y).baseSet)) ∧
              (∀ l ≤ N, ∀ t ∈ Icc 0 (q * (s - H.time j.succ)),
                ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ r → curvDerivNormSq l (S.metric t) y ≤ B) ∧
              ∀ y (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y),
                (S.metric (q * (s - H.time j.succ))).inner y v z =
                  (scaleMetric q cap.neck.scale_pos L.metric).inner
                    (H.backwardSurvivorIncomingMap j.succ last hle G (Ξ y))
                    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap j.succ last hle G ∘ Ξ) y v)
                    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap j.succ last hle G ∘ Ξ) y z) := by
  obtain ⟨C₀, hC₀, _, B, hB, hforall⟩ :=
    exists_uniform_prepared_incoming_cap_window_flow_with_uniform_curvature_derivative_bounds.{u, 0, 0, u}
      N D r eps heps hepssmall hr hfit
  refine ⟨C₀, B, hC₀, hB, ?_⟩
  intro C
  obtain ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, hprepared⟩ := hforall C
  refine ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro H j last hle s G L hinit parameters records b hcanonical hmargin hm hε q₀ a₀ hq₀
    hq₀cap hacap hfixed hlower hδ hderiv hfinal htime z x A hbirth
  let S := (records j).static b
  obtain ⟨x₀, δ, k, datum, w, hdatum, hmetric, hcap⟩ := hcanonical
  obtain ⟨u, hu, hucap⟩ := hcap z
  have hD : 0 < D := by
    have := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    have := inv_pos.mpr heps
    linarith
  let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow parameters.modelRadius :=
    TopologicalSpace.Opens.inclusion (by
      intro v hv
      change ‖v‖ < parameters.modelRadius + 1
      change ‖v‖ < D + 1 at hv
      linarith)
  let uSmall : StaticCap.standardCapWindow D := ⟨u.val, by
    change ‖u.val‖ < D + 1
    have := inv_pos.mpr heps
    linarith⟩
  have hinc : inc uSmall = u := Subtype.ext rfl
  have hmetric' : ∀ v (a b : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel v), w.windowMetric.inner v a b =
      S.neck.scale * (H.initialMetric j.succ).inner (S.window v)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window v a) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window v b) := by
    intro v a b
    rw [← H.event_output j]
    exact hmetric v a b
  have hbirth' : A.point j.succ le_rfl hle = (S.window ∘ inc) uSmall := by
    rw [Function.comp_apply, hinc, hucap]
    exact hbirth
  obtain ⟨Ξ, hΞs, hΞbirth, hΞpoint, hΞ, gflow, flow, hslabs, hlast,
    hflow, hzero, hlocal, hgram, hjets, hterminal, _, _⟩ :=
    hprepared w hmargin hm hε H j.succ last hle s G L hinit S.window S.window_smooth
      S.neck.scale q₀ a₀ S.neck.scale_pos hq₀ hq₀cap hacap hmetric' parameters records
      hfixed hlower hδ hderiv hfinal htime uSmall x A hbirth'
  refine ⟨x₀, δ, k, datum, w, hdatum, hmetric', uSmall, hu, ?_,
    Ξ, hΞs, hΞbirth, hΞpoint, hΞ, gflow, flow, hslabs, hlast,
    hflow, hzero, hlocal, hgram, hjets, hterminal⟩
  exact (congrArg S.window hinc).trans hucap

private theorem canonical_cap_window_norm_lt_of_radius_lower_bound
    (D : ℝ) (hD65 : 65 ≤ D) (v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
    (hv : ‖v‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd) : ‖v‖ < D + 1 := by
  have htend : DifferentialGeometry.Geometry.Neck.transitionEnd < 5 := by
    have hsqrt : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have hdiv := div_le_self Real.pi_pos.le hsqrt
    dsimp only [DifferentialGeometry.Geometry.Neck.transitionEnd, DifferentialGeometry.Topology.ThreeManifold.EventData.standardCapShift]
    linarith only [hdiv, Real.pi_lt_four]
  exact (hv.trans_lt htend).trans_le
    ((by norm_num : (5 : ℝ) ≤ 65).trans
      (hD65.trans (le_add_of_nonneg_right zero_le_one)))

private theorem exists_uniform_canonical_cap_window_flow_with_curvature_derivative_bounds_of_radius_lower_bound
    (C : ℝ≥0) :
    ∃ C₀ η ε₀ : ℝ, 0 < C₀ ∧ 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      ∀ (N : ℕ) (D r : ℝ), 65 ≤ D → 0 < r → 32 * r < D →
      ∃ δ₀ B : ℝ, 1 ≤ B ∧ 0 < δ₀ ∧
      ∀ (H : ObservedHistory.{u}) (j : Fin H.eventCount) (last : Fin (H.eventCount + 1))
        (hle : j.succ ≤ last) (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s)
        (L : G.TerminalLimitMetric), G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ k : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H k parameters)
        (b : (H.event j).RetainedBoundaryIndex),
      ((records j).static b).hasCanonicalWindow → ∀ (hmargin : D + 1 ≤ parameters.modelRadius),
      max 2 N + 2 ≤ parameters.modelOrder → parameters.modelAccuracy ≤ ε₀ →
      ∀ q₀ a₀ : ℝ, 0 < q₀ → q₀ ≤ C₀ * ((records j).static b).neck.scale →
      1 ≤ a₀ * ((records j).static b).neck.scale →
      (∀ x, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ k : Fin H.eventCount, j.succ ≤ k.castSucc → k.succ ≤ last → ∀ c, (records k).delta c ≤ δ₀) →
      (∀ k : Fin H.eventCount, j.succ ≤ k.castSucc → k.succ ≤ last →
        ∀ y : (H.stage k.castSucc).Carrier, ∀ t ∈ Ioo (H.time k.castSucc) (H.time k.succ),
          q₀ < (H.event k).incoming.flow.scalar t y →
          |derivWithin (fun v => (H.event k).incoming.flow.scalar v y) (Iic t) t| ≤
            C * (H.event k).incoming.flow.scalar t y ^ 2) →
      (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, q₀ < G.flow.scalar t y →
        |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2) →
      ((records j).static b).neck.scale * (s - H.time j.succ) ≤ η →
      ∀ (z : Topology.Manifold.ThreeBall) (x : G.terminalRegularOpen)
        (A : Surgery.Topology.BackwardPointTrace H j.succ last hle x.val),
      A.point j.succ le_rfl hle = ((records j).static b).inclusion (((records j).static b).witness.cap z) →
      let cap := (records j).static b
      let q := cap.neck.scale
      ∃ (x₀ : (H.event j).incoming.terminalRegularOpen) (δ : ℝ) (k : ℕ)
        (datum : normalizedDatum (H.event j).terminal.metric x₀ δ k)
        (w : Surgery.StandardCap.CanonicalStaticInsertionWitness datum parameters.fixed.collarLength
          parameters.fixed.collar_pos parameters.modelRadius parameters.modelOrder parameters.modelAccuracy),
        metricScalarAt (H.event j).terminal.metric x₀ = q ∧
        (∀ y (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y), w.windowMetric.inner y v z =
          q * (H.initialMetric j.succ).inner (cap.window y)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel cap.window y v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel cap.window y z)) ∧
        let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow parameters.modelRadius :=
          TopologicalSpace.Opens.inclusion (by
            intro y hy
            change ‖y‖ < parameters.modelRadius + 1
            change ‖y‖ < D + 1 at hy
            linarith)
        ∃ u : StaticCap.standardCapWindow D, ‖u.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
          cap.window (inc u) = cap.inclusion (cap.witness.cap z) ∧
          ∃ Ξ : StaticCap.standardCapWindow D → H.backwardSurvivorIncomingDomain j.succ last hle G,
            IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ ∧
            (∀ y, H.backwardSurvivorMap j.succ last hle j.succ le_rfl hle (Ξ y).val = cap.window (inc y)) ∧
            H.backwardSurvivorIncomingMap j.succ last hle G (Ξ u) = x ∧
            ∃ (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
              (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
                (H.backwardSurvivorIncomingDomain j.succ last hle G))
              (S : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D)),
              (∀ (l : Fin H.eventCount) (hf : j.succ ≤ l.castSucc) (hl : l.succ ≤ last),
                ∀ t ∈ Icc (H.time l.castSucc) (H.time l.succ),
                  gflow t = (H.backwardSurvivorSlabMetric j.succ last hle l hf hl t).restrictOpen
                    (H.backwardSurvivorIncomingDomain j.succ last hle G)) ∧
              (∀ t ∈ Icc (H.time last) s,
                gflow t = H.backwardSurvivorIncomingMetric j.succ last hle G L t) ∧
              IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 (q * (s - H.time j.succ))
                  (by
                    have ht := (H.time_strictMono.monotone hle).trans_lt G.lt
                    exact (mul_pos cap.neck.scale_pos (sub_pos.mpr ht)).le)) ∧ S.metric 0 = w.windowMetric.restrictOpenOfSubset
                (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow parameters.modelRadius from
                  fun _ hy => hy.trans_le (add_le_add (show D ≤ parameters.modelRadius by linarith) (le_refl 1))) ∧
              (∀ t, S.metric t = localPullMetric
                (scaleMetric q cap.neck.scale_pos (gflow (H.time j.succ + t / q))) Ξ hΞ) ∧
              (∀ (y : StaticCap.standardCapWindow D) (l k : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
                ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ) ∞
                  (fun z : ℝ × StaticCap.standardCapWindow D => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
                    (S.metric z.1) y z.2 l k)
                  (Icc 0 (q * (s - H.time j.succ)) ×ˢ
                    (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) y).baseSet)) ∧
              (∀ l ≤ N, ∀ t ∈ Icc 0 (q * (s - H.time j.succ)),
                ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ r → curvDerivNormSq l (S.metric t) y ≤ B) ∧
              ∀ y (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y),
                (S.metric (q * (s - H.time j.succ))).inner y v z =
                  (scaleMetric q cap.neck.scale_pos L.metric).inner
                    (H.backwardSurvivorIncomingMap j.succ last hle G (Ξ y))
                    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap j.succ last hle G ∘ Ξ) y v)
                    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingMap j.succ last hle G ∘ Ξ) y z) := by
  obtain ⟨C₀, hC₀, _, η, ε₀, hη, hε₀, hεhalf, hprepared⟩ :=
    exists_uniform_prepared_incoming_cap_window_flow_with_curvature_derivative_bounds_of_radius_lower_bound.{u, 0, 0, u} C
  refine ⟨C₀, η, ε₀, hC₀, hη, hε₀, hεhalf, ?_⟩
  intro N D r hD65 hrpos hfit
  obtain ⟨δ₀, B, hB, hδ₀, hprepared⟩ := hprepared N D r hD65 hrpos hfit
  refine ⟨δ₀, B, hB, hδ₀, ?_⟩
  intro H j last hle s G L hinit parameters records b hcanonical hmargin hm hε q₀ a₀ hq₀
    hq₀cap hacap hfixed hlower hδ hderiv hfinal htime z x A hbirth
  let S := (records j).static b
  obtain ⟨x₀, δ, k, datum, w, hdatum, hmetric, hcap⟩ := hcanonical
  obtain ⟨u, hu, hucap⟩ := hcap z
  have hD : 0 < D := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 65) hD65
  let inc : StaticCap.standardCapWindow D → StaticCap.standardCapWindow parameters.modelRadius :=
    TopologicalSpace.Opens.inclusion (by
      intro v hv
      change ‖v‖ < parameters.modelRadius + 1
      change ‖v‖ < D + 1 at hv
      exact hv.trans_le (hmargin.trans (le_add_of_nonneg_right zero_le_one)))
  let uSmall : StaticCap.standardCapWindow D := ⟨u.val,
    canonical_cap_window_norm_lt_of_radius_lower_bound D hD65 u.val hu⟩
  have hinc : inc uSmall = u := Subtype.ext rfl
  have hmetric' : ∀ v (a b : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel v), w.windowMetric.inner v a b =
      S.neck.scale * (H.initialMetric j.succ).inner (S.window v)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window v a) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window v b) := by
    exact (H.event_output j) ▸ hmetric
  have hwindow : S.window (inc uSmall) = S.inclusion (S.witness.cap z) :=
    (congrArg S.window hinc).trans hucap
  have hbirth' : A.point j.succ le_rfl hle = (S.window ∘ inc) uSmall :=
    hbirth.trans hwindow.symm
  obtain ⟨Ξ, hΞs, hΞbirth, hΞpoint, hΞ, gflow, flow, hslabs, hlast,
    hflow, hzero, hlocal, hgram, hjets, hterminal, _, _⟩ :=
    hprepared w hmargin hm hε H j.succ last hle s G L hinit S.window S.window_smooth
      S.neck.scale q₀ a₀ S.neck.scale_pos hq₀ hq₀cap hacap hmetric' parameters records
      hfixed hlower hδ hderiv hfinal htime uSmall x A hbirth'
  exact ⟨x₀, δ, k, datum, w, hdatum, hmetric', uSmall, hu, hwindow,
    Ξ, hΞs, hΞbirth, hΞpoint, hΞ, gflow, flow, hslabs, hlast,
    hflow, hzero, hlocal, hgram, hjets, hterminal⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end

section
noncomputable section
open Set Filter Function Bundle Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped Manifold ContDiff Topology NNReal ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem exists_uniform_canonical_cap_window_convergence_and_uniform_scalar_derivative_bounds_at_vanishing_age
    (N : ℕ) (D r eps : ℝ)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ C₀ B Cderiv : ℝ, 0 < C₀ ∧ 1 ≤ B ∧ 0 < Cderiv ∧
      ∀ C : ℝ≥0, ∃ η ε₀ δ₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ (H : ℕ → ObservedHistory.{u}) (event : ∀ i, Fin (H i).eventCount)
        (last : ∀ i, Fin ((H i).eventCount + 1)) (hle : ∀ i, (event i).succ ≤ last i)
        (time : ℕ → ℝ)
        (G : ∀ i, ((H i).stage (last i)).IncomingSlab ((H i).time (last i)) (time i))
        (L : ∀ i, (G i).TerminalLimitMetric),
      (∀ i, (G i).flow.metric ((H i).time (last i)) = (H i).initialMetric (last i)) →
      ∀ (parameters : ℕ → Surgery.Topology.CutoffParameters)
        (records : ∀ i k, Surgery.Topology.GeometricCutoffRecord (H i) k (parameters i))
        (boundary : ∀ i, ((H i).event (event i)).RetainedBoundaryIndex),
      let cap := fun i => (records i (event i)).static (boundary i)
      let q := fun i => (cap i).neck.scale
      let age := fun i => q i * (time i - (H i).time (event i).succ)
      (∀ i, (cap i).hasCanonicalWindow) →
      (∀ i, D + 1 ≤ (parameters i).modelRadius) →
      (∀ i, max ⌈eps⁻¹⌉₊ N + 2 ≤ (parameters i).modelOrder) →
      (∀ i, (parameters i).modelAccuracy ≤ ε₀) →
      Tendsto (fun i => (parameters i).modelAccuracy) atTop (𝓝 0) →
      ∀ (q₀ a₀ : ℕ → ℝ), (∀ i, 0 < q₀ i) →
      (∀ i, q₀ i ≤ C₀ * q i) → (∀ i, 1 ≤ a₀ i * q i) →
      (∀ i x, Surgery.Topology.InFixedHamiltonIveyRegion ((H i).initialMetric 0) (a₀ i) x) →
      (∀ i x, -3 / a₀ i ≤ metricScalarAt ((H i).initialMetric 0) x) →
      (∀ i k, (event i).succ ≤ k.castSucc → k.succ ≤ last i →
        ∀ b, (records i k).delta b ≤ δ₀) →
      (∀ i k, (event i).succ ≤ k.castSucc → k.succ ≤ last i →
        ∀ x : ((H i).stage k.castSucc).Carrier,
        ∀ t ∈ Ioo ((H i).time k.castSucc) ((H i).time k.succ),
          q₀ i < ((H i).event k).incoming.flow.scalar t x →
          |derivWithin (fun v => ((H i).event k).incoming.flow.scalar v x) (Iic t) t| ≤
            C * ((H i).event k).incoming.flow.scalar t x ^ 2) →
      (∀ i x, ∀ t ∈ Ioo ((H i).time (last i)) (time i), q₀ i < (G i).flow.scalar t x →
        |derivWithin (fun v => (G i).flow.scalar v x) (Iic t) t| ≤ C * (G i).flow.scalar t x ^ 2) →
      (∀ i, age i ≤ η) → Tendsto age atTop (𝓝 0) →
      ∀ (z : ℕ → Topology.Manifold.ThreeBall) (x : ∀ i, (G i).terminalRegularOpen)
        (trace : ∀ i, Surgery.Topology.BackwardPointTrace (H i) (event i).succ (last i) (hle i) (x i).val),
      (∀ i, (trace i).point (event i).succ le_rfl (hle i) =
        (cap i).inclusion ((cap i).witness.cap (z i))) →
      ∃ (x₀ : ∀ i, ((H i).event (event i)).incoming.terminalRegularOpen)
        (delta : ℕ → ℝ) (order : ℕ → ℕ)
        (datum : ∀ i, normalizedDatum ((H i).event (event i)).terminal.metric
          (x₀ i) (delta i) (order i))
        (w : ∀ i, Surgery.StandardCap.CanonicalStaticInsertionWitness (datum i)
          (parameters i).fixed.collarLength (parameters i).fixed.collar_pos
          (parameters i).modelRadius (parameters i).modelOrder (parameters i).modelAccuracy),
        (∀ i, metricScalarAt ((H i).event (event i)).terminal.metric (x₀ i) = q i) ∧
        (∀ i y (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y), (w i).windowMetric.inner y v z =
          q i * ((H i).initialMetric (event i).succ).inner ((cap i).window y)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (cap i).window y v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (cap i).window y z)) ∧
        ∃ (u : ℕ → StaticCap.standardCapWindow D)
          (Ξ : ∀ i, StaticCap.standardCapWindow D →
            (H i).backwardSurvivorIncomingDomain (event i).succ (last i) (hle i) (G i))
          (hΞ : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Ξ i))
          (gflow : ∀ i, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            ((H i).backwardSurvivorIncomingDomain (event i).succ (last i) (hle i) (G i)))
          (hmargin : ∀ i, D ≤ (parameters i).modelRadius)
          (hpos : ∀ i, 0 ≤ age i)
          (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D)),
          (∀ i, ‖(u i).val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd) ∧
          (∀ i, (cap i).window ⟨(u i).val,
            (u i).property.trans_le (add_le_add (hmargin i) (le_refl 1))⟩ =
              (cap i).inclusion ((cap i).witness.cap (z i))) ∧
          (∀ i, IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Ξ i)) ∧
          (∀ i y, (H i).backwardSurvivorMap (event i).succ (last i) (hle i)
            (event i).succ le_rfl (hle i) ((Ξ i y).val) =
              (cap i).window ⟨y.val, y.property.trans_le (add_le_add (hmargin i) (le_refl 1))⟩) ∧
          (∀ i, (H i).backwardSurvivorIncomingMap (event i).succ (last i) (hle i)
            (G i) (Ξ i (u i)) = x i) ∧
          (∀ i k (hf : (event i).succ ≤ k.castSucc) (hl : k.succ ≤ last i),
            ∀ t ∈ Icc ((H i).time k.castSucc) ((H i).time k.succ),
              gflow i t = ((H i).backwardSurvivorSlabMetric (event i).succ (last i)
                (hle i) k hf hl t).restrictOpen
                  ((H i).backwardSurvivorIncomingDomain (event i).succ (last i) (hle i) (G i))) ∧
          (∀ i t, t ∈ Icc ((H i).time (last i)) (time i) →
            gflow i t = (H i).backwardSurvivorIncomingMetric (event i).succ (last i)
              (hle i) (G i) (L i) t) ∧
          (∀ i, IsSolutionOn (S i) (Analysis.TimeInterval.RealTimeInterval.closed 0 (age i) (hpos i))) ∧
          (∀ i y (j k : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
            ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ) ∞
              (fun z : ℝ × StaticCap.standardCapWindow D => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
                ((S i).metric z.1) y z.2 j k)
              (Icc 0 (age i) ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) y).baseSet)) ∧
          (∀ i j, j ≤ N → ∀ t ∈ Icc 0 (age i),
            ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ r → curvDerivNormSq j ((S i).metric t) y ≤ B) ∧
          (2 ≤ N →
            (∀ i t, t ∈ Icc 0 (age i) → ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ r →
              1 / 2 ≤ (S i).scalar t y → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
                |Evolution.Curvature.scalarDifferential (S i) t y v| ≤
                  Cderiv * (S i).scalar t y * Real.sqrt ((S i).scalar t y) *
                    Real.sqrt (((S i).metric t).inner y v v)) ∧
            (∀ i t, t ∈ Ioc 0 (age i) → ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ r →
              1 / 2 ≤ (S i).scalar t y →
                |derivWithin (fun s => (S i).scalar s y) (Iic t) t| ≤
                  Cderiv * (S i).scalar t y ^ 2) ∧
            ∀ᶠ i in atTop, ∀ y : StaticCap.standardCapWindow D, ‖y.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd →
              1 / 2 ≤ (S i).scalar (age i) y) ∧
          (∀ i, (S i).metric 0 = (w i).windowMetric.restrictOpenOfSubset
            (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow (parameters i).modelRadius from
              fun _ hy => hy.trans_le (add_le_add (hmargin i) (le_refl 1)))) ∧
          (∀ i t, (S i).metric t = localPullMetric
            (scaleMetric (q i) (cap i).neck.scale_pos
              (gflow i ((H i).time (event i).succ + t / q i))) (Ξ i) (hΞ i)) ∧
          (∀ i y (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y), ((S i).metric (age i)).inner y v z =
            (scaleMetric (q i) (cap i).neck.scale_pos (L i).metric).inner
              ((H i).backwardSurvivorIncomingMap (event i).succ (last i) (hle i) (G i) (Ξ i y))
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
                ((H i).backwardSurvivorIncomingMap (event i).succ (last i) (hle i) (G i) ∘ Ξ i) y v)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
                ((H i).backwardSurvivorIncomingMap (event i).succ (last i) (hle i) (G i) ∘ Ξ i) y z)) ∧
          (∀ a : ℝ, a < r → DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn {y : StaticCap.standardCapWindow D | ‖y.val‖ ≤ a} N
            (fun i => (S i).metric (age i))
            (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D))
            (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D))) ∧
          (∀ a : ℝ, DifferentialGeometry.Geometry.Neck.transitionEnd ≤ a → a < r → 2 ≤ N →
            ∃ (phi : ℕ → ℕ) (uLim : StaticCap.standardCapWindow D), StrictMono phi ∧
              ‖uLim.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧ Tendsto (u ∘ phi) atTop (𝓝 uLim) ∧
              ∃ hlim : 1 ≤ metricScalarAt DifferentialGeometry.Geometry.Neck.metric uLim.val,
                metricScalarAt (scaleMetric (metricScalarAt DifferentialGeometry.Geometry.Neck.metric uLim.val)
                  (zero_lt_one.trans_le hlim) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D))) uLim = 1 ∧
                Tendsto (fun n => metricScalarAt (L (phi n)).metric (x (phi n)) / q (phi n)) atTop
                  (𝓝 (metricScalarAt DifferentialGeometry.Geometry.Neck.metric uLim.val)) ∧
                ∃ hR : ∀ n, 0 < metricScalarAt (L (phi n)).metric (x (phi n)),
                  DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn {y : StaticCap.standardCapWindow D | ‖y.val‖ ≤ a} N
                    (fun n => localPullMetric
                      (scaleMetric (metricScalarAt (L (phi n)).metric (x (phi n))) (hR n) (L (phi n)).metric)
                      ((H (phi n)).backwardSurvivorIncomingMap (event (phi n)).succ (last (phi n))
                        (hle (phi n)) (G (phi n)) ∘ Ξ (phi n))
                      (isLocalDiffeomorph_comp
                        ((H (phi n)).backwardSurvivorIncomingMap_isLocalDiffeomorph
                          (event (phi n)).succ (last (phi n)) (hle (phi n)) (G (phi n))) (hΞ (phi n))))
                    (scaleMetric (metricScalarAt DifferentialGeometry.Geometry.Neck.metric uLim.val)
                      (zero_lt_one.trans_le hlim) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)))
                    (scaleMetric (metricScalarAt DifferentialGeometry.Geometry.Neck.metric uLim.val)
                      (zero_lt_one.trans_le hlim) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)))) ∧
          ∀ r₀ epsilon : ℝ, 0 < epsilon → epsilon < 1 / 11 →
            DifferentialGeometry.Geometry.Neck.transitionEnd + epsilon⁻¹ + 1 < r₀ → r₀ + epsilon⁻¹ < r →
            ⌈epsilon⁻¹⌉₊ ≤ N → ∀ᶠ i in atTop,
              let Φ := (H i).backwardSurvivorIncomingMap (event i).succ (last i) (hle i) (G i) ∘ Ξ i
              let metric := scaleMetric (q i) (cap i).neck.scale_pos (L i).metric
              ∃ (p tip : StaticCap.standardCapWindow D), p.val = r₀ • (spherePoint : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∧ tip.val = 0 ∧
                ∃ (nk : SpatialNeck metric epsilon (Φ p)) (K : CompactDomain (G i).terminalRegularOpen),
                  K.carrier = Φ '' {y : StaticCap.standardCapWindow D | ‖y.val‖ ≤ r₀} ∧
                  Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧ x i ∈ interior K.carrier ∧
                  Φ tip ∈ interior K.carrier ∧
                  (∀ v : StaticCap.neckBuffer epsilon, ∃ y : StaticCap.standardCapWindow D,
                    y.val = (r₀ + v.val.2) • (v.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∧ nk.map v.val = Φ y) ∧
                  frontier K.carrier = range (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (y, 0)) ∧
                  IsSmoothEmbedding SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (y, 0)) ∧
                  (∀ y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, ∀ t ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
                    nk.map (y, t) ∈ K.carrier ↔ t ≤ 0) ∧
                  |metricScalarAt metric (Φ p) - 1| ≤ epsilon ∧
                  K.carrier ⊆ riemannianBallOf metric (Φ tip) (2 * r₀) := by
  have hinv : 0 < eps⁻¹ := inv_pos.mpr heps
  have hrpos : 1 < r := by
    linarith only [hr, DifferentialGeometry.Geometry.Neck.transitionEnd_pos, hinv]
  have hrD : r + 1 < D := by
    linarith only [hfit, hrpos, hinv]
  have hrleD : r ≤ D := by linarith only [hrD]
  have hrDplus : r < D + 1 := by linarith only [hrD]
  have hD : 0 < D := by linarith only [hrpos, hrD]
  have htransition : DifferentialGeometry.Geometry.Neck.transitionEnd < r := by linarith only [hr, hinv]
  obtain ⟨C₀, B, hC₀, hB, huniform⟩ :=
    exists_uniform_canonical_cap_window_flow_with_uniform_curvature_derivative_bounds N D r eps
      heps hepssmall hr hfit
  obtain ⟨Cderiv, hCderiv, hrelative⟩ :=
    exists_relative_scalar_derivative_bounds_of_curvature_jets
      (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D) B (zero_le_one.trans hB)
  refine ⟨C₀, B, Cderiv, hC₀, hB, hCderiv, ?_⟩
  intro C
  obtain ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, hproducer⟩ := huniform C
  refine ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro H event last hle time G L hinit parameters records boundary cap q age
    hcanonical hmargin hm herror herrorlim q₀ a₀ hq₀ hqcap hacap hfixed hlower hδ hderiv hfinal
    hage hagelim z x trace hbirth
  have rows (i : ℕ) := hproducer (H i) (event i) (last i) (hle i) (time i) (G i) (L i)
    (hinit i) (parameters i) (records i) (boundary i) (hcanonical i) (hmargin i) (hm i)
    (herror i) (q₀ i) (a₀ i) (hq₀ i) (hqcap i) (hacap i) (hfixed i) (hlower i)
    (hδ i) (hderiv i) (hfinal i) (hage i) (z i) (x i) (trace i) (hbirth i)
  classical
  choose x₀ delta order datum w hwscalar hwmetric u hu hucap Ξ hΞsmooth hΞbirth hΞpoint
    hΞ gflow S hrow using rows
  have hslabs (i) := (hrow i).1
  have hlast (i) := (hrow i).2.1
  have hS (i) := (hrow i).2.2.1
  have hzero (i) := (hrow i).2.2.2.1
  have hmetric (i) := (hrow i).2.2.2.2.1
  have hgram (i) := (hrow i).2.2.2.2.2.1
  have hjets (i) := (hrow i).2.2.2.2.2.2.1
  have hterminal (i) := (hrow i).2.2.2.2.2.2.2
  have hmargin' (i) : D ≤ (parameters i).modelRadius :=
    (le_add_of_nonneg_right zero_le_one).trans (hmargin i)
  have hpos (i) : 0 ≤ age i := by
    have hp := (cap i).neck.scale_pos
    have ht := ((H i).time_strictMono.monotone (hle i)).trans_lt (G i).lt
    exact (mul_pos hp (sub_pos.mpr ht)).le
  have hconvergence : ∀ a : ℝ, a < r →
      DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn {y : StaticCap.standardCapWindow D | ‖y.val‖ ≤ a} N
        (fun i => (S i).metric (age i))
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D))
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) := by
    intro a har
    let wsmall := fun i => (w i).restrictWindow hD (hmargin' i)
    apply Surgery.StandardCap.metric_cp_convergence_on_insertion_window_at_vanishing_age
      D a r har hrleD N
      (fun i => ((H i).event (event i)).incoming.terminalRegularOpen)
      (fun i => ((H i).event (event i)).terminal.metric) x₀ delta order
      (fun i => (parameters i).modelOrder) datum
      (fun i => (parameters i).fixed.collarLength) (fun i => (parameters i).modelAccuracy)
      (fun i => (parameters i).fixed.collar_pos) wsmall
      (fun i => by have hi := hm i; omega) (fun i => (herror i).trans hεhalf) herrorlim
      (fun i => Analysis.TimeInterval.RealTimeInterval.closed 0 (age i) (hpos i)) age hpos hagelim S hS
      (fun _ => Subset.rfl) (fun _ => Subset.rfl) ?_ hgram (fun _ => Real.sqrt B) ?_
    · intro i
      rw [hzero i]
      exact ((w i).restrictWindow_windowMetric hD (hmargin' i)).symm
    · intro i j hj t ht y hy
      exact Real.sqrt_le_sqrt (hjets i j hj t ht y hy.le)
  refine ⟨x₀, delta, order, datum, w, hwscalar, hwmetric, u, Ξ, hΞ, gflow, hmargin', hpos, S,
    hu, hucap, hΞsmooth, hΞbirth, hΞpoint, hslabs, hlast, hS, hgram, hjets, ?_, hzero, hmetric, hterminal, hconvergence, ?_, ?_⟩
  · intro hN
    have hbounds (i : ℕ) := hrelative _ (S i) (hS i) 0 (age i) Subset.rfl Subset.rfl
      {y : StaticCap.standardCapWindow D | ‖y.val‖ ≤ r}
      (fun j hj t ht y hy => hjets i j (hj.trans hN) t ht y hy)
    refine ⟨fun i => (hbounds i).1, fun i => (hbounds i).2, ?_⟩
    have haD : DifferentialGeometry.Geometry.Neck.transitionEnd < D + 1 := htransition.trans hrDplus
    have hlower := DifferentialGeometry.Geometry.Neck.eventually_half_lt_metricScalarAt_of_metric_cp_convergence
      haD hN (fun i => (S i).metric (age i))
      (hconvergence DifferentialGeometry.Geometry.Neck.transitionEnd htransition)
    filter_upwards [hlower] with i hi
    intro y hy
    exact (hi y hy).le
  · intro a hmark har hN
    have haD : a < D + 1 := har.trans hrDplus
    obtain ⟨phi, uLim, hphi, huLim, hmarklim, hlim, hratio, hR, hnormalized⟩ :=
      StandardCap.exists_scalar_normalized_marked_window_limit hmark haD hN
      (fun i => (S i).metric (age i)) (hconvergence a har) u hu
      (fun i => (G i).terminalRegularOpen) (fun i => (L i).metric) q
      (fun i => (cap i).neck.scale_pos)
      (fun i => (H i).backwardSurvivorIncomingMap (event i).succ (last i) (hle i) (G i) ∘ Ξ i)
      (fun i => isLocalDiffeomorph_comp
        ((H i).backwardSurvivorIncomingMap_isLocalDiffeomorph (event i).succ (last i) (hle i) (G i))
        (hΞ i)) x hΞpoint hterminal
    refine ⟨phi, uLim, hphi, huLim, hmarklim, hlim, ?_, hratio, hR, hnormalized⟩
    rw [metricScalarAt_scaleMetric, RicciRestriction.metricScalarAt_restrictOpen,
      inv_mul_cancel₀ (zero_lt_one.trans_le hlim).ne']
  · intro r₀ epsilon hε hεsmall hr₀ hroom hN
    have hfit' : r₀ + epsilon⁻¹ + 1 ≤ D := by linarith only [hroom, hrD]
    have hcap := Surgery.StandardCap.eventually_spatial_cap_frontier_of_metric_cp_convergence
      D r₀ epsilon hε hεsmall hr₀ hfit' N hN
      (fun i => (S i).metric (age i)) (hconvergence _ hroom)
      (fun i => (G i).terminalRegularOpen)
      (fun i => scaleMetric (q i) (cap i).neck.scale_pos (L i).metric)
      (fun i => (H i).backwardSurvivorIncomingMap (event i).succ (last i) (hle i) (G i) ∘ Ξ i)
      (fun i => isLocalDiffeomorph_comp
        ((H i).backwardSurvivorIncomingMap_isLocalDiffeomorph (event i).succ (last i) (hle i) (G i))
        (hΞ i))
      (fun i => ((H i).backwardSurvivorIncomingMap_injective (event i).succ (last i) (hle i) (G i)).comp
        (hΞsmooth i).isEmbedding.injective) hterminal
    filter_upwards [hcap] with i hi
    obtain ⟨p, tip, hp, htip, nk, K, hK, hcore, htipin, hmarks, hmap, hfront, hsmooth,
      hside, hscalar, hball⟩ := hi
    refine ⟨p, tip, hp, htip, nk, K, hK, hcore, ?_, htipin, hmap, hfront, hsmooth,
      hside, hscalar, hball⟩
    have hx := hmarks (u i) (hu i)
    change (H i).backwardSurvivorIncomingMap (event i).succ (last i) (hle i) (G i) (Ξ i (u i)) ∈ _ at hx
    rwa [hΞpoint i] at hx

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end

section
noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem exists_uniform_scalar_derivative_bounds_at_canonical_cap_points_of_vanishing_age
    (N : ℕ) (hN : 2 ≤ N) (D r eps : ℝ)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ C₀ Cphys : ℝ, 0 < C₀ ∧ 0 < Cphys ∧
      ∀ (C : ℝ≥0), ∃ (η ε₀ δ₀ : ℝ), 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ (H : ℕ → ObservedHistory.{u}) (event : ∀ i, Fin (H i).eventCount)
        (last : ∀ i, Fin ((H i).eventCount + 1)) (hle : ∀ i, (event i).succ ≤ last i)
        (time : ℕ → ℝ)
        (A : ∀ i, ((H i).stage (last i)).ClosedSlab ((H i).time (last i)) (time i)),
      (∀ i, (A i).flow.metric ((H i).time (last i)) = (H i).initialMetric (last i)) →
      ∀ (parameters : ℕ → Surgery.Topology.CutoffParameters)
        (records : ∀ i k, Surgery.Topology.GeometricCutoffRecord (H i) k (parameters i))
        (boundary : ∀ i, ((H i).event (event i)).RetainedBoundaryIndex),
      let cap := fun i => (records i (event i)).static (boundary i)
      let q := fun i => (cap i).neck.scale
      let age := fun i => q i * (time i - (H i).time (event i).succ)
      (∀ i, (cap i).hasCanonicalWindow) →
      (∀ i, D + 1 ≤ (parameters i).modelRadius) →
      (∀ i, max ⌈eps⁻¹⌉₊ N + 2 ≤ (parameters i).modelOrder) →
      (∀ i, (parameters i).modelAccuracy ≤ ε₀) →
      Tendsto (fun i => (parameters i).modelAccuracy) atTop (𝓝 0) →
      ∀ (q₀ a₀ : ℕ → ℝ), (∀ i, 0 < q₀ i) →
      (∀ i, q₀ i ≤ C₀ * q i) → (∀ i, 1 ≤ a₀ i * q i) →
      (∀ i x, Surgery.Topology.InFixedHamiltonIveyRegion ((H i).initialMetric 0) (a₀ i) x) →
      (∀ i x, -3 / a₀ i ≤ metricScalarAt ((H i).initialMetric 0) x) →
      (∀ i k, (event i).succ ≤ k.castSucc → k.succ ≤ last i →
        ∀ b, (records i k).delta b ≤ δ₀) →
      (∀ i k, (event i).succ ≤ k.castSucc → k.succ ≤ last i →
        ∀ x : ((H i).stage k.castSucc).Carrier,
        ∀ t ∈ Ioo ((H i).time k.castSucc) ((H i).time k.succ),
          q₀ i < ((H i).event k).incoming.flow.scalar t x →
          |derivWithin (fun v => ((H i).event k).incoming.flow.scalar v x) (Iic t) t| ≤
            C * ((H i).event k).incoming.flow.scalar t x ^ 2) →
      (∀ i x, ∀ t ∈ Ioo ((H i).time (last i)) (time i), q₀ i < (A i).flow.scalar t x →
        |derivWithin (fun v => (A i).flow.scalar v x) (Iic t) t| ≤ C * (A i).flow.scalar t x ^ 2) →
      (∀ i, age i ≤ η) → Tendsto age atTop (𝓝 0) →
      ∀ (z : ℕ → Topology.Manifold.ThreeBall) (x : ∀ i, ((H i).stage (last i)).Carrier)
        (trace : ∀ i, Surgery.Topology.BackwardPointTrace (H i) (event i).succ (last i) (hle i) (x i)),
      (∀ i, (trace i).point (event i).succ le_rfl (hle i) =
        (cap i).inclusion ((cap i).witness.cap (z i))) →
      ∀ᶠ i in atTop,
        (∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (x i),
          |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) (x i) v)| ≤
            Cphys * (A i).flow.scalar (time i) (x i) * Real.sqrt ((A i).flow.scalar (time i) (x i)) *
              Real.sqrt (((A i).flow.metric (time i)).inner (x i) v v)) ∧
        |derivWithin (fun t => (A i).flow.scalar t (x i)) (Iic (time i)) (time i)| ≤
          Cphys * (A i).flow.scalar (time i) (x i) ^ 2 := by
  obtain ⟨C₀, B, Cderiv, hC₀, hB, hCderiv, huniform⟩ :=
    exists_uniform_canonical_cap_window_convergence_and_uniform_scalar_derivative_bounds_at_vanishing_age
      N D r eps heps hepssmall hr hfit
  have hcore : DifferentialGeometry.Geometry.Neck.transitionEnd < r := by linarith only [hr, inv_pos.mpr heps]
  have hcoreD : DifferentialGeometry.Geometry.Neck.transitionEnd < D + 1 := by linarith only [hr, hfit, inv_pos.mpr heps, DifferentialGeometry.Geometry.Neck.transitionEnd_pos]
  obtain ⟨Cphys, hCphys, hphysical⟩ :=
    Surgery.StandardCap.exists_eventually_relative_scalar_derivative_bounds_of_metric_cp_convergence
      hcoreD hN B (zero_le_one.trans hB)
  refine ⟨C₀, Cphys, hC₀, hCphys, ?_⟩
  intro C
  obtain ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, hproducer⟩ := huniform C
  refine ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro H event last hle time A hinit parameters records boundary cap q age
    hcanonical hmargin hm herror herrorlim q₀ a₀ hq₀ hqcap hacap hfixed hlower hδ hderiv hfinal
    hage hagelim z x trace hbirth
  let G i := (A i).restrictIncoming le_rfl (A i).lt le_rfl
  let L i := (A i).endpointTerminalLimitMetric ((H i).stage (last i))
  let x' (i : ℕ) : (G i).terminalRegularOpen := ⟨x i, by
    change x i ∈ (G i).terminalRegularRegion
    rw [(A i).terminalRegularRegion_eq_univ ((H i).stage (last i))]
    trivial⟩
  obtain ⟨x₀, delta, order, datum, w, hwscalar, hwmetric, u, Ξ, hΞ, gflow, hmargin', hpos, S,
    hu, hucap, hΞsmooth, hΞbirth, hΞpoint, hslabs, hlast, hS, hgram, hjets, hbounds, hzero,
    hmetric, hterminal, hconvergence, hmarked, hcaps⟩ :=
    hproducer H event last hle time G L hinit parameters records boundary hcanonical hmargin hm
      herror herrorlim q₀ a₀ hq₀ hqcap hacap hfixed hlower hδ hderiv hfinal hage hagelim z x' trace hbirth
  have hagepos (i : ℕ) : 0 < age i := by
    exact mul_pos (cap i).neck.scale_pos
      (sub_pos.mpr (((H i).time_strictMono.monotone (hle i)).trans_lt (A i).lt))
  have hp := hphysical (fun i => Analysis.TimeInterval.RealTimeInterval.closed 0 (age i) (hpos i)) age hagepos
    S hS (fun _ => Subset.rfl) (fun _ => Subset.rfl)
    (fun i j hj t ht y hy => hjets i j (hj.trans hN) t ht y (hy.trans hcore.le))
    (hconvergence DifferentialGeometry.Geometry.Neck.transitionEnd hcore)
    (fun i => (H i).backwardSurvivorIncomingDomain (event i).succ (last i) (hle i) (G i))
    gflow Ξ hΞ q (fun i => (H i).time (event i).succ)
    (fun i => (cap i).neck.scale_pos) (fun i t _ => hmetric i t)
  filter_upwards [hp] with i hi
  have hb := hi (u i) (hu i)
  have hclock : (H i).time (event i).succ + age i / q i = time i := by
    dsimp only [age]
    rw [mul_div_cancel_left₀ _ (show q i ≠ 0 from (cap i).neck.scale_pos.ne')]
    ring
  rw [hclock] at hb
  have hpoint : (Ξ i (u i)).val.val = x i := congrArg Subtype.val (hΞpoint i)
  have hgradient := (H i).scalar_gradient_bound_closed_slab_endpoint_of_backwardSurvivorIncomingMetric
    (event i).succ (last i) (hle i) (A i) (gflow i (time i))
    (hlast i (time i) ⟨(A i).lt.le, le_rfl⟩) (Ξ i (u i)) hb.1
  have heq := (H i).scalar_eventually_eq_backwardSurvivorIncomingDomain_of_closed_slab_endpoint
    (event i).succ (last i) (hle i) (A i) (gflow i) (hlast i) (Ξ i (u i))
  have htime := hb.2
  rw [heq.derivWithin_eq_of_mem (mem_Iic.mpr le_rfl),
    heq.eq_of_nhdsWithin (mem_Iic.mpr le_rfl)] at htime
  rw [hpoint] at hgradient htime
  exact ⟨hgradient, htime⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end

section


noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {s : ℝ} (A : (H.stage last).ClosedSlab (H.time last) s)

variable {E XH X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace XH] {I : ModelWithCorners ℝ E XH}
  [TopologicalSpace X] [ChartedSpace XH X] [IsManifold I ∞ X] [T2Space X]

private theorem backwardSurvivorIncoming_ambient_localPullMetric
    (Ψ : X → H.backwardSurvivorIncomingDomain first last hle
      (A.restrictIncoming le_rfl A.lt le_rfl))
    (hΨ : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ)
    (hΨinj : Function.Injective Ψ) (q : ℝ) (hq : 0 < q) :
    let Φ : X → (H.stage last).Carrier := fun y => (Ψ y).val.val
    ∃ hΦ : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ, Function.Injective Φ ∧
      localPullMetric (scaleMetric q hq
        (H.backwardSurvivorIncomingMetric first last hle
          (A.restrictIncoming le_rfl A.lt le_rfl)
          (A.endpointTerminalLimitMetric (H.stage last)) s)) Ψ hΨ =
        localPullMetric (scaleMetric q hq (A.flow.metric s)) Φ hΦ := by
  let G := A.restrictIncoming le_rfl A.lt le_rfl
  let V := H.backwardSurvivorIncomingDomain first last hle G
  let f : V → (H.stage last).Carrier :=
    (Subtype.val : G.terminalRegularOpen → (H.stage last).Carrier) ∘
      H.backwardSurvivorIncomingMap first last hle G
  have hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f :=
    isLocalDiffeomorph_comp
      (isLocalDiffeomorph_subtype_val G.terminalRegularOpen)
      (H.backwardSurvivorIncomingMap_isLocalDiffeomorph first last hle G)
  have hΦ : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f ∘ Ψ) :=
    isLocalDiffeomorph_comp hf hΨ
  refine ⟨hΦ, Subtype.val_injective.comp (Subtype.val_injective.comp hΨinj), ?_⟩
  have hmetric : H.backwardSurvivorIncomingMetric first last hle G
      (A.endpointTerminalLimitMetric (H.stage last)) s =
      localPullMetric (A.flow.metric s) f hf := by
    rw [backwardSurvivorIncomingMetric,
      A.endpointTerminalLimitMetric_extendedMetric_of_le le_rfl]
    change localPullMetric ((A.flow.metric s).restrictOpen G.terminalRegularOpen)
      (H.backwardSurvivorIncomingMap first last hle G)
      (H.backwardSurvivorIncomingMap_isLocalDiffeomorph first last hle G) =
        localPullMetric (A.flow.metric s) f hf
    rw [← localPullMetric_subtype_val (A.flow.metric s) G.terminalRegularOpen]
    exact localPullMetric_comp (A.flow.metric s)
      (Subtype.val : G.terminalRegularOpen → (H.stage last).Carrier)
      (H.backwardSurvivorIncomingMap first last hle G)
      (isLocalDiffeomorph_subtype_val G.terminalRegularOpen)
      (H.backwardSurvivorIncomingMap_isLocalDiffeomorph first last hle G) hf
  change localPullMetric (scaleMetric q hq
    (H.backwardSurvivorIncomingMetric first last hle G
      (A.endpointTerminalLimitMetric (H.stage last)) s)) Ψ hΨ = _
  rw [hmetric, ← localPullMetric_scaleMetric]
  exact localPullMetric_comp _ f Ψ hf hΨ hΦ

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end

section

noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

private theorem exists_eventually_scalar_derivative_bounds_on_original_cap_window
    {D r : ℝ} (hrD : r < D + 1) {N : ℕ} (hN : 2 ≤ N)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ Cphys : ℝ, 0 < Cphys ∧
    ∀ (H : ℕ → ObservedHistory.{u}) (first last : ∀ i, Fin ((H i).eventCount + 1))
      (hle : ∀ i, first i ≤ last i) (time q : ℕ → ℝ) (hq : ∀ i, 0 < q i)
      (A : ∀ i, ((H i).stage (last i)).ClosedSlab ((H i).time (last i)) (time i)),
    let G := fun i => (A i).restrictIncoming le_rfl (A i).lt le_rfl
    let L := fun i => (A i).endpointTerminalLimitMetric ((H i).stage (last i))
    let age := fun i => q i * (time i - (H i).time (first i))
    ∀ (gflow : ∀ i, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        ((H i).backwardSurvivorIncomingDomain (first i) (last i) (hle i) (G i)))
      (Psi : ∀ i, DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D →
        (H i).backwardSurvivorIncomingDomain (first i) (last i) (hle i) (G i))
      (hPsi : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Psi i))
      (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)),
    (∀ i, IsSolutionOn (S i) (Analysis.TimeInterval.RealTimeInterval.closed 0 (age i)
          (by
            dsimp [age]
            exact mul_nonneg (hq i).le
              (sub_nonneg.mpr (((H i).time_strictMono.monotone (hle i)).trans (A i).lt.le))))) →
    (∀ i t, t ∈ Icc 0 (age i) → (S i).metric t = localPullMetric
      (scaleMetric (q i) (hq i) (gflow i ((H i).time (first i) + t / q i))) (Psi i) (hPsi i)) →
    (∀ i t, t ∈ Icc ((H i).time (last i)) (time i) →
      gflow i t = (H i).backwardSurvivorIncomingMetric (first i) (last i) (hle i) (G i) (L i) t) →
    (∀ i j, j ≤ 2 → ∀ t ∈ Icc 0 (age i), ∀ y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D, ‖y.val‖ ≤ r →
      curvDerivNormSq j ((S i).metric t) y ≤ B) →
    DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ r} N
      (fun i => (S i).metric (age i))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)) →
    ∀ᶠ i in atTop, ∀ y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D, ‖y.val‖ ≤ r →
      (∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Psi i y).val.val,
        |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) (Psi i y).val.val v)| ≤
          Cphys * (A i).flow.scalar (time i) (Psi i y).val.val *
            Real.sqrt ((A i).flow.scalar (time i) (Psi i y).val.val) *
            Real.sqrt (((A i).flow.metric (time i)).inner (Psi i y).val.val v v)) ∧
      |derivWithin (fun t => (A i).flow.scalar t (Psi i y).val.val) (Iic (time i)) (time i)| ≤
        Cphys * (A i).flow.scalar (time i) (Psi i y).val.val ^ 2 := by
  obtain ⟨Cphys,hCphys,hphysical⟩ :=
    Surgery.StandardCap.exists_eventually_relative_scalar_derivative_bounds_of_metric_cp_convergence hrD hN B hB
  refine ⟨Cphys,hCphys,?_⟩
  intro H first last hle time q hq A G L age gflow Psi hPsi S hS hmetric hlast hjets hconv
  have hage (i : ℕ) : 0 < age i :=
    mul_pos (hq i) (sub_pos.mpr (((H i).time_strictMono.monotone (hle i)).trans_lt (A i).lt))
  have hp := hphysical (fun i => Analysis.TimeInterval.RealTimeInterval.closed 0 (age i) (hage i).le) age hage S hS
    (fun _ => Subset.rfl) (fun _ => Subset.rfl) hjets hconv
    (fun i => (H i).backwardSurvivorIncomingDomain (first i) (last i) (hle i) (G i))
    gflow Psi hPsi q (fun i => (H i).time (first i)) hq hmetric
  filter_upwards [hp] with i hi y hy
  have hb := hi y hy
  have hclock : (H i).time (first i) + age i / q i = time i := by
    dsimp only [age]
    rw [mul_div_cancel_left₀ _ (hq i).ne']
    ring
  rw [hclock] at hb
  have hgradient := (H i).scalar_gradient_bound_closed_slab_endpoint_of_backwardSurvivorIncomingMetric
    (first i) (last i) (hle i) (A i) (gflow i (time i))
    (hlast i (time i) ⟨(A i).lt.le,le_rfl⟩) (Psi i y) hb.1
  have heq := (H i).scalar_eventually_eq_backwardSurvivorIncomingDomain_of_closed_slab_endpoint
    (first i) (last i) (hle i) (A i) (gflow i) (hlast i) (Psi i y)
  have htime := hb.2
  rw [heq.derivWithin_eq_of_mem (mem_Iic.mpr le_rfl),
    heq.eq_of_nhdsWithin (mem_Iic.mpr le_rfl)] at htime
  exact ⟨hgradient,htime⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end

section

noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

private theorem exists_eventually_scalar_derivative_bounds_on_captured_cap_ball
    {D R₀ R₁ R₂ C d r : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂) (hR₂D : R₂ < D + 1)
    (hC : 0 < C) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hR₀₁ : R₀ < R₁) (hinner : 2 * R₀ + d * Real.sqrt C < R₁ / 2)
    (houter : 2 * R₀ + (d + r) * Real.sqrt C ≤ R₂ / 2) {N : ℕ} (hN : 2 ≤ N)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ Cphys : ℝ, 0 < Cphys ∧
    ∀ (H : ℕ → ObservedHistory.{u}) (first last : ∀ i, Fin ((H i).eventCount + 1))
      (hle : ∀ i, first i ≤ last i) (time q : ℕ → ℝ) (hq : ∀ i, 0 < q i)
      (A : ∀ i, ((H i).stage (last i)).ClosedSlab ((H i).time (last i)) (time i)),
    let G := fun i => (A i).restrictIncoming le_rfl (A i).lt le_rfl
    let L := fun i => (A i).endpointTerminalLimitMetric ((H i).stage (last i))
    let age := fun i => q i * (time i - (H i).time (first i))
    ∀ (gflow : ∀ i, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        ((H i).backwardSurvivorIncomingDomain (first i) (last i) (hle i) (G i)))
      (Psi : ∀ i, DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D →
        (H i).backwardSurvivorIncomingDomain (first i) (last i) (hle i) (G i))
      (hPsi : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Psi i))
      (hPsiinj : ∀ i, Function.Injective (Psi i))
      (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)),
    (∀ i, IsSolutionOn (S i) (Analysis.TimeInterval.RealTimeInterval.closed 0 (age i)
          (by
            dsimp [age]
            exact mul_nonneg (hq i).le
              (sub_nonneg.mpr (((H i).time_strictMono.monotone (hle i)).trans (A i).lt.le))))) →
    (∀ i t, t ∈ Icc 0 (age i) → (S i).metric t = localPullMetric
      (scaleMetric (q i) (hq i) (gflow i ((H i).time (first i) + t / q i))) (Psi i) (hPsi i)) →
    (∀ i t, t ∈ Icc ((H i).time (last i)) (time i) →
      gflow i t = (H i).backwardSurvivorIncomingMetric (first i) (last i) (hle i) (G i) (L i) t) →
    (∀ i j, j ≤ 2 → ∀ t ∈ Icc 0 (age i), ∀ y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D, ‖y.val‖ ≤ R₂ →
      curvDerivNormSq j ((S i).metric t) y ≤ B) →
    DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ R₂} N
      (fun i => (S i).metric (age i))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)) →
    ∀ (Q : ℕ → ℝ), (∀ i, 0 < Q i) → (∀ i, q i ≤ C * Q i) →
    ∀ (u : ℕ → DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D), (∀ i, ‖(u i).val‖ ≤ R₀) →
    ∀ (x : ∀ i, ((H i).stage (last i)).Carrier),
    (∀ i, riemannianEDistOf ((A i).flow.metric (time i)) (Psi i (u i)).val.val (x i) ≤
      ENNReal.ofReal (d / Real.sqrt (Q i))) →
    ∀ᶠ i in atTop,
      (∃ y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D, ‖y.val‖ ≤ R₁ ∧ (Psi i y).val.val = x i) ∧
      ∀ z ∈ riemannianBallOf ((A i).flow.metric (time i)) (x i) (r / Real.sqrt (Q i)),
        (∃ y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D, ‖y.val‖ ≤ R₂ ∧ (Psi i y).val.val = z) ∧
        Nonempty (Surgery.Topology.BackwardPointTrace (H i) (first i) (last i) (hle i) z) ∧
        q i / 2 < (A i).flow.scalar (time i) z ∧
        (∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
          |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) z v)| ≤
            Cphys * (A i).flow.scalar (time i) z * Real.sqrt ((A i).flow.scalar (time i) z) *
              Real.sqrt (((A i).flow.metric (time i)).inner z v v)) ∧
        |derivWithin (fun t => (A i).flow.scalar t z) (Iic (time i)) (time i)| ≤
          Cphys * (A i).flow.scalar (time i) z ^ 2 := by
  obtain ⟨Cphys, hCphys, hbounds⟩ :=
    exists_eventually_scalar_derivative_bounds_on_original_cap_window hR₂D hN B hB
  refine ⟨Cphys, hCphys, ?_⟩
  intro H first last hle time q hq A G L age gflow Psi hPsi hPsiinj S hS hmetric hlast hjets hconv Q hQ hscale u hu x hnear
  have hb := hbounds H first last hle time q hq A gflow Psi hPsi S hS hmetric hlast hjets hconv
  let Phi (i : ℕ) : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D → ((H i).stage (last i)).Carrier :=
    fun y => (Psi i y).val.val
  have hambient (i : ℕ) := (H i).backwardSurvivorIncoming_ambient_localPullMetric
    (first i) (last i) (hle i) (A i) (Psi i) (hPsi i) (hPsiinj i) (q i) (hq i)
  let hPhi (i : ℕ) : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Phi i) :=
    (hambient i).choose
  have hinj (i : ℕ) : Function.Injective (Phi i) := (hambient i).choose_spec.1
  have hmet (i : ℕ) (y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :
      ((S i).metric (age i)).inner y v w =
        (scaleMetric (q i) (hq i) ((A i).flow.metric (time i))).inner (Phi i y)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i) y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i) y w) := by
    have hage : 0 ≤ age i :=
      mul_nonneg (hq i).le
        (sub_nonneg.mpr (((H i).time_strictMono.monotone (hle i)).trans (A i).lt.le))
    have hclock : (H i).time (first i) + age i / q i = time i := by
      dsimp only [age]
      rw [mul_div_cancel_left₀ _ (hq i).ne']
      ring
    rw [hmetric i (age i) ⟨hage, le_rfl⟩, hclock,
      hlast i (time i) ⟨(A i).lt.le, le_rfl⟩, (hambient i).choose_spec.2]
    exact localPullMetric_inner _ _ _ _ _ _
  have hquad := DifferentialGeometry.Geometry.Neck.eventually_window_scaled_metric_bounds_of_metric_cp_convergence hR₂D
    (fun i => (S i).metric (age i))
    (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)) hconv
    (fun i => (A i).flow.metric (time i)) q hq Phi (fun i y _ v => hmet i y v v)
  have hscalar := DifferentialGeometry.Geometry.Neck.eventually_half_lt_metricScalarAt_of_metric_cp_convergence
    hR₂D hN (fun i => (S i).metric (age i)) hconv
  filter_upwards [hb, hquad, hscalar] with i hi hqi hsi
  have hc := DifferentialGeometry.Geometry.Neck.window_exists_preimage_and_ball_subset_image_of_scaled_metric_bounds
    ((A i).flow.metric (time i)) hR₁ hR₁₂ hR₂D (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) (hq i) (hQ i) hC (hscale i) hd hr
    (Phi i) (hPhi i) (hinj i) (fun y hy v => (hqi y hy v).1)
    (fun y hy v => (hqi y hy v).2) (u i) (hu i) hR₀₁ (x i) (hnear i) hinner houter
  refine ⟨hc.1, ?_⟩
  intro z hz
  obtain ⟨y, hy, rfl⟩ := hc.2 hz
  have hscaled : (S i).metric (age i) =
      localPullMetric (scaleMetric (q i) (hq i) ((A i).flow.metric (time i)))
        (Phi i) (hPhi i) := by
    apply SmoothRiemannianMetric.ext_inner
    intro w v z
    exact (hmet i w v z).trans (localPullMetric_inner _ _ _ _ _ _).symm
  have hs := hsi y hy
  rw [hscaled, metricScalarAt_localPull, metricScalarAt_scaleMetric,
    ← div_eq_inv_mul] at hs
  have hpositive : q i / 2 < (A i).flow.scalar (time i) (Phi i y) := by
    have hh := (lt_div_iff₀ (hq i)).mp hs
    change q i / 2 < metricScalarAt ((A i).flow.metric (time i)) (Phi i y)
    linarith only [hh]
  exact ⟨⟨y, hy, rfl⟩, (Psi i y).val.property, hpositive, hi y hy⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end

section

noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem exists_uniform_scalar_derivative_bounds_on_balls_near_canonical_caps_of_vanishing_age
    (N : ℕ) (hN : 2 ≤ N) (D r eps : ℝ)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D)
    (Cscale d b : ℝ) (hCscale : 0 < Cscale)
    (hd : 0 ≤ d) (hb : 0 < b)
    (hcapture : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + (d + b) * Real.sqrt Cscale < r / 2) :
    ∃ C₀ Cphys : ℝ, 0 < C₀ ∧ 0 < Cphys ∧
      ∀ (C : ℝ≥0), ∃ (η ε₀ δ₀ : ℝ), 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ (H : ℕ → ObservedHistory.{u}) (event : ∀ i, Fin (H i).eventCount)
        (last : ∀ i, Fin ((H i).eventCount + 1)) (hle : ∀ i, (event i).succ ≤ last i)
        (time : ℕ → ℝ)
        (A : ∀ i, ((H i).stage (last i)).ClosedSlab ((H i).time (last i)) (time i)),
      (∀ i, (A i).flow.metric ((H i).time (last i)) = (H i).initialMetric (last i)) →
      ∀ (parameters : ℕ → Surgery.Topology.CutoffParameters)
        (records : ∀ i k, Surgery.Topology.GeometricCutoffRecord (H i) k (parameters i))
        (boundary : ∀ i, ((H i).event (event i)).RetainedBoundaryIndex),
      let cap := fun i => (records i (event i)).static (boundary i)
      let q := fun i => (cap i).neck.scale
      let age := fun i => q i * (time i - (H i).time (event i).succ)
      (∀ i, (cap i).hasCanonicalWindow) →
      (∀ i, D + 1 ≤ (parameters i).modelRadius) →
      (∀ i, max ⌈eps⁻¹⌉₊ N + 2 ≤ (parameters i).modelOrder) →
      (∀ i, (parameters i).modelAccuracy ≤ ε₀) →
      Tendsto (fun i => (parameters i).modelAccuracy) atTop (𝓝 0) →
      ∀ (q₀ a₀ : ℕ → ℝ), (∀ i, 0 < q₀ i) →
      (∀ i, q₀ i ≤ C₀ * q i) → (∀ i, 1 ≤ a₀ i * q i) →
      (∀ i x, Surgery.Topology.InFixedHamiltonIveyRegion ((H i).initialMetric 0) (a₀ i) x) →
      (∀ i x, -3 / a₀ i ≤ metricScalarAt ((H i).initialMetric 0) x) →
      (∀ i k, (event i).succ ≤ k.castSucc → k.succ ≤ last i →
        ∀ b, (records i k).delta b ≤ δ₀) →
      (∀ i k, (event i).succ ≤ k.castSucc → k.succ ≤ last i →
        ∀ x : ((H i).stage k.castSucc).Carrier,
        ∀ t ∈ Ioo ((H i).time k.castSucc) ((H i).time k.succ),
          q₀ i < ((H i).event k).incoming.flow.scalar t x →
          |derivWithin (fun v => ((H i).event k).incoming.flow.scalar v x) (Iic t) t| ≤
            C * ((H i).event k).incoming.flow.scalar t x ^ 2) →
      (∀ i x, ∀ t ∈ Ioo ((H i).time (last i)) (time i), q₀ i < (A i).flow.scalar t x →
        |derivWithin (fun v => (A i).flow.scalar v x) (Iic t) t| ≤ C * (A i).flow.scalar t x ^ 2) →
      (∀ i, age i ≤ η) → Tendsto age atTop (𝓝 0) →
      ∀ (z : ℕ → Topology.Manifold.ThreeBall) (x : ∀ i, ((H i).stage (last i)).Carrier)
        (trace : ∀ i, Surgery.Topology.BackwardPointTrace (H i) (event i).succ (last i) (hle i) (x i)),
      (∀ i, (trace i).point (event i).succ le_rfl (hle i) =
        (cap i).inclusion ((cap i).witness.cap (z i))) →
      ∀ (Q : ℕ → ℝ), (∀ i, 0 < Q i) → (∀ i, q i ≤ Cscale * Q i) →
      ∀ y : ∀ i, ((H i).stage (last i)).Carrier,
      (∀ i, riemannianEDistOf ((A i).flow.metric (time i)) (x i) (y i) ≤
        ENNReal.ofReal (d / Real.sqrt (Q i))) →
      ∀ᶠ i in atTop,
        Nonempty (Surgery.Topology.BackwardPointTrace (H i) (event i).succ (last i) (hle i) (y i)) ∧
        ∀ z ∈ riemannianBallOf ((A i).flow.metric (time i)) (y i) (b / Real.sqrt (Q i)),
          Nonempty (Surgery.Topology.BackwardPointTrace (H i) (event i).succ (last i) (hle i) z) ∧
          q i / 2 < (A i).flow.scalar (time i) z ∧
          (∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
            |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) z v)| ≤
              Cphys * (A i).flow.scalar (time i) z * Real.sqrt ((A i).flow.scalar (time i) z) *
                Real.sqrt (((A i).flow.metric (time i)).inner z v v)) ∧
          |derivWithin (fun t => (A i).flow.scalar t z) (Iic (time i)) (time i)| ≤
            Cphys * (A i).flow.scalar (time i) z ^ 2 := by
  obtain ⟨Rcap, hreserve, hRcap⟩ := exists_between
    (show 2 * (2 * DifferentialGeometry.Geometry.Neck.transitionEnd + (d + b) * Real.sqrt Cscale) < r by
      linarith only [hcapture])
  have hcapture' : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + (d + b) * Real.sqrt Cscale ≤ Rcap / 2 := by
    linarith only [hreserve]
  obtain ⟨C₀, B, Cderiv, hC₀, hB, hCderiv, huniform⟩ :=
    exists_uniform_canonical_cap_window_convergence_and_uniform_scalar_derivative_bounds_at_vanishing_age
      N D r eps heps hepssmall hr hfit
  have hRcapD : Rcap < D + 1 := by
    linarith only [hRcap, hr, hfit, inv_pos.mpr heps, DifferentialGeometry.Geometry.Neck.transitionEnd_pos]
  have hroot : 0 < Real.sqrt Cscale := Real.sqrt_pos.mpr hCscale
  have hinner : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + d * Real.sqrt Cscale < Rcap / 2 := by
    nlinarith only [hcapture', mul_pos hb hroot]
  have hcoreR : DifferentialGeometry.Geometry.Neck.transitionEnd < Rcap := by
    nlinarith only [hreserve, DifferentialGeometry.Geometry.Neck.transitionEnd_pos,
      mul_nonneg (add_nonneg hd hb.le) hroot.le]
  have hRpos : 0 < Rcap := DifferentialGeometry.Geometry.Neck.transitionEnd_pos.trans hcoreR
  obtain ⟨Cphys, hCphys, hphysical⟩ :=
    exists_eventually_scalar_derivative_bounds_on_captured_cap_ball hRpos le_rfl hRcapD
      hCscale hd hb.le hcoreR hinner hcapture' hN B (zero_le_one.trans hB)
  refine ⟨C₀, Cphys, hC₀, hCphys, ?_⟩
  intro C
  obtain ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, hproducer⟩ := huniform C
  refine ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro H event last hle time A hinit parameters records boundary cap q age
    hcanonical hmargin hm herror herrorlim q₀ a₀ hq₀ hqcap hacap hfixed hlower hδ hderiv hfinal
    hage hagelim z x trace hbirth Q hQ hscale y hnear
  let G i := (A i).restrictIncoming le_rfl (A i).lt le_rfl
  let L i := (A i).endpointTerminalLimitMetric ((H i).stage (last i))
  let x' (i : ℕ) : (G i).terminalRegularOpen := ⟨x i, by
    change x i ∈ (G i).terminalRegularRegion
    rw [(A i).terminalRegularRegion_eq_univ ((H i).stage (last i))]
    trivial⟩
  obtain ⟨x₀, delta, order, datum, w, hwscalar, hwmetric, u, Ξ, hΞ, gflow, hmargin', hpos, S,
    hu, hucap, hΞsmooth, hΞbirth, hΞpoint, hslabs, hlast, hS, hgram, hjets, hbounds, hzero,
    hmetric, hterminal, hconvergence, hmarked, hcaps⟩ :=
    hproducer H event last hle time G L hinit parameters records boundary hcanonical hmargin hm
      herror herrorlim q₀ a₀ hq₀ hqcap hacap hfixed hlower hδ hderiv hfinal hage hagelim z x' trace hbirth
  have hnear' (i : ℕ) :
      riemannianEDistOf ((A i).flow.metric (time i)) (Ξ i (u i)).val.val (y i) ≤
        ENNReal.ofReal (d / Real.sqrt (Q i)) := by
    have hpoint : (Ξ i (u i)).val.val = x i := congrArg Subtype.val (hΞpoint i)
    simpa only [hpoint] using hnear i
  have hresult := hphysical H (fun i => (event i).succ) last hle time q
    (fun i => (cap i).neck.scale_pos) A gflow Ξ hΞ
    (fun i => (hΞsmooth i).isEmbedding.injective) S hS (fun i t _ => hmetric i t) hlast
    (fun i j hj t ht w hw => hjets i j (hj.trans hN) t ht w (hw.trans hRcap.le))
    (hconvergence Rcap hRcap) Q hQ hscale u hu y hnear'
  filter_upwards [hresult] with i hi
  obtain ⟨w, hw, hwy⟩ := hi.1
  refine ⟨?_, fun z hz => (hi.2 z hz).2⟩
  rw [← hwy]
  exact (Ξ i w).val.property

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end

section

noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem exists_scalar_derivative_contact_exclusion_near_canonical_caps_of_vanishing_age
    (N : ℕ) (hN : 2 ≤ N) (D r eps : ℝ)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D)
    (Cscale d b : ℝ) (hCscale : 0 < Cscale)
    (hd : 0 ≤ d) (hb : 0 < b)
    (hcapture : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + (d + b) * Real.sqrt Cscale < r / 2) :
    ∃ C₀ : ℝ, ∃ C : ℝ≥0, 0 < C₀ ∧ 0 < C ∧
      ∃ (η ε₀ δ₀ : ℝ), 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ (H : ℕ → ObservedHistory.{u}) (event : ∀ i, Fin (H i).eventCount)
        (last : ∀ i, Fin ((H i).eventCount + 1)) (hle : ∀ i, (event i).succ ≤ last i)
        (time : ℕ → ℝ)
        (A : ∀ i, ((H i).stage (last i)).ClosedSlab ((H i).time (last i)) (time i)),
      (∀ i, (A i).flow.metric ((H i).time (last i)) = (H i).initialMetric (last i)) →
      ∀ (parameters : ℕ → Surgery.Topology.CutoffParameters)
        (records : ∀ i k, Surgery.Topology.GeometricCutoffRecord (H i) k (parameters i))
        (boundary : ∀ i, ((H i).event (event i)).RetainedBoundaryIndex),
      let cap := fun i => (records i (event i)).static (boundary i)
      let q := fun i => (cap i).neck.scale
      let age := fun i => q i * (time i - (H i).time (event i).succ)
      (∀ i, (cap i).hasCanonicalWindow) →
      (∀ i, D + 1 ≤ (parameters i).modelRadius) →
      (∀ i, max ⌈eps⁻¹⌉₊ N + 2 ≤ (parameters i).modelOrder) →
      (∀ i, (parameters i).modelAccuracy ≤ ε₀) →
      Tendsto (fun i => (parameters i).modelAccuracy) atTop (𝓝 0) →
      ∀ (q₀ a₀ : ℕ → ℝ), (∀ i, 0 < q₀ i) →
      (∀ i, q₀ i ≤ C₀ * q i) → (∀ i, 1 ≤ a₀ i * q i) →
      (∀ i x, Surgery.Topology.InFixedHamiltonIveyRegion ((H i).initialMetric 0) (a₀ i) x) →
      (∀ i x, -3 / a₀ i ≤ metricScalarAt ((H i).initialMetric 0) x) →
      (∀ i k, (event i).succ ≤ k.castSucc → k.succ ≤ last i →
        ∀ b, (records i k).delta b ≤ δ₀) →
      (∀ i k, (event i).succ ≤ k.castSucc → k.succ ≤ last i →
        ∀ x : ((H i).stage k.castSucc).Carrier,
        ∀ t ∈ Ioo ((H i).time k.castSucc) ((H i).time k.succ),
          q₀ i < ((H i).event k).incoming.flow.scalar t x →
          |derivWithin (fun v => ((H i).event k).incoming.flow.scalar v x) (Iic t) t| ≤
            C * ((H i).event k).incoming.flow.scalar t x ^ 2) →
      (∀ i x, ∀ t ∈ Ioo ((H i).time (last i)) (time i), q₀ i < (A i).flow.scalar t x →
        |derivWithin (fun v => (A i).flow.scalar v x) (Iic t) t| ≤ C * (A i).flow.scalar t x ^ 2) →
      (∀ i, age i ≤ η) → Tendsto age atTop (𝓝 0) →
      ∀ (z : ℕ → Topology.Manifold.ThreeBall) (x : ∀ i, ((H i).stage (last i)).Carrier)
        (trace : ∀ i, Surgery.Topology.BackwardPointTrace (H i) (event i).succ (last i) (hle i) (x i)),
      (∀ i, (trace i).point (event i).succ le_rfl (hle i) =
        (cap i).inclusion ((cap i).witness.cap (z i))) →
      ∀ (Q : ℕ → ℝ), (∀ i, 0 < Q i) → (∀ i, q i ≤ Cscale * Q i) →
      ∀ y : ∀ i, ((H i).stage (last i)).Carrier,
      (∀ i, riemannianEDistOf ((A i).flow.metric (time i)) (x i) (y i) ≤
        ENNReal.ofReal (d / Real.sqrt (Q i))) →
      (∀ i, (∃ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (y i), v ≠ 0 ∧
          C * (A i).flow.scalar (time i) (y i) * Real.sqrt ((A i).flow.scalar (time i) (y i)) *
              Real.sqrt (((A i).flow.metric (time i)).inner (y i) v v) ≤
            |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) (y i) v)|) ∨
        C * (A i).flow.scalar (time i) (y i) ^ 2 ≤
          |derivWithin (fun t => (A i).flow.scalar t (y i)) (Iic (time i)) (time i)|) → False := by
  obtain ⟨C₀, Cphys, hC₀, hCphys, hbound⟩ :=
    exists_uniform_scalar_derivative_bounds_on_balls_near_canonical_caps_of_vanishing_age
      N hN D r eps heps hepssmall hr hfit Cscale d b hCscale hd hb hcapture
  let C : ℝ≥0 := ⟨Cphys + 1, by positivity⟩
  have hC : 0 < C := by change 0 < Cphys + 1; positivity
  obtain ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, hmain⟩ := hbound C
  refine ⟨C₀, C, hC₀, hC, η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro H event last hle time A hinit parameters records boundary cap q age
    hcanonical hmargin hm herror herrorlim q₀ a₀ hq₀ hqcap hacap hfixed hlower hδ hderiv hfinal
    hage hagelim z x trace hbirth Q hQ hscale y hnear hfail
  have hevent := hmain H event last hle time A hinit parameters records boundary hcanonical
    hmargin hm herror herrorlim q₀ a₀ hq₀ hqcap hacap hfixed hlower hδ hderiv hfinal
    hage hagelim z x trace hbirth Q hQ hscale y hnear
  obtain ⟨i, hi⟩ := hevent.exists
  have hy : y i ∈ riemannianBallOf ((A i).flow.metric (time i)) (y i)
      (b / Real.sqrt (Q i)) := by
    change riemannianEDistOf ((A i).flow.metric (time i)) (y i) (y i) <
      ENNReal.ofReal (b / Real.sqrt (Q i))
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (div_pos hb (Real.sqrt_pos.mpr (hQ i)))
  have hpositive : 0 < (A i).flow.scalar (time i) (y i) :=
    (half_pos (cap i).neck.scale_pos).trans (hi.2 (y i) hy).2.1
  have hbounds := (hi.2 (y i) hy).2.2
  have hc : Cphys < (C : ℝ) := by
    change Cphys < Cphys + 1
    exact lt_add_of_pos_right _ zero_lt_one
  rcases hfail i with ⟨v, hvzero, hv⟩ | ht
  · have hpos : 0 < (A i).flow.scalar (time i) (y i) *
        Real.sqrt ((A i).flow.scalar (time i) (y i)) *
          Real.sqrt (((A i).flow.metric (time i)).inner (y i) v v) := by
      exact mul_pos (mul_pos hpositive (Real.sqrt_pos.mpr hpositive))
        (Real.sqrt_pos.mpr (((A i).flow.metric (time i)).pos (y i) v hvzero))
    have hlt := mul_lt_mul_of_pos_right hc hpos
    exact (not_lt_of_ge hv) ((hbounds.1 v).trans_lt (by
      simpa only [mul_assoc] using hlt))
  · have hlt := mul_lt_mul_of_pos_right hc (sq_pos_of_pos hpositive)
    exact (not_lt_of_ge ht) (hbounds.2.trans_lt hlt)

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end

section

noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

private theorem exists_uniform_scalar_derivative_bounds_on_original_cap_window :
    ∃ Cphys : ℝ, 0 < Cphys ∧ ∀ {D r : ℝ}, r < D + 1 → ∀ {N : ℕ}, 4 ≤ N →
    ∀ (H : ℕ → ObservedHistory.{u}) (first last : ∀ i, Fin ((H i).eventCount + 1))
      (hle : ∀ i, first i ≤ last i) (time q : ℕ → ℝ) (hq : ∀ i, 0 < q i)
      (A : ∀ i, ((H i).stage (last i)).ClosedSlab ((H i).time (last i)) (time i)),
    let G := fun i => (A i).restrictIncoming le_rfl (A i).lt le_rfl
    let L := fun i => (A i).endpointTerminalLimitMetric ((H i).stage (last i))
    let age := fun i => q i * (time i - (H i).time (first i))
    ∀ (gflow : ∀ i, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        ((H i).backwardSurvivorIncomingDomain (first i) (last i) (hle i) (G i)))
      (Psi : ∀ i, DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D →
        (H i).backwardSurvivorIncomingDomain (first i) (last i) (hle i) (G i))
      (hPsi : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Psi i))
      (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)),
    (∀ i, IsSolutionOn (S i) (Analysis.TimeInterval.RealTimeInterval.closed 0 (age i)
          (by
            dsimp [age]
            exact mul_nonneg (hq i).le
              (sub_nonneg.mpr (((H i).time_strictMono.monotone (hle i)).trans (A i).lt.le))))) →
    (∀ i t, t ∈ Icc 0 (age i) → (S i).metric t = localPullMetric
      (scaleMetric (q i) (hq i) (gflow i ((H i).time (first i) + t / q i))) (Psi i) (hPsi i)) →
    (∀ i t, t ∈ Icc ((H i).time (last i)) (time i) →
      gflow i t = (H i).backwardSurvivorIncomingMetric (first i) (last i) (hle i) (G i) (L i) t) →
    DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ r} N
      (fun i => (S i).metric (age i))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)) →
    ∀ᶠ i in atTop, ∀ y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D, ‖y.val‖ ≤ r →
      (∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Psi i y).val.val,
        |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) (Psi i y).val.val v)| ≤
          Cphys * (A i).flow.scalar (time i) (Psi i y).val.val *
            Real.sqrt ((A i).flow.scalar (time i) (Psi i y).val.val) *
            Real.sqrt (((A i).flow.metric (time i)).inner (Psi i y).val.val v v)) ∧
      |derivWithin (fun t => (A i).flow.scalar t (Psi i y).val.val) (Iic (time i)) (time i)| ≤
        Cphys * (A i).flow.scalar (time i) (Psi i y).val.val ^ 2 := by
  obtain ⟨Cphys,hCphys,hphysical⟩ :=
    Surgery.StandardCap.exists_uniform_relative_scalar_derivative_bounds_of_terminal_metric_cp_convergence
  refine ⟨Cphys,hCphys,?_⟩
  intro D r hrD N hN H first last hle time q hq A G L age gflow Psi hPsi S hS hmetric hlast hconv
  have hage (i : ℕ) : 0 < age i :=
    mul_pos (hq i) (sub_pos.mpr (((H i).time_strictMono.monotone (hle i)).trans_lt (A i).lt))
  have hp := hphysical hrD hN (fun i => Analysis.TimeInterval.RealTimeInterval.closed 0 (age i) (hage i).le) age hage S hS
    (fun _ => Subset.rfl) (fun _ => Subset.rfl) hconv
    (fun i => (H i).backwardSurvivorIncomingDomain (first i) (last i) (hle i) (G i))
    gflow Psi hPsi q (fun i => (H i).time (first i)) hq hmetric
  filter_upwards [hp] with i hi y hy
  have hb := hi y hy
  have hclock : (H i).time (first i) + age i / q i = time i := by
    dsimp only [age]
    rw [mul_div_cancel_left₀ _ (hq i).ne']
    ring
  rw [hclock] at hb
  have hgradient := (H i).scalar_gradient_bound_closed_slab_endpoint_of_backwardSurvivorIncomingMetric
    (first i) (last i) (hle i) (A i) (gflow i (time i))
    (hlast i (time i) ⟨(A i).lt.le,le_rfl⟩) (Psi i y) hb.1
  have heq := (H i).scalar_eventually_eq_backwardSurvivorIncomingDomain_of_closed_slab_endpoint
    (first i) (last i) (hle i) (A i) (gflow i) (hlast i) (Psi i y)
  have htime := hb.2
  rw [heq.derivWithin_eq_of_mem (mem_Iic.mpr le_rfl),
    heq.eq_of_nhdsWithin (mem_Iic.mpr le_rfl)] at htime
  exact ⟨hgradient,htime⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end

section

noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

private theorem exists_uniform_scalar_derivative_bounds_on_captured_cap_ball :
    ∃ Cphys : ℝ, 0 < Cphys ∧ ∀ {D R₀ R₁ R₂ C d r : ℝ},
    0 < R₁ → R₁ ≤ R₂ → R₂ < D + 1 → 0 < C → 0 ≤ d → 0 ≤ r →
    R₀ < R₁ → 2 * R₀ + d * Real.sqrt C < R₁ / 2 →
    2 * R₀ + (d + r) * Real.sqrt C ≤ R₂ / 2 → ∀ {N : ℕ}, 4 ≤ N →
    ∀ (H : ℕ → ObservedHistory.{u}) (first last : ∀ i, Fin ((H i).eventCount + 1))
      (hle : ∀ i, first i ≤ last i) (time q : ℕ → ℝ) (hq : ∀ i, 0 < q i)
      (A : ∀ i, ((H i).stage (last i)).ClosedSlab ((H i).time (last i)) (time i)),
    let G := fun i => (A i).restrictIncoming le_rfl (A i).lt le_rfl
    let L := fun i => (A i).endpointTerminalLimitMetric ((H i).stage (last i))
    let age := fun i => q i * (time i - (H i).time (first i))
    ∀ (gflow : ∀ i, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        ((H i).backwardSurvivorIncomingDomain (first i) (last i) (hle i) (G i)))
      (Psi : ∀ i, DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D →
        (H i).backwardSurvivorIncomingDomain (first i) (last i) (hle i) (G i))
      (hPsi : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Psi i))
      (hPsiinj : ∀ i, Function.Injective (Psi i))
      (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)),
    (∀ i, IsSolutionOn (S i) (Analysis.TimeInterval.RealTimeInterval.closed 0 (age i)
          (by
            dsimp [age]
            exact mul_nonneg (hq i).le
              (sub_nonneg.mpr (((H i).time_strictMono.monotone (hle i)).trans (A i).lt.le))))) →
    (∀ i t, t ∈ Icc 0 (age i) → (S i).metric t = localPullMetric
      (scaleMetric (q i) (hq i) (gflow i ((H i).time (first i) + t / q i))) (Psi i) (hPsi i)) →
    (∀ i t, t ∈ Icc ((H i).time (last i)) (time i) →
      gflow i t = (H i).backwardSurvivorIncomingMetric (first i) (last i) (hle i) (G i) (L i) t) →
    DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D | ‖y.val‖ ≤ R₂} N
      (fun i => (S i).metric (age i))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)) →
    ∀ (Q : ℕ → ℝ), (∀ i, 0 < Q i) → (∀ i, q i ≤ C * Q i) →
    ∀ (u : ℕ → DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D), (∀ i, ‖(u i).val‖ ≤ R₀) →
    ∀ (x : ∀ i, ((H i).stage (last i)).Carrier),
    (∀ i, riemannianEDistOf ((A i).flow.metric (time i)) (Psi i (u i)).val.val (x i) ≤
      ENNReal.ofReal (d / Real.sqrt (Q i))) →
    ∀ᶠ i in atTop,
      (∃ y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D, ‖y.val‖ ≤ R₁ ∧ (Psi i y).val.val = x i) ∧
      ∀ z ∈ riemannianBallOf ((A i).flow.metric (time i)) (x i) (r / Real.sqrt (Q i)),
        (∃ y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D, ‖y.val‖ ≤ R₂ ∧ (Psi i y).val.val = z) ∧
        Nonempty (Surgery.Topology.BackwardPointTrace (H i) (first i) (last i) (hle i) z) ∧
        q i / 2 < (A i).flow.scalar (time i) z ∧
        (∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
          |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) z v)| ≤
            Cphys * (A i).flow.scalar (time i) z * Real.sqrt ((A i).flow.scalar (time i) z) *
              Real.sqrt (((A i).flow.metric (time i)).inner z v v)) ∧
        |derivWithin (fun t => (A i).flow.scalar t z) (Iic (time i)) (time i)| ≤
          Cphys * (A i).flow.scalar (time i) z ^ 2 := by
  obtain ⟨Cphys, hCphys, hbounds⟩ :=
    exists_uniform_scalar_derivative_bounds_on_original_cap_window
  refine ⟨Cphys, hCphys, ?_⟩
  intro D R₀ R₁ R₂ C d r hR₁ hR₁₂ hR₂D hC hd hr hR₀₁ hinner houter N hN H first last hle time q hq A G L age gflow Psi hPsi hPsiinj S hS hmetric hlast hconv Q hQ hscale u hu x hnear
  have hb := hbounds hR₂D hN H first last hle time q hq A gflow Psi hPsi S hS hmetric hlast hconv
  let Phi (i : ℕ) : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D → ((H i).stage (last i)).Carrier :=
    fun y => (Psi i y).val.val
  have hambient (i : ℕ) := backwardSurvivorIncoming_ambient_localPullMetric (H i)
    (first i) (last i) (hle i) (A i) (Psi i) (hPsi i) (hPsiinj i) (q i) (hq i)
  let hPhi (i : ℕ) : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Phi i) :=
    (hambient i).choose
  have hinj (i : ℕ) : Function.Injective (Phi i) := (hambient i).choose_spec.1
  have hmet (i : ℕ) (y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :
      ((S i).metric (age i)).inner y v w =
        (scaleMetric (q i) (hq i) ((A i).flow.metric (time i))).inner (Phi i y)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i) y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Phi i) y w) := by
    have hage : 0 ≤ age i :=
      mul_nonneg (hq i).le
        (sub_nonneg.mpr (((H i).time_strictMono.monotone (hle i)).trans (A i).lt.le))
    have hclock : (H i).time (first i) + age i / q i = time i := by
      dsimp only [age]
      rw [mul_div_cancel_left₀ _ (hq i).ne']
      ring
    rw [hmetric i (age i) ⟨hage, le_rfl⟩, hclock,
      hlast i (time i) ⟨(A i).lt.le, le_rfl⟩, (hambient i).choose_spec.2]
    exact localPullMetric_inner _ _ _ _ _ _
  have hquad := DifferentialGeometry.Geometry.Neck.eventually_window_scaled_metric_bounds_of_metric_cp_convergence hR₂D
    (fun i => (S i).metric (age i))
    (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)) hconv
    (fun i => (A i).flow.metric (time i)) q hq Phi (fun i y _ v => hmet i y v v)
  have hscalar := DifferentialGeometry.Geometry.Neck.eventually_half_lt_metricScalarAt_of_metric_cp_convergence
    hR₂D (by omega : 2 ≤ N) (fun i => (S i).metric (age i)) hconv
  filter_upwards [hb, hquad, hscalar] with i hi hqi hsi
  have hc := DifferentialGeometry.Geometry.Neck.window_exists_preimage_and_ball_subset_image_of_scaled_metric_bounds
    ((A i).flow.metric (time i)) hR₁ hR₁₂ hR₂D (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) (hq i) (hQ i) hC (hscale i) hd hr
    (Phi i) (hPhi i) (hinj i) (fun y hy v => (hqi y hy v).1)
    (fun y hy v => (hqi y hy v).2) (u i) (hu i) hR₀₁ (x i) (hnear i) hinner houter
  refine ⟨hc.1, ?_⟩
  intro z hz
  obtain ⟨y, hy, rfl⟩ := hc.2 hz
  have hscaled : (S i).metric (age i) =
      localPullMetric (scaleMetric (q i) (hq i) ((A i).flow.metric (time i)))
        (Phi i) (hPhi i) := by
    apply SmoothRiemannianMetric.ext_inner
    intro w v z
    exact (hmet i w v z).trans (localPullMetric_inner _ _ _ _ _ _).symm
  have hs := hsi y hy
  rw [hscaled, metricScalarAt_localPull, metricScalarAt_scaleMetric,
    ← div_eq_inv_mul] at hs
  have hpositive : q i / 2 < (A i).flow.scalar (time i) (Phi i y) := by
    have hh := (lt_div_iff₀ (hq i)).mp hs
    change q i / 2 < metricScalarAt ((A i).flow.metric (time i)) (Phi i y)
    linarith only [hh]
  exact ⟨⟨y, hy, rfl⟩, (Psi i y).val.property, hpositive, hi y hy⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end

section

noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem exists_scalar_derivative_constant_on_balls_near_canonical_caps_of_vanishing_age :
    ∃ Cphys : ℝ, 0 < Cphys ∧ ∀ (N : ℕ), 4 ≤ N → ∀ (D r eps : ℝ),
    0 < eps → eps ≤ 1 / 1000 → DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r →
    64 * (r + eps⁻¹) < D → ∀ (Cscale d b : ℝ), 0 < Cscale → 0 ≤ d → 0 < b →
    2 * DifferentialGeometry.Geometry.Neck.transitionEnd + (d + b) * Real.sqrt Cscale < r / 2 →
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (C : ℝ≥0), ∃ (η ε₀ δ₀ : ℝ), 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ (H : ℕ → ObservedHistory.{u}) (event : ∀ i, Fin (H i).eventCount)
        (last : ∀ i, Fin ((H i).eventCount + 1)) (hle : ∀ i, (event i).succ ≤ last i)
        (time : ℕ → ℝ)
        (A : ∀ i, ((H i).stage (last i)).ClosedSlab ((H i).time (last i)) (time i)),
      (∀ i, (A i).flow.metric ((H i).time (last i)) = (H i).initialMetric (last i)) →
      ∀ (parameters : ℕ → Surgery.Topology.CutoffParameters)
        (records : ∀ i k, Surgery.Topology.GeometricCutoffRecord (H i) k (parameters i))
        (boundary : ∀ i, ((H i).event (event i)).RetainedBoundaryIndex),
      let cap := fun i => (records i (event i)).static (boundary i)
      let q := fun i => (cap i).neck.scale
      let age := fun i => q i * (time i - (H i).time (event i).succ)
      (∀ i, (cap i).hasCanonicalWindow) →
      (∀ i, D + 1 ≤ (parameters i).modelRadius) →
      (∀ i, max ⌈eps⁻¹⌉₊ N + 2 ≤ (parameters i).modelOrder) →
      (∀ i, (parameters i).modelAccuracy ≤ ε₀) →
      Tendsto (fun i => (parameters i).modelAccuracy) atTop (𝓝 0) →
      ∀ (q₀ a₀ : ℕ → ℝ), (∀ i, 0 < q₀ i) →
      (∀ i, q₀ i ≤ C₀ * q i) → (∀ i, 1 ≤ a₀ i * q i) →
      (∀ i x, Surgery.Topology.InFixedHamiltonIveyRegion ((H i).initialMetric 0) (a₀ i) x) →
      (∀ i x, -3 / a₀ i ≤ metricScalarAt ((H i).initialMetric 0) x) →
      (∀ i k, (event i).succ ≤ k.castSucc → k.succ ≤ last i →
        ∀ b, (records i k).delta b ≤ δ₀) →
      (∀ i k, (event i).succ ≤ k.castSucc → k.succ ≤ last i →
        ∀ x : ((H i).stage k.castSucc).Carrier,
        ∀ t ∈ Ioo ((H i).time k.castSucc) ((H i).time k.succ),
          q₀ i < ((H i).event k).incoming.flow.scalar t x →
          |derivWithin (fun v => ((H i).event k).incoming.flow.scalar v x) (Iic t) t| ≤
            C * ((H i).event k).incoming.flow.scalar t x ^ 2) →
      (∀ i x, ∀ t ∈ Ioo ((H i).time (last i)) (time i), q₀ i < (A i).flow.scalar t x →
        |derivWithin (fun v => (A i).flow.scalar v x) (Iic t) t| ≤ C * (A i).flow.scalar t x ^ 2) →
      (∀ i, age i ≤ η) → Tendsto age atTop (𝓝 0) →
      ∀ (z : ℕ → Topology.Manifold.ThreeBall) (x : ∀ i, ((H i).stage (last i)).Carrier)
        (trace : ∀ i, Surgery.Topology.BackwardPointTrace (H i) (event i).succ (last i) (hle i) (x i)),
      (∀ i, (trace i).point (event i).succ le_rfl (hle i) =
        (cap i).inclusion ((cap i).witness.cap (z i))) →
      ∀ (Q : ℕ → ℝ), (∀ i, 0 < Q i) → (∀ i, q i ≤ Cscale * Q i) →
      ∀ y : ∀ i, ((H i).stage (last i)).Carrier,
      (∀ i, riemannianEDistOf ((A i).flow.metric (time i)) (x i) (y i) ≤
        ENNReal.ofReal (d / Real.sqrt (Q i))) →
      ∀ᶠ i in atTop,
        Nonempty (Surgery.Topology.BackwardPointTrace (H i) (event i).succ (last i) (hle i) (y i)) ∧
        ∀ z ∈ riemannianBallOf ((A i).flow.metric (time i)) (y i) (b / Real.sqrt (Q i)),
          Nonempty (Surgery.Topology.BackwardPointTrace (H i) (event i).succ (last i) (hle i) z) ∧
          q i / 2 < (A i).flow.scalar (time i) z ∧
          (∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
            |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) z v)| ≤
              Cphys * (A i).flow.scalar (time i) z * Real.sqrt ((A i).flow.scalar (time i) z) *
                Real.sqrt (((A i).flow.metric (time i)).inner z v v)) ∧
          |derivWithin (fun t => (A i).flow.scalar t z) (Iic (time i)) (time i)| ≤
            Cphys * (A i).flow.scalar (time i) z ^ 2 := by
  obtain ⟨Cphys, hCphys, hphysical⟩ := exists_uniform_scalar_derivative_bounds_on_captured_cap_ball
  refine ⟨Cphys, hCphys, ?_⟩
  intro N hN D r eps heps hepssmall hr hfit Cscale d b hCscale hd hb hcapture
  obtain ⟨Rcap, hreserve, hRcap⟩ := exists_between
    (show 2 * (2 * DifferentialGeometry.Geometry.Neck.transitionEnd + (d + b) * Real.sqrt Cscale) < r by
      linarith only [hcapture])
  have hcapture' : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + (d + b) * Real.sqrt Cscale ≤ Rcap / 2 := by
    linarith only [hreserve]
  obtain ⟨C₀, B, Cderiv, hC₀, hB, hCderiv, huniform⟩ :=
    exists_uniform_canonical_cap_window_convergence_and_uniform_scalar_derivative_bounds_at_vanishing_age
      N D r eps heps hepssmall hr hfit
  have hRcapD : Rcap < D + 1 := by
    linarith only [hRcap, hr, hfit, inv_pos.mpr heps, DifferentialGeometry.Geometry.Neck.transitionEnd_pos]
  have hroot : 0 < Real.sqrt Cscale := Real.sqrt_pos.mpr hCscale
  have hinner : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + d * Real.sqrt Cscale < Rcap / 2 := by
    nlinarith only [hcapture', mul_pos hb hroot]
  have hcoreR : DifferentialGeometry.Geometry.Neck.transitionEnd < Rcap := by
    nlinarith only [hreserve, DifferentialGeometry.Geometry.Neck.transitionEnd_pos,
      mul_nonneg (add_nonneg hd hb.le) hroot.le]
  have hRpos : 0 < Rcap := DifferentialGeometry.Geometry.Neck.transitionEnd_pos.trans hcoreR
  have hphysical' := hphysical hRpos le_rfl hRcapD
    hCscale hd hb.le hcoreR hinner hcapture' hN
  refine ⟨C₀, hC₀, ?_⟩
  intro C
  obtain ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, hproducer⟩ := huniform C
  refine ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro H event last hle time A hinit parameters records boundary cap q age
    hcanonical hmargin hm herror herrorlim q₀ a₀ hq₀ hqcap hacap hfixed hlower hδ hderiv hfinal
    hage hagelim z x trace hbirth Q hQ hscale y hnear
  let G i := (A i).restrictIncoming le_rfl (A i).lt le_rfl
  let L i := (A i).endpointTerminalLimitMetric ((H i).stage (last i))
  let x' (i : ℕ) : (G i).terminalRegularOpen := ⟨x i, by
    change x i ∈ (G i).terminalRegularRegion
    rw [(A i).terminalRegularRegion_eq_univ ((H i).stage (last i))]
    trivial⟩
  obtain ⟨x₀, delta, order, datum, w, hwscalar, hwmetric, u, Ξ, hΞ, gflow, hmargin', hpos, S,
    hu, hucap, hΞsmooth, hΞbirth, hΞpoint, hslabs, hlast, hS, hgram, hjets, hbounds, hzero,
    hmetric, hterminal, hconvergence, hmarked, hcaps⟩ :=
    hproducer H event last hle time G L hinit parameters records boundary hcanonical hmargin hm
      herror herrorlim q₀ a₀ hq₀ hqcap hacap hfixed hlower hδ hderiv hfinal hage hagelim z x' trace hbirth
  have hnear' (i : ℕ) :
      riemannianEDistOf ((A i).flow.metric (time i)) (Ξ i (u i)).val.val (y i) ≤
        ENNReal.ofReal (d / Real.sqrt (Q i)) := by
    have hpoint : (Ξ i (u i)).val.val = x i := congrArg Subtype.val (hΞpoint i)
    simpa only [hpoint] using hnear i
  have hresult := hphysical' H (fun i => (event i).succ) last hle time q
    (fun i => (cap i).neck.scale_pos) A gflow Ξ hΞ
    (fun i => (hΞsmooth i).isEmbedding.injective) S hS (fun i t _ => hmetric i t) hlast
    (hconvergence Rcap hRcap) Q hQ hscale u hu y hnear'
  filter_upwards [hresult] with i hi
  obtain ⟨w, hw, hwy⟩ := hi.1
  refine ⟨?_, fun z hz => (hi.2 z hz).2⟩
  rw [← hwy]
  exact (Ξ i w).val.property

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end

section

noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem exists_uniform_scalar_derivative_contact_exclusion_near_canonical_caps :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (N : ℕ), 4 ≤ N → ∀ (D r eps : ℝ),
    0 < eps → eps ≤ 1 / 1000 → DifferentialGeometry.Geometry.Neck.transitionEnd + eps⁻¹ + 1 < r →
    64 * (r + eps⁻¹) < D → ∀ (Cscale d b : ℝ), 0 < Cscale → 0 ≤ d → 0 < b →
    2 * DifferentialGeometry.Geometry.Neck.transitionEnd + (d + b) * Real.sqrt Cscale < r / 2 →
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∃ (η ε₀ δ₀ : ℝ), 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ (H : ℕ → ObservedHistory.{u}) (event : ∀ i, Fin (H i).eventCount)
        (last : ∀ i, Fin ((H i).eventCount + 1)) (hle : ∀ i, (event i).succ ≤ last i)
        (time : ℕ → ℝ)
        (A : ∀ i, ((H i).stage (last i)).ClosedSlab ((H i).time (last i)) (time i)),
      (∀ i, (A i).flow.metric ((H i).time (last i)) = (H i).initialMetric (last i)) →
      ∀ (parameters : ℕ → Surgery.Topology.CutoffParameters)
        (records : ∀ i k, Surgery.Topology.GeometricCutoffRecord (H i) k (parameters i))
        (boundary : ∀ i, ((H i).event (event i)).RetainedBoundaryIndex),
      let cap := fun i => (records i (event i)).static (boundary i)
      let q := fun i => (cap i).neck.scale
      let age := fun i => q i * (time i - (H i).time (event i).succ)
      (∀ i, (cap i).hasCanonicalWindow) →
      (∀ i, D + 1 ≤ (parameters i).modelRadius) →
      (∀ i, max ⌈eps⁻¹⌉₊ N + 2 ≤ (parameters i).modelOrder) →
      (∀ i, (parameters i).modelAccuracy ≤ ε₀) →
      Tendsto (fun i => (parameters i).modelAccuracy) atTop (𝓝 0) →
      ∀ (q₀ a₀ : ℕ → ℝ), (∀ i, 0 < q₀ i) →
      (∀ i, q₀ i ≤ C₀ * q i) → (∀ i, 1 ≤ a₀ i * q i) →
      (∀ i x, Surgery.Topology.InFixedHamiltonIveyRegion ((H i).initialMetric 0) (a₀ i) x) →
      (∀ i x, -3 / a₀ i ≤ metricScalarAt ((H i).initialMetric 0) x) →
      (∀ i k, (event i).succ ≤ k.castSucc → k.succ ≤ last i →
        ∀ b, (records i k).delta b ≤ δ₀) →
      (∀ i k, (event i).succ ≤ k.castSucc → k.succ ≤ last i →
        ∀ x : ((H i).stage k.castSucc).Carrier,
        ∀ t ∈ Ioo ((H i).time k.castSucc) ((H i).time k.succ),
          q₀ i < ((H i).event k).incoming.flow.scalar t x →
          |derivWithin (fun v => ((H i).event k).incoming.flow.scalar v x) (Iic t) t| ≤
            C * ((H i).event k).incoming.flow.scalar t x ^ 2) →
      (∀ i x, ∀ t ∈ Ioo ((H i).time (last i)) (time i), q₀ i < (A i).flow.scalar t x →
        |derivWithin (fun v => (A i).flow.scalar v x) (Iic t) t| ≤ C * (A i).flow.scalar t x ^ 2) →
      (∀ i, age i ≤ η) → Tendsto age atTop (𝓝 0) →
      ∀ (z : ℕ → Topology.Manifold.ThreeBall) (x : ∀ i, ((H i).stage (last i)).Carrier)
        (trace : ∀ i, Surgery.Topology.BackwardPointTrace (H i) (event i).succ (last i) (hle i) (x i)),
      (∀ i, (trace i).point (event i).succ le_rfl (hle i) =
        (cap i).inclusion ((cap i).witness.cap (z i))) →
      ∀ (Q : ℕ → ℝ), (∀ i, 0 < Q i) → (∀ i, q i ≤ Cscale * Q i) →
      ∀ y : ∀ i, ((H i).stage (last i)).Carrier,
      (∀ i, riemannianEDistOf ((A i).flow.metric (time i)) (x i) (y i) ≤
        ENNReal.ofReal (d / Real.sqrt (Q i))) →
      (∀ i, (∃ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel (y i), v ≠ 0 ∧
          C * (A i).flow.scalar (time i) (y i) * Real.sqrt ((A i).flow.scalar (time i) (y i)) *
              Real.sqrt (((A i).flow.metric (time i)).inner (y i) v v) ≤
            |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((A i).flow.scalar (time i)) (y i) v)|) ∨
        C * (A i).flow.scalar (time i) (y i) ^ 2 ≤
          |derivWithin (fun t => (A i).flow.scalar t (y i)) (Iic (time i)) (time i)|) → False := by
  obtain ⟨Cphys, hCphys, hbound⟩ :=
    exists_scalar_derivative_constant_on_balls_near_canonical_caps_of_vanishing_age
  let C : ℝ≥0 := ⟨Cphys + 1, by positivity⟩
  have hC : 0 < C := by change 0 < Cphys + 1; positivity
  refine ⟨C, hC, ?_⟩
  intro N hN D r eps heps hepssmall hr hfit Cscale d b hCscale hd hb hcapture
  obtain ⟨C₀, hC₀, hbound'⟩ := hbound N hN D r eps heps hepssmall hr hfit
    Cscale d b hCscale hd hb hcapture
  obtain ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, hmain⟩ := hbound' C
  refine ⟨C₀, hC₀, η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro H event last hle time A hinit parameters records boundary cap q age
    hcanonical hmargin hm herror herrorlim q₀ a₀ hq₀ hqcap hacap hfixed hlower hδ hderiv hfinal
    hage hagelim z x trace hbirth Q hQ hscale y hnear hfail
  have hevent := hmain H event last hle time A hinit parameters records boundary hcanonical
    hmargin hm herror herrorlim q₀ a₀ hq₀ hqcap hacap hfixed hlower hδ hderiv hfinal
    hage hagelim z x trace hbirth Q hQ hscale y hnear
  obtain ⟨i, hi⟩ := hevent.exists
  have hy : y i ∈ riemannianBallOf ((A i).flow.metric (time i)) (y i)
      (b / Real.sqrt (Q i)) := by
    change riemannianEDistOf ((A i).flow.metric (time i)) (y i) (y i) <
      ENNReal.ofReal (b / Real.sqrt (Q i))
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (div_pos hb (Real.sqrt_pos.mpr (hQ i)))
  have hpositive : 0 < (A i).flow.scalar (time i) (y i) :=
    (half_pos (cap i).neck.scale_pos).trans (hi.2 (y i) hy).2.1
  have hbounds := (hi.2 (y i) hy).2.2
  have hc : Cphys < (C : ℝ) := by
    change Cphys < Cphys + 1
    exact lt_add_of_pos_right _ zero_lt_one
  rcases hfail i with ⟨v, hvzero, hv⟩ | ht
  · have hpos : 0 < (A i).flow.scalar (time i) (y i) *
        Real.sqrt ((A i).flow.scalar (time i) (y i)) *
          Real.sqrt (((A i).flow.metric (time i)).inner (y i) v v) := by
      exact mul_pos (mul_pos hpositive (Real.sqrt_pos.mpr hpositive))
        (Real.sqrt_pos.mpr (((A i).flow.metric (time i)).pos (y i) v hvzero))
    have hlt := mul_lt_mul_of_pos_right hc hpos
    exact (not_lt_of_ge hv) ((hbounds.1 v).trans_lt (by
      simpa only [mul_assoc] using hlt))
  · have hlt := mul_lt_mul_of_pos_right hc (sq_pos_of_pos hpositive)
    exact (not_lt_of_ge ht) (hbounds.2.trans_lt hlt)

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end
