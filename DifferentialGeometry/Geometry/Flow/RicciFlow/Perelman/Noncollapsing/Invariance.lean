module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Parabolic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.AllScales

public section


set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman

noncomputable section

open _root_.Bundle MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Family
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

namespace FlowMetricBall

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.setAt_timeShift (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (τ : Real)
    {t : D.FlowTime} {t' : (D.timeShift τ).FlowTime}
    (B : Noncollapsing.FlowMetricBall S t) (B' : Noncollapsing.FlowMetricBall (S.timeShift τ) t')
    (hcenter : B'.center = B.center) (hradius : B'.radius = B.radius) (s : Real) :
    B'.setAt s = B.setAt (s + τ) := by
  simp only [Noncollapsing.FlowMetricBall.setAt, hcenter, hradius, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_metric]

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.set_timeShift (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (τ : Real)
    {t : D.FlowTime} {t' : (D.timeShift τ).FlowTime} (ht : (t' : Real) + τ = (t : Real))
    (B : Noncollapsing.FlowMetricBall S t) (B' : Noncollapsing.FlowMetricBall (S.timeShift τ) t')
    (hcenter : B'.center = B.center) (hradius : B'.radius = B.radius) :
    B'.set = B.set := by
  change B'.setAt (t' : Real) = B.setAt (t : Real)
  rw [Noncollapsing.FlowMetricBall.setAt_timeShift (S := S) τ B B' hcenter hradius, ht]

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.rmNormSq_timeShift (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (τ s : Real) (x : M) :
    Noncollapsing.FlowMetricBall.rmNormSq (S.timeShift τ) s x = Noncollapsing.FlowMetricBall.rmNormSq S (s + τ) x :=
  rfl

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.isRmControlled_timeShift_iff (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (τ : Real)
    {t : D.FlowTime} {t' : (D.timeShift τ).FlowTime} (ht : (t' : Real) + τ = (t : Real))
    (B : Noncollapsing.FlowMetricBall S t) (B' : Noncollapsing.FlowMetricBall (S.timeShift τ) t')
    (hcenter : B'.center = B.center) (hradius : B'.radius = B.radius) :
    B'.IsRmControlled ↔ B.IsRmControlled := by
  have ht' : (t' : Real) = (t : Real) - τ := by linarith [ht]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro s hs
      have hs' : s - τ ∈ Set.Icc ((t' : Real) - B'.radius ^ 2) (t' : Real) := by
        rw [ht', hradius]
        exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      have hcar := h.1 hs'
      rw [Analysis.TimeInterval.RealTimeInterval.timeShift_carrier, Set.mem_ofPred_eq] at hcar
      simpa only [sub_add_cancel] using hcar
    · intro s hs x hx
      have hs' : s - τ ∈ Set.Icc ((t' : Real) - B'.radius ^ 2) (t' : Real) := by
        rw [ht', hradius]
        exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      have hx' : x ∈ B'.setAt (s - τ) := by
        rw [Noncollapsing.FlowMetricBall.setAt_timeShift (S := S) τ B B' hcenter hradius, sub_add_cancel]
        exact hx
      have hk := h.2 (s - τ) hs' x hx'
      simpa only [hradius, Noncollapsing.FlowMetricBall.rmNormSq_timeShift, sub_add_cancel] using hk
  · intro h
    refine ⟨?_, ?_⟩
    · intro s hs
      rw [Analysis.TimeInterval.RealTimeInterval.timeShift_carrier, Set.mem_ofPred_eq]
      have hs' : s + τ ∈ Set.Icc ((t : Real) - B.radius ^ 2) (t : Real) := by
        rw [ht', hradius] at hs
        exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      exact h.1 hs'
    · intro s hs x hx
      have hs' : s + τ ∈ Set.Icc ((t : Real) - B.radius ^ 2) (t : Real) := by
        rw [ht', hradius] at hs
        exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      have hx' : x ∈ B.setAt (s + τ) := by
        rw [← Noncollapsing.FlowMetricBall.setAt_timeShift (S := S) τ B B' hcenter hradius s]
        exact hx
      have hk := h.2 (s + τ) hs' x hx'
      simpa only [hradius, Noncollapsing.FlowMetricBall.rmNormSq_timeShift] using hk

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.isSpatiallyRmControlled_timeShift_iff (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ : Real) {t : D.FlowTime} {t' : (D.timeShift τ).FlowTime}
    (ht : (t' : Real) + τ = (t : Real))
    (B : Noncollapsing.FlowMetricBall S t) (B' : Noncollapsing.FlowMetricBall (S.timeShift τ) t')
    (hcenter : B'.center = B.center) (hradius : B'.radius = B.radius) :
    B'.IsSpatiallyRmControlled ↔ B.IsSpatiallyRmControlled := by
  have hset : B'.set = B.set := Noncollapsing.FlowMetricBall.set_timeShift (S := S) τ ht B B' hcenter hradius
  constructor
  · intro h x hx
    have hx' : x ∈ B'.set := by rwa [hset]
    have hk := h x hx'
    simpa only [hradius, Noncollapsing.FlowMetricBall.rmNormSq_timeShift, ht] using hk
  · intro h x hx
    have hx' : x ∈ B.set := by rwa [← hset]
    have hk := h x hx'
    simpa only [hradius, Noncollapsing.FlowMetricBall.rmNormSq_timeShift, ht] using hk

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.isParabolicallyRmControlled_timeShift_iff (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ : Real) {t : D.FlowTime} {t' : (D.timeShift τ).FlowTime}
    (ht : (t' : Real) + τ = (t : Real))
    (B : Noncollapsing.FlowMetricBall S t) (B' : Noncollapsing.FlowMetricBall (S.timeShift τ) t')
    (hcenter : B'.center = B.center) (hradius : B'.radius = B.radius) :
    B'.IsParabolicallyRmControlled ↔ B.IsParabolicallyRmControlled := by
  have ht' : (t' : Real) = (t : Real) - τ := by linarith [ht]
  have hset : B'.set = B.set := Noncollapsing.FlowMetricBall.set_timeShift (S := S) τ ht B B' hcenter hradius
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro s hs
      have hs' : s - τ ∈ Set.Icc ((t' : Real) - B'.radius ^ 2) (t' : Real) := by
        rw [ht', hradius]
        exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      have hcar := h.1 hs'
      rw [Analysis.TimeInterval.RealTimeInterval.timeShift_carrier, Set.mem_ofPred_eq] at hcar
      simpa only [sub_add_cancel] using hcar
    · intro s hs x hx
      have hs' : s - τ ∈ Set.Icc ((t' : Real) - B'.radius ^ 2) (t' : Real) := by
        rw [ht', hradius]
        exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      have hx' : x ∈ B'.set := by rwa [hset]
      have hk := h.2 (s - τ) hs' x hx'
      simpa only [hradius, Noncollapsing.FlowMetricBall.rmNormSq_timeShift, sub_add_cancel] using hk
  · intro h
    refine ⟨?_, ?_⟩
    · intro s hs
      rw [Analysis.TimeInterval.RealTimeInterval.timeShift_carrier, Set.mem_ofPred_eq]
      have hs' : s + τ ∈ Set.Icc ((t : Real) - B.radius ^ 2) (t : Real) := by
        rw [ht', hradius] at hs
        exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      exact h.1 hs'
    · intro s hs x hx
      have hs' : s + τ ∈ Set.Icc ((t : Real) - B.radius ^ 2) (t : Real) := by
        rw [ht', hradius] at hs
        exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      have hx' : x ∈ B.set := by rwa [← hset]
      have hk := h.2 (s + τ) hs' x hx'
      simpa only [hradius, Noncollapsing.FlowMetricBall.rmNormSq_timeShift] using hk

omit [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.isScalarControlled_timeShift_iff (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ : Real) {t : D.FlowTime} {t' : (D.timeShift τ).FlowTime}
    (ht : (t' : Real) + τ = (t : Real))
    (B : Noncollapsing.FlowMetricBall S t) (B' : Noncollapsing.FlowMetricBall (S.timeShift τ) t')
    (hcenter : B'.center = B.center) (hradius : B'.radius = B.radius) :
    B'.IsScalarControlled ↔ B.IsScalarControlled := by
  have hset : B'.set = B.set := Noncollapsing.FlowMetricBall.set_timeShift (S := S) τ ht B B' hcenter hradius
  constructor
  · intro h x hx
    have hx' : x ∈ B'.set := by rwa [hset]
    have hk := h x hx'
    simpa only [hradius, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_scalar, ht] using hk
  · intro h x hx
    have hx' : x ∈ B.set := by rwa [← hset]
    have hk := h x hx'
    simpa only [hradius, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_scalar, ht] using hk

theorem _root_.DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.isKappaNoncollapsed_timeShift_iff (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ : Real) {t : D.FlowTime} {t' : (D.timeShift τ).FlowTime}
    (ht : (t' : Real) + τ = (t : Real))
    (B : Noncollapsing.FlowMetricBall S t) (B' : Noncollapsing.FlowMetricBall (S.timeShift τ) t')
    (hcenter : B'.center = B.center) (hradius : B'.radius = B.radius) (kappa : Real) :
    B'.IsKappaNoncollapsed kappa ↔ B.IsKappaNoncollapsed kappa := by
  have hvol : B'.volume = B.volume := by
    unfold Noncollapsing.FlowMetricBall.volume
    have hm : (S.timeShift τ).metric (t' : Real) = S.metric (t : Real) := by
      rw [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_metric, ht]
    have hs : B'.set = B.set := Noncollapsing.FlowMetricBall.set_timeShift (S := S) τ ht B B' hcenter hradius
    rw [volumeMeasureOn_eq_metric, volumeMeasureOn_eq_metric, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric, hm, hs]
  simp only [Noncollapsing.FlowMetricBall.IsKappaNoncollapsed, hradius, hvol]

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.setAt_metric_eq (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {t : D.FlowTime}
    (B : Noncollapsing.FlowMetricBall S t) (B' : Noncollapsing.FlowMetricBall S' t)
    (hcenter : B'.center = B.center) (hradius : B'.radius = B.radius)
    (s : Real) (hmetric : S'.metric s = S.metric s) :
    B'.setAt s = B.setAt s := by
  simp only [Noncollapsing.FlowMetricBall.setAt, hcenter, hradius, hmetric]

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.isRmControlled_of_metric_eqOn (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {t : D.FlowTime} (B : Noncollapsing.FlowMetricBall S t) (B' : Noncollapsing.FlowMetricBall S' t)
    (hcenter : B'.center = B.center) (hradius : B'.radius = B.radius)
    (hmetric : ∀ s ∈ Set.Icc ((t : Real) - B.radius ^ 2) (t : Real),
      S'.metric s = S.metric s)
    (hB : B.IsRmControlled) : B'.IsRmControlled := by
  refine ⟨?_, ?_⟩
  · intro s hs
    exact hB.1 (by simpa only [hradius] using hs)
  · intro s hs x hx
    have hx' : x ∈ B.setAt s := by
      rw [← Noncollapsing.FlowMetricBall.setAt_metric_eq (S := S) (S' := S') B B' hcenter hradius s
        (hmetric s (by simpa only [hradius] using hs))]
      exact hx
    have hk := hB.2 s (by simpa only [hradius] using hs) x hx'
    simpa only [hradius, Noncollapsing.FlowMetricBall.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
      hmetric s (by simpa only [hradius] using hs)] using hk

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.isSpatiallyRmControlled_of_metric_eq (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {t : D.FlowTime} (B : Noncollapsing.FlowMetricBall S t) (B' : Noncollapsing.FlowMetricBall S' t)
    (hcenter : B'.center = B.center) (hradius : B'.radius = B.radius)
    (hmetric : S'.metric (t : Real) = S.metric (t : Real))
    (hB : B.IsSpatiallyRmControlled) : B'.IsSpatiallyRmControlled := by
  intro x hx
  have hx' : x ∈ B.set := by
    change x ∈ B.setAt (t : Real)
    rw [← Noncollapsing.FlowMetricBall.setAt_metric_eq (S := S) (S' := S') B B' hcenter hradius (t : Real) hmetric]
    exact hx
  have hk := hB x hx'
  simpa only [hradius, Noncollapsing.FlowMetricBall.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, hmetric] using hk

theorem _root_.DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.isKappaNoncollapsed_of_metric_eq (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {t : D.FlowTime} (B : Noncollapsing.FlowMetricBall S t) (B' : Noncollapsing.FlowMetricBall S' t)
    (hcenter : B'.center = B.center) (hradius : B'.radius = B.radius)
    (hmetric : S'.metric (t : Real) = S.metric (t : Real))
    (kappa : Real) (hB : B.IsKappaNoncollapsed kappa) : B'.IsKappaNoncollapsed kappa := by
  have hvol : B'.volume = B.volume := by
    unfold Noncollapsing.FlowMetricBall.volume
    have hs : B'.set = B.set := by
      change B'.setAt (t : Real) = B.setAt (t : Real)
      rw [Noncollapsing.FlowMetricBall.setAt_metric_eq (S := S) (S' := S') B B' hcenter hradius (t : Real) hmetric]
    rw [volumeMeasureOn_eq_metric, volumeMeasureOn_eq_metric, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric, hmetric, hs]
  simp only [Noncollapsing.FlowMetricBall.IsKappaNoncollapsed, hradius, hvol]
  exact hB

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.set_eq_riemannianBallOf (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {time : D.FlowTime}
    (B : Noncollapsing.FlowMetricBall S time) :
    B.set = riemannianBallOf (I := I) (S.metric (time : Real)) B.center B.radius :=
  rfl

theorem _root_.DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.volume_eq_riemannianVolumeMeasure (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {time : D.FlowTime} (B : Noncollapsing.FlowMetricBall S time) :
    B.volume = Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) (S.metric (time : Real))
      B.set := by
  unfold Noncollapsing.FlowMetricBall.volume
  rw [volumeMeasureOn_eq_metric, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric]

theorem _root_.DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.isKappaNoncollapsed_iff_volumeMeasure (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {time : D.FlowTime} (B : Noncollapsing.FlowMetricBall S time) (kappa : Real) :
    B.IsKappaNoncollapsed kappa ↔
      0 < kappa ∧ ENNReal.ofReal (kappa * B.radius ^ Module.finrank Real E) ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) (S.metric (time : Real)) B.set := by
  have hvol := Noncollapsing.FlowMetricBall.volume_eq_riemannianVolumeMeasure (S := S) B
  constructor
  · rintro ⟨hkappa, hle⟩
    refine ⟨hkappa, ?_⟩
    rw [← hvol, ENNReal.ofReal_mul hkappa.le, ENNReal.ofReal_pow B.radius_pos.le]
    exact hle
  · rintro ⟨hkappa, hle⟩
    refine ⟨hkappa, ?_⟩
    rw [hvol, ← ENNReal.ofReal_pow B.radius_pos.le, ← ENNReal.ofReal_mul hkappa.le]
    exact hle

theorem _root_.DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.isKappaNoncollapsed_iff_riemannianBallOf (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {time : D.FlowTime} (B : Noncollapsing.FlowMetricBall S time) (kappa : Real) :
    B.IsKappaNoncollapsed kappa ↔
      0 < kappa ∧ ENNReal.ofReal (kappa * B.radius ^ Module.finrank Real E) ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) (S.metric (time : Real))
          (riemannianBallOf (I := I) (S.metric (time : Real)) B.center B.radius) := by
  rw [Noncollapsing.FlowMetricBall.isKappaNoncollapsed_iff_volumeMeasure, Noncollapsing.FlowMetricBall.set_eq_riemannianBallOf]

end FlowMetricBall

theorem kappaNoncollapsedBelowScale_timeShift_iff (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ kappa rho : Real) :
    Noncollapsing.KappaNoncollapsedBelowScale (S.timeShift τ) (D.timeShift τ) kappa rho ↔
      Noncollapsing.KappaNoncollapsedBelowScale S D kappa rho := by
  constructor
  · intro h
    refine ⟨h.1, fun t B hr hB => ?_⟩
    let t' : (D.timeShift τ).FlowTime := ⟨(t : Real) - τ, by
      change (t : Real) - τ + τ ∈ D.carrier
      rw [sub_add_cancel]
      exact t.2⟩
    have ht : (t' : Real) + τ = (t : Real) := by dsimp only [t']; ring
    let B' : Noncollapsing.FlowMetricBall (S.timeShift τ) t' := ⟨B.center, B.radius, B.radius_pos⟩
    have hB' : B'.IsRmControlled :=
      (Noncollapsing.FlowMetricBall.isRmControlled_timeShift_iff (S := S) τ (ht := ht) (B := B) (B' := B')
        (hcenter := rfl) (hradius := rfl)).2 hB
    have hk := h.2 t' B' hr hB'
    exact (Noncollapsing.FlowMetricBall.isKappaNoncollapsed_timeShift_iff (S := S) τ (ht := ht) (B := B)
      (B' := B') (hcenter := rfl) (hradius := rfl) kappa).1 hk
  · intro h
    refine ⟨h.1, fun t B hr hB => ?_⟩
    let t' : D.FlowTime := ⟨(t : Real) + τ, t.2⟩
    have ht : (t : Real) + τ = (t' : Real) := rfl
    let B' : Noncollapsing.FlowMetricBall S t' := ⟨B.center, B.radius, B.radius_pos⟩
    have hB' : B'.IsRmControlled :=
      (Noncollapsing.FlowMetricBall.isRmControlled_timeShift_iff (S := S) τ (ht := ht) (B := B') (B' := B)
        (hcenter := rfl) (hradius := rfl)).1 hB
    have hk := h.2 t' B' hr hB'
    exact (Noncollapsing.FlowMetricBall.isKappaNoncollapsed_timeShift_iff (S := S) τ (ht := ht) (B := B')
      (B' := B) (hcenter := rfl) (hradius := rfl) kappa).2 hk

theorem noLocalCollapsing_timeShift_iff (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ rho : Real) :
    Noncollapsing.NoLocalCollapsing (S.timeShift τ) (D.timeShift τ) rho ↔ Noncollapsing.NoLocalCollapsing S D rho := by
  constructor
  · rintro ⟨kappa, hkappa, hbelow⟩
    exact ⟨kappa, hkappa,
      (kappaNoncollapsedBelowScale_timeShift_iff (S := S) τ kappa rho).1 hbelow⟩
  · rintro ⟨kappa, hkappa, hbelow⟩
    exact ⟨kappa, hkappa,
      (kappaNoncollapsedBelowScale_timeShift_iff (S := S) τ kappa rho).2 hbelow⟩

theorem kappaNoncollapsedOnAllScales_timeShift_iff (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ kappa : Real) :
    KappaNoncollapsedOnAllScales (S.timeShift τ) (D.timeShift τ) kappa ↔
      KappaNoncollapsedOnAllScales S D kappa := by
  constructor
  · intro h
    refine ⟨h.1, fun t B hB => ?_⟩
    let t' : (D.timeShift τ).FlowTime := ⟨(t : Real) - τ, by
      change (t : Real) - τ + τ ∈ D.carrier
      rw [sub_add_cancel]
      exact t.2⟩
    have ht : (t' : Real) + τ = (t : Real) := by dsimp only [t']; ring
    let B' : Noncollapsing.FlowMetricBall (S.timeShift τ) t' := ⟨B.center, B.radius, B.radius_pos⟩
    have hB' : B'.IsRmControlled :=
      (Noncollapsing.FlowMetricBall.isRmControlled_timeShift_iff (S := S) τ (ht := ht) (B := B) (B' := B')
        (hcenter := rfl) (hradius := rfl)).2 hB
    have hk := h.2 t' B' hB'
    exact (Noncollapsing.FlowMetricBall.isKappaNoncollapsed_timeShift_iff (S := S) τ (ht := ht) (B := B)
      (B' := B') (hcenter := rfl) (hradius := rfl) kappa).1 hk
  · intro h
    refine ⟨h.1, fun t B hB => ?_⟩
    let t' : D.FlowTime := ⟨(t : Real) + τ, t.2⟩
    have ht : (t : Real) + τ = (t' : Real) := rfl
    let B' : Noncollapsing.FlowMetricBall S t' := ⟨B.center, B.radius, B.radius_pos⟩
    have hB' : B'.IsRmControlled :=
      (Noncollapsing.FlowMetricBall.isRmControlled_timeShift_iff (S := S) τ (ht := ht) (B := B') (B' := B)
        (hcenter := rfl) (hradius := rfl)).1 hB
    have hk := h.2 t' B' hB'
    exact (Noncollapsing.FlowMetricBall.isKappaNoncollapsed_timeShift_iff (S := S) τ (ht := ht) (B := B')
      (B' := B) (hcenter := rfl) (hradius := rfl) kappa).2 hk

theorem spatiallyKappaNoncollapsedBelowScale_timeShift_iff
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (τ kappa rho : Real) :
    SpatiallyKappaNoncollapsedBelowScale (S.timeShift τ) (D.timeShift τ) kappa rho ↔
      SpatiallyKappaNoncollapsedBelowScale S D kappa rho := by
  constructor
  · intro h
    refine ⟨h.1, fun t B hr hB => ?_⟩
    let t' : (D.timeShift τ).FlowTime := ⟨(t : Real) - τ, by
      change (t : Real) - τ + τ ∈ D.carrier
      rw [sub_add_cancel]
      exact t.2⟩
    have ht : (t' : Real) + τ = (t : Real) := by dsimp only [t']; ring
    let B' : Noncollapsing.FlowMetricBall (S.timeShift τ) t' := ⟨B.center, B.radius, B.radius_pos⟩
    have hB' : B'.IsSpatiallyRmControlled :=
      (Noncollapsing.FlowMetricBall.isSpatiallyRmControlled_timeShift_iff (S := S) τ (ht := ht) (B := B)
        (B' := B') (hcenter := rfl) (hradius := rfl)).2 hB
    have hk := h.2 t' B' hr hB'
    exact (Noncollapsing.FlowMetricBall.isKappaNoncollapsed_timeShift_iff (S := S) τ (ht := ht) (B := B)
      (B' := B') (hcenter := rfl) (hradius := rfl) kappa).1 hk
  · intro h
    refine ⟨h.1, fun t B hr hB => ?_⟩
    let t' : D.FlowTime := ⟨(t : Real) + τ, t.2⟩
    have ht : (t : Real) + τ = (t' : Real) := rfl
    let B' : Noncollapsing.FlowMetricBall S t' := ⟨B.center, B.radius, B.radius_pos⟩
    have hB' : B'.IsSpatiallyRmControlled :=
      (Noncollapsing.FlowMetricBall.isSpatiallyRmControlled_timeShift_iff (S := S) τ (ht := ht) (B := B')
        (B' := B) (hcenter := rfl) (hradius := rfl)).1 hB
    have hk := h.2 t' B' hr hB'
    exact (Noncollapsing.FlowMetricBall.isKappaNoncollapsed_timeShift_iff (S := S) τ (ht := ht) (B := B')
      (B' := B) (hcenter := rfl) (hradius := rfl) kappa).2 hk

theorem spatialNoLocalCollapsing_timeShift_iff (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ rho : Real) :
    SpatialNoLocalCollapsing (S.timeShift τ) (D.timeShift τ) rho ↔ SpatialNoLocalCollapsing S D rho := by
  constructor
  · rintro ⟨kappa, hkappa, hbelow⟩
    exact ⟨kappa, hkappa,
      (spatiallyKappaNoncollapsedBelowScale_timeShift_iff (S := S) τ kappa rho).1 hbelow⟩
  · rintro ⟨kappa, hkappa, hbelow⟩
    exact ⟨kappa, hkappa,
      (spatiallyKappaNoncollapsedBelowScale_timeShift_iff (S := S) τ kappa rho).2 hbelow⟩

theorem parabolicallyKappaNoncollapsedBelowScale_timeShift_iff
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (τ kappa rho : Real) :
    ParabolicallyKappaNoncollapsedBelowScale (S.timeShift τ) (D.timeShift τ) kappa rho ↔
      ParabolicallyKappaNoncollapsedBelowScale S D kappa rho := by
  constructor
  · intro h
    refine ⟨h.1, fun t B hr hB => ?_⟩
    let t' : (D.timeShift τ).FlowTime := ⟨(t : Real) - τ, by
      change (t : Real) - τ + τ ∈ D.carrier
      rw [sub_add_cancel]
      exact t.2⟩
    have ht : (t' : Real) + τ = (t : Real) := by dsimp only [t']; ring
    let B' : Noncollapsing.FlowMetricBall (S.timeShift τ) t' := ⟨B.center, B.radius, B.radius_pos⟩
    have hB' : B'.IsParabolicallyRmControlled :=
      (Noncollapsing.FlowMetricBall.isParabolicallyRmControlled_timeShift_iff (S := S) τ (ht := ht) (B := B)
        (B' := B') (hcenter := rfl) (hradius := rfl)).2 hB
    have hk := h.2 t' B' hr hB'
    exact (Noncollapsing.FlowMetricBall.isKappaNoncollapsed_timeShift_iff (S := S) τ (ht := ht) (B := B)
      (B' := B') (hcenter := rfl) (hradius := rfl) kappa).1 hk
  · intro h
    refine ⟨h.1, fun t B hr hB => ?_⟩
    let t' : D.FlowTime := ⟨(t : Real) + τ, t.2⟩
    have ht : (t : Real) + τ = (t' : Real) := rfl
    let B' : Noncollapsing.FlowMetricBall S t' := ⟨B.center, B.radius, B.radius_pos⟩
    have hB' : B'.IsParabolicallyRmControlled :=
      (Noncollapsing.FlowMetricBall.isParabolicallyRmControlled_timeShift_iff (S := S) τ (ht := ht) (B := B')
        (B' := B) (hcenter := rfl) (hradius := rfl)).1 hB
    have hk := h.2 t' B' hr hB'
    exact (Noncollapsing.FlowMetricBall.isKappaNoncollapsed_timeShift_iff (S := S) τ (ht := ht) (B := B')
      (B' := B) (hcenter := rfl) (hradius := rfl) kappa).2 hk

theorem parabolicNoLocalCollapsing_timeShift_iff (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ rho : Real) :
    ParabolicNoLocalCollapsing (S.timeShift τ) (D.timeShift τ) rho ↔ ParabolicNoLocalCollapsing S D rho := by
  constructor
  · rintro ⟨kappa, hkappa, hbelow⟩
    exact ⟨kappa, hkappa,
      (parabolicallyKappaNoncollapsedBelowScale_timeShift_iff (S := S) τ kappa rho).1 hbelow⟩
  · rintro ⟨kappa, hkappa, hbelow⟩
    exact ⟨kappa, hkappa,
      (parabolicallyKappaNoncollapsedBelowScale_timeShift_iff (S := S) τ kappa rho).2 hbelow⟩

theorem stronglyScalarKappaNoncollapsedBelowScale_timeShift_iff
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (τ kappa rho : Real) :
    StronglyScalarKappaNoncollapsedBelowScale (S.timeShift τ) (D.timeShift τ) kappa rho ↔
      StronglyScalarKappaNoncollapsedBelowScale S D kappa rho := by
  constructor
  · intro h
    refine ⟨h.1, fun t B hr hsc B₂ hc₂ hr₂ => ?_⟩
    let t' : (D.timeShift τ).FlowTime := ⟨(t : Real) - τ, by
      change (t : Real) - τ + τ ∈ D.carrier
      rw [sub_add_cancel]
      exact t.2⟩
    have ht : (t' : Real) + τ = (t : Real) := by dsimp only [t']; ring
    let B' : Noncollapsing.FlowMetricBall (S.timeShift τ) t' := ⟨B.center, B.radius, B.radius_pos⟩
    let B₂' : Noncollapsing.FlowMetricBall (S.timeShift τ) t' := ⟨B₂.center, B₂.radius, B₂.radius_pos⟩
    have hsc' : B'.IsScalarControlled :=
      (Noncollapsing.FlowMetricBall.isScalarControlled_timeShift_iff (S := S) τ (ht := ht) (B := B) (B' := B')
        (hcenter := rfl) (hradius := rfl)).2 hsc
    have hk := h.2 t' B' hr hsc' B₂' hc₂ hr₂
    exact (Noncollapsing.FlowMetricBall.isKappaNoncollapsed_timeShift_iff (S := S) τ (ht := ht) (B := B₂)
      (B' := B₂') (hcenter := rfl) (hradius := rfl) kappa).1 hk
  · intro h
    refine ⟨h.1, fun t B hr hsc B₂ hc₂ hr₂ => ?_⟩
    let t' : D.FlowTime := ⟨(t : Real) + τ, t.2⟩
    have ht : (t : Real) + τ = (t' : Real) := rfl
    let B' : Noncollapsing.FlowMetricBall S t' := ⟨B.center, B.radius, B.radius_pos⟩
    let B₂' : Noncollapsing.FlowMetricBall S t' := ⟨B₂.center, B₂.radius, B₂.radius_pos⟩
    have hsc' : B'.IsScalarControlled :=
      (Noncollapsing.FlowMetricBall.isScalarControlled_timeShift_iff (S := S) τ (ht := ht) (B := B') (B' := B)
        (hcenter := rfl) (hradius := rfl)).1 hsc
    have hk := h.2 t' B' hr hsc' B₂' hc₂ hr₂
    exact (Noncollapsing.FlowMetricBall.isKappaNoncollapsed_timeShift_iff (S := S) τ (ht := ht) (B := B₂')
      (B' := B₂) (hcenter := rfl) (hradius := rfl) kappa).2 hk

theorem strongScalarNoLocalCollapsing_timeShift_iff (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ rho : Real) :
    StrongScalarNoLocalCollapsing (S.timeShift τ) (D.timeShift τ) rho ↔
      StrongScalarNoLocalCollapsing S D rho := by
  constructor
  · rintro ⟨kappa, hkappa, hbelow⟩
    exact ⟨kappa, hkappa,
      (stronglyScalarKappaNoncollapsedBelowScale_timeShift_iff (S := S) τ kappa rho).1 hbelow⟩
  · rintro ⟨kappa, hkappa, hbelow⟩
    exact ⟨kappa, hkappa,
      (stronglyScalarKappaNoncollapsedBelowScale_timeShift_iff (S := S) τ kappa rho).2 hbelow⟩

theorem kappaNoncollapsedBelowScale_of_metric_eqOn (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (kappa rho : Real) (h : Noncollapsing.KappaNoncollapsedBelowScale S D kappa rho)
    (hm : ∀ (t : D.FlowTime) (r : Real), 0 < r → r ≤ rho →
      ∀ s ∈ Set.Icc ((t : Real) - r ^ 2) (t : Real),
        S'.metric s = S.metric s) :
    Noncollapsing.KappaNoncollapsedBelowScale S' D kappa rho := by
  refine ⟨h.1, fun t B' hr hB' => ?_⟩
  let B : Noncollapsing.FlowMetricBall S t := ⟨B'.center, B'.radius, B'.radius_pos⟩
  have hB : B.IsRmControlled :=
    Noncollapsing.FlowMetricBall.isRmControlled_of_metric_eqOn (S := S') (S' := S) B' B rfl rfl
      (fun s hs => (hm t B'.radius B'.radius_pos hr s hs).symm) hB'
  have hk := h.2 t B hr hB
  exact Noncollapsing.FlowMetricBall.isKappaNoncollapsed_of_metric_eq (S := S) (S' := S') B B' rfl rfl
    (hm t B'.radius B'.radius_pos hr (t : Real)
      ⟨by linarith [sq_nonneg B'.radius], le_rfl⟩) kappa hk

theorem spatiallyKappaNoncollapsedBelowScale_of_metric_eqOn
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (kappa rho : Real) (h : SpatiallyKappaNoncollapsedBelowScale S D kappa rho)
    (hm : ∀ (t : D.FlowTime) (r : Real), 0 < r → r ≤ rho →
      S'.metric (t : Real) = S.metric (t : Real)) :
    SpatiallyKappaNoncollapsedBelowScale S' D kappa rho := by
  refine ⟨h.1, fun t B' hr hB' => ?_⟩
  let B : Noncollapsing.FlowMetricBall S t := ⟨B'.center, B'.radius, B'.radius_pos⟩
  have hB : B.IsSpatiallyRmControlled :=
    Noncollapsing.FlowMetricBall.isSpatiallyRmControlled_of_metric_eq (S := S') (S' := S) B' B rfl rfl
      (hm t B'.radius B'.radius_pos hr).symm hB'
  have hk := h.2 t B hr hB
  exact Noncollapsing.FlowMetricBall.isKappaNoncollapsed_of_metric_eq (S := S) (S' := S') B B' rfl rfl
    (hm t B'.radius B'.radius_pos hr) kappa hk

end

end DifferentialGeometry.RicciFlow.Perelman
