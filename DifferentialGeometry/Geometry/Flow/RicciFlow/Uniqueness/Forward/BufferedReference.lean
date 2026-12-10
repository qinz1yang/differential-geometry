module

public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciLower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Solution.DerivativeBounds
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.MetricContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.BoundedDensity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Data.InitialContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Energy.DensityBounds
public import DifferentialGeometry.Geometry.Metric.ModelChange
public import DifferentialGeometry.Topology.Manifold.ModelWithCorners

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle _root_.Manifold Filter Set DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open scoped _root_.Manifold ContDiff _root_.Topology

section InnerProductModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private theorem forward_unique_on_Ioo_of_complete_bounded_curvature_of_buffered_reference_of_innerProductSpace
    {D₁ D₂ : Analysis.TimeInterval.RealTimeInterval}
    (S₁ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (S₂ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS₁ : IsSolutionOn S₁ D₁) (hS₂ : IsSolutionOn S₂ D₂)
    {a₀ a b R₁ R₂ : ℝ} (hbuffer : a₀ < a) (hab : a < b)
    (hcarrier₁ : Icc a b ⊆ D₁.carrier)
    (hcarrier₂ : Icc a₀ b ⊆ D₂.carrier)
    (hregular₁ : Ioc a b ⊆ D₁.regular)
    (hregular₂ : Ioc a₀ b ⊆ D₂.regular)
    (hcomplete₂ : RiemannianMetricComplete (I := I) (S₂.metric a₀))
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hcurv₁ : ∀ t ∈ Icc a b, ∀ x : M,
      normSq0S (S₁.metric t) x 4 (S₁.rm04 t x) ≤ R₁)
    (hcurv₂ : ∀ t ∈ Icc a₀ b, ∀ x : M,
      normSq0S (S₂.metric t) x 4 (S₂.rm04 t x) ≤ R₂)
    (hinit : S₁.metric a = S₂.metric a) :
    ∀ t ∈ Ioo a b, S₁.metric t = S₂.metric t := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hsub : Icc a b ⊆ Icc a₀ b := fun _ ht => ⟨hbuffer.le.trans ht.1, ht.2⟩
  have hsubreg : Ioc a b ⊆ Ioc a₀ b := fun _ ht => ⟨hbuffer.trans ht.1, ht.2⟩
  have hcarrier₂' : Icc a b ⊆ D₂.carrier := hsub.trans hcarrier₂
  have hregular₂' : Ioc a b ⊆ D₂.regular := hsubreg.trans hregular₂
  have hric₂ : ∀ t ∈ Icc a₀ b, ∀ x : M, ∀ v : TangentSpace I x,
      |ricciTensor (S₂.metric t) x v v| ≤
        ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt R₂) *
          (S₂.metric t).inner x v v := by
    intro t ht x v
    exact DifferentialGeometry.Geometry.Metric.Family.ricci_quadratic_form_bound_of_solution_curvature_bound S₂ x v (hcurv₂ t ht x)
  have hcomplete₂a : RiemannianMetricComplete (I := I) (S₂.metric a) :=
    complete_of_ricBound S₂ hS₂ hcarrier₂ hregular₂ hric₂ hcomplete₂
      ⟨hbuffer.le, hab.le⟩
  have hcomplete₁ : RiemannianMetricComplete (I := I) (S₁.metric a) := by
    rw [hinit]
    exact hcomplete₂a
  obtain ⟨Λ₁, hΛ₁, heq₁⟩ :=
    exists_uniform_metric_equivalence_on_closed_interval_of_curvature_bound
      S₁ hS₁ hab hcarrier₁ (fun t ht => hregular₁ ⟨ht.1, ht.2.le⟩) hcurv₁
  obtain ⟨Λ₂, hΛ₂, heq₂⟩ :=
    exists_uniform_metric_equivalence_on_closed_interval_of_curvature_bound
      S₂ hS₂ hab hcarrier₂' (fun t ht => hregular₂' ⟨ht.1, ht.2.le⟩)
      (fun t ht => hcurv₂ t (hsub ht))
  have hC : 1 ≤ Λ₁ * Λ₂ := one_le_mul_of_one_le_of_one_le hΛ₁ hΛ₂
  have hequiv : ∀ t ∈ Ioo a b, ∀ x : M, ∀ v : TangentSpace I x,
      (Λ₁ * Λ₂)⁻¹ * (S₁.metric t).inner x v v ≤ (S₂.metric t).inner x v v ∧
        (S₂.metric t).inner x v v ≤ (Λ₁ * Λ₂) * (S₁.metric t).inner x v v := by
    intro t ht x v
    have heq₂' : MetricUniformEquivalentOn (I := I) univ
        (S₁.metric a) (S₂.metric t) Λ₂ := by
      rw [hinit]
      exact heq₂ t (Ioo_subset_Icc_self ht)
    exact ((DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOn_symm (heq₁ t (Ioo_subset_Icc_self ht))).trans
      heq₂').2 x (mem_univ x) v
  obtain ⟨B, _, hdensity⟩ := forwardUniqueDensity_uniform_bound_on_closed_interval
    S₁ S₂ hS₁ hS₂ hab hcarrier₁ hcarrier₂' hregular₁ hregular₂'
    hcomplete₁ hR₁ hR₂ hcurv₁ (fun t ht => hcurv₂ t (hsub ht)) hinit
  obtain ⟨D₁', D₂', _, _, hderiv₁, hderiv₂⟩ :=
    exists_uniform_curvature_first_second_derivative_bounds_on_slab S₂ hS₂
      hbuffer hab.le hcarrier₂ hregular₂ hcomplete₂ hR₂ hcurv₂
  have hjoint {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
      (hS : IsSolutionOn S D) (hr : Ioo a b ⊆ D.regular) :
      ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
            (I := I) (S.metric p.1) α p.2 i j)
          (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
    apply DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn
    intro p hp
    exact (hS.smoothMetric.metricCLMSmoothAt
      (D.regular_isOpen.mem_nhds (hr hp.1))).contMDiffWithinAt
  have hpde {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
      (hS : IsSolutionOn S D) (hr : Ioo a b ⊆ D.regular) :
      ∀ t ∈ Ioo a b, ∀ x : M, ∀ v w : TangentSpace I x,
        HasDerivWithinAt (fun s : ℝ => (S.metric s).inner x v w)
          (-2 * ricciTensor (S.metric t) x v w) (Ici a) t := by
    intro t ht x v w
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using
      (metricDerivAt S hS ⟨t, hr ht⟩ x v w).hasDerivWithinAt (s := Ici a)
  have hr₁ : Ioo a b ⊆ D₁.regular := fun t ht => hregular₁ ⟨ht.1, ht.2.le⟩
  have hr₂ : Ioo a b ⊆ D₂.regular := fun t ht => hregular₂' ⟨ht.1, ht.2.le⟩
  obtain ⟨q, hq, hRic⟩ := DifferentialGeometry.Geometry.Comparison.BonnetMyers.exists_ricciBoundedBelow_of_normSqRm_le
    (S₁.metric a) (hcurv₁ a (left_mem_Icc.mpr hab.le))
  have hzero : ∀ x : M,
      Tendsto (fun t => forwardUniqueDensity S₁.metric S₂.metric t x)
        (𝓝[>] a) (𝓝 0) := by
    intro x
    simpa only [nhdsWithin_Ioo_eq_nhdsGT hab] using
      tendsto_forwardUniqueDensity_zero_of_complete_bounded_curvature
        S₁ S₂ hS₁ hS₂ hab hcarrier₁ hcarrier₂' hregular₁ hregular₂'
        hcomplete₁ hR₁ hR₂ hcurv₁ (fun t ht => hcurv₂ t (hsub ht)) hinit x
  exact forward_unique_on_Ioo_of_uniform_bounds_of_bounded_density_tendsto_zero
    S₁.metric S₂.metric hab (hjoint S₁ hS₁ hr₁) (hjoint S₂ hS₂ hr₂)
    (hpde S₁ hS₁ hr₁) (hpde S₂ hS₂ hr₂) hC hequiv
    (fun t ht => hcurv₁ t (Ioo_subset_Icc_self ht))
    (fun t ht => hcurv₂ t (hsub (Ioo_subset_Icc_self ht)))
    (fun t ht => hderiv₁ t (Ioo_subset_Icc_self ht))
    (fun t ht => hderiv₂ t (Ioo_subset_Icc_self ht))
    (S₁.metric a) hcomplete₁ (Classical.arbitrary M) hq hΛ₁ hRic
    (fun t ht x v => (heq₁ t (Ioo_subset_Icc_self ht)).2 x (mem_univ x) v)
    (fun t ht => hdensity t (Ioo_subset_Icc_self ht)) hzero

private theorem forward_unique_on_Icc_of_buffered_reference_innerProductSpace
    {D₁ D₂ : Analysis.TimeInterval.RealTimeInterval}
    (S₁ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (S₂ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS₁ : IsSolutionOn S₁ D₁) (hS₂ : IsSolutionOn S₂ D₂)
    {a₀ a b R₁ R₂ : ℝ} (hbuffer : a₀ < a) (hab : a < b)
    (hcarrier₁ : Icc a b ⊆ D₁.carrier)
    (hcarrier₂ : Icc a₀ b ⊆ D₂.carrier)
    (hregular₁ : Ioo a b ⊆ D₁.regular)
    (hregular₂ : Ioo a₀ b ⊆ D₂.regular)
    (hcomplete₂ : RiemannianMetricComplete (I := I) (S₂.metric a₀))
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hcurv₁ : ∀ t ∈ Icc a b, ∀ x : M,
      normSq0S (S₁.metric t) x 4 (S₁.rm04 t x) ≤ R₁)
    (hcurv₂ : ∀ t ∈ Icc a₀ b, ∀ x : M,
      normSq0S (S₂.metric t) x 4 (S₂.rm04 t x) ≤ R₂)
    (hinit : S₁.metric a = S₂.metric a) :
    ∀ t ∈ Icc a b, S₁.metric t = S₂.metric t := by
  apply solution_metric_eqOn_Icc_of_eqOn_Ico S₁ S₂ hS₁ hS₂ hab hcarrier₁
    (fun t ht => hcarrier₂ ⟨hbuffer.le.trans ht.1, ht.2⟩)
  intro t ht
  rcases ht.1.eq_or_lt with hat | hat
  · subst t
    exact hinit
  obtain ⟨c, htc, hcb⟩ := exists_between ht.2
  have hac : a < c := hat.trans htc
  exact forward_unique_on_Ioo_of_complete_bounded_curvature_of_buffered_reference_of_innerProductSpace
    S₁ S₂ hS₁ hS₂ hbuffer hac
    (fun s hs => hcarrier₁ ⟨hs.1, hs.2.trans hcb.le⟩)
    (fun s hs => hcarrier₂ ⟨hs.1, hs.2.trans hcb.le⟩)
    (fun s hs => hregular₁ ⟨hs.1, hs.2.trans_lt hcb⟩)
    (fun s hs => hregular₂ ⟨hs.1, hs.2.trans_lt hcb⟩)
    hcomplete₂ hR₁ hR₂
    (fun s hs => hcurv₁ s ⟨hs.1, hs.2.trans hcb.le⟩)
    (fun s hs => hcurv₂ s ⟨hs.1, hs.2.trans hcb.le⟩) hinit t ⟨hat, htc⟩

end InnerProductModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem forward_unique_on_closed_slab_of_complete_bounded_curvature_of_buffered_reference
    {D₁ D₂ : Analysis.TimeInterval.RealTimeInterval}
    (S₁ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (S₂ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS₁ : IsSolutionOn S₁ D₁) (hS₂ : IsSolutionOn S₂ D₂)
    {a₀ a b R₁ R₂ : ℝ} (hbuffer : a₀ < a) (hab : a < b)
    (hcarrier₁ : Icc a b ⊆ D₁.carrier)
    (hcarrier₂ : Icc a₀ b ⊆ D₂.carrier)
    (hregular₁ : Ioo a b ⊆ D₁.regular)
    (hregular₂ : Ioo a₀ b ⊆ D₂.regular)
    (hcomplete₂ : RiemannianMetricComplete (I := I) (S₂.metric a₀))
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hcurv₁ : ∀ t ∈ Icc a b, ∀ x : M,
      normSq0S (S₁.metric t) x 4 (S₁.rm04 t x) ≤ R₁)
    (hcurv₂ : ∀ t ∈ Icc a₀ b, ∀ x : M,
      normSq0S (S₂.metric t) x 4 (S₂.rm04 t x) ≤ R₂)
    (hinit : S₁.metric a = S₂.metric a) :
    ∀ t ∈ Icc a b, S₁.metric t = S₂.metric t := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm
  let J := I.transContinuousLinearEquiv e
  let Φ := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e
  let U₁ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := M) := S₁.pullback Φ.symm
  let U₂ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := M) := S₂.pullback Φ.symm
  have hU₁ : IsSolutionOn U₁ D₁ := hS₁.pullback S₁ Φ.symm
  have hU₂ : IsSolutionOn U₂ D₂ := hS₂.pullback S₂ Φ.symm
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
    ⟨by simpa using (NeZero.ne (Module.finrank ℝ E))⟩
  have hcompleteU : RiemannianMetricComplete (I := J) (U₂.metric a₀) :=
    RiemannianMetricComplete.pullbackCross (S₂.metric a₀) Φ.symm hcomplete₂
  have hcurv_trans (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
      {K : Set ℝ} {R : ℝ}
      (hc : ∀ t ∈ K, ∀ x : M,
        normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ R) :
      ∀ t ∈ K, ∀ x : M,
        normSq0S (I := J) ((S.pullback Φ.symm).metric t) x 4
          ((S.pullback Φ.symm).rm04 t x) ≤ R := by
    intro t ht x
    change normSq0S (I := J) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) Φ.symm)
      x 4 (metricRm04At (I := J)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) Φ.symm) x) ≤ R
    rw [DifferentialGeometry.Geometry.Metric.Convergence.Naturality.riemannNormSq_cross]
    exact hc t ht (Φ.symm x)
  have hinitU : U₁.metric a = U₂.metric a := by
    change DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S₁.metric a) Φ.symm =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S₂.metric a) Φ.symm
    rw [hinit]
  have heq := forward_unique_on_Icc_of_buffered_reference_innerProductSpace
    U₁ U₂ hU₁ hU₂ hbuffer hab hcarrier₁ hcarrier₂ hregular₁ hregular₂
    hcompleteU hR₁ hR₂ (hcurv_trans S₁ hcurv₁) (hcurv_trans S₂ hcurv₂) hinitU
  intro t ht
  have hpull := congrArg (fun g : SmoothRiemannianMetric J M =>
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ) (heq t ht)
  change DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross ((S₁.metric t).transContinuousLinearEquiv e) Φ =
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross ((S₂.metric t).transContinuousLinearEquiv e) Φ at hpull
  exact (SmoothRiemannianMetric.pullback_transContinuousLinearEquiv (S₁.metric t) e).symm.trans
    (hpull.trans (SmoothRiemannianMetric.pullback_transContinuousLinearEquiv (S₂.metric t) e))

theorem forward_unique_on_Ioo_of_complete_bounded_curvature_of_buffered_reference
    {D₁ D₂ : Analysis.TimeInterval.RealTimeInterval}
    (S₁ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (S₂ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS₁ : IsSolutionOn S₁ D₁) (hS₂ : IsSolutionOn S₂ D₂)
    {a₀ a b R₁ R₂ : ℝ} (hbuffer : a₀ < a) (hab : a < b)
    (hcarrier₁ : Icc a b ⊆ D₁.carrier)
    (hcarrier₂ : Icc a₀ b ⊆ D₂.carrier)
    (hregular₁ : Ioo a b ⊆ D₁.regular)
    (hregular₂ : Ioo a₀ b ⊆ D₂.regular)
    (hcomplete₂ : RiemannianMetricComplete (I := I) (S₂.metric a₀))
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hcurv₁ : ∀ t ∈ Icc a b, ∀ x : M,
      normSq0S (S₁.metric t) x 4 (S₁.rm04 t x) ≤ R₁)
    (hcurv₂ : ∀ t ∈ Icc a₀ b, ∀ x : M,
      normSq0S (S₂.metric t) x 4 (S₂.rm04 t x) ≤ R₂)
    (hinit : S₁.metric a = S₂.metric a) :
    ∀ t ∈ Ioo a b, S₁.metric t = S₂.metric t := by
  have heq := forward_unique_on_closed_slab_of_complete_bounded_curvature_of_buffered_reference
    S₁ S₂ hS₁ hS₂ hbuffer hab hcarrier₁ hcarrier₂
    hregular₁ hregular₂ hcomplete₂ hR₁ hR₂ hcurv₁ hcurv₂ hinit
  exact fun t ht => heq t (Ioo_subset_Icc_self ht)

end DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem forward_unique_on_closedOpen_of_complete_bounded_curvature_of_buffered_reference
    {D : Analysis.TimeInterval.RealTimeInterval} {a b s c R : ℝ} (hsc : s < c)
    (U : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hU : IsSolutionOn U (Analysis.TimeInterval.RealTimeInterval.closedOpen s c hsc)) (hS : IsSolutionOn S D)
    (hs : s ∈ Ioo a b) (hcb : c < b)
    (hregular : Ioo a b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Ioo a b, RiemannianMetricComplete (S.metric t))
    (hbound : ∀ u v, a < u → u < v → v < b →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc u v, ∀ x : M,
        normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ C)
    (hR : 0 ≤ R)
    (hUbound : ∀ t ∈ Ico s c, ∀ x : M,
      normSq0S (U.metric t) x 4 (U.rm04 t x) ≤ R)
    (hinit : U.metric s = S.metric s) :
    ∀ t ∈ Ico s c, U.metric t = S.metric t := by
  obtain ⟨r, har, hrs⟩ := exists_between hs.1
  intro t ht
  obtain ⟨v, htv, hvc⟩ := exists_between ht.2
  have hsv : s < v := ht.1.trans_lt htv
  have hvb : v < b := hvc.trans hcb
  obtain ⟨C, hC, hcurv⟩ := hbound r v har (hrs.trans hsv) hvb
  have hsub : Icc r v ⊆ Ioo a b := fun q hq =>
    ⟨har.trans_le hq.1, hq.2.trans_lt hvb⟩
  exact forward_unique_on_closed_slab_of_complete_bounded_curvature_of_buffered_reference
    U S hU hS hrs hsv
    (fun q hq => ⟨hq.1, hq.2.trans_lt hvc⟩)
    (fun q hq => D.regular_subset (hregular (hsub hq)))
    (fun q hq => ⟨hq.1, hq.2.trans hvc⟩)
    (fun q hq => hregular (hsub (Ioo_subset_Icc_self hq)))
    (hcomplete r ⟨har, hrs.trans hs.2⟩) hR hC
    (fun q hq => hUbound q ⟨hq.1, hq.2.trans_lt hvc⟩)
    hcurv hinit t ⟨ht.1, htv.le⟩

end DifferentialGeometry.RicciFlow
