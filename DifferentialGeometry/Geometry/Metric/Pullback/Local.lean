module

public import DifferentialGeometry.Geometry.Metric.Construction.Existence
public import DifferentialGeometry.Geometry.Metric.Pullback.Local.Defs
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
public import DifferentialGeometry.Geometry.Metric.Pullback.FinitePullbackMetric

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
  [FiniteDimensional Real F]
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H}
variable {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners Real F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N]

omit [FiniteDimensional ℝ F] in
theorem SmoothRiemannianMetric.pullbackOfImmersion_eq_pullback [T2Space M]
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (hf : ContMDiff I J ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    g.pullbackOfImmersion f hf hinj =
      Bundle.ContMDiffRiemannianMetric.pullback g f hf hinj le_rfl
        (by rw [ENat.coe_top_add_one]) := by
  apply _root_.DifferentialGeometry.SmoothRiemannianMetric.ext_inner
  intro x v w
  rfl

theorem localPullMetric_congr_fun {E E' H H' M M' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold J ∞ M'] (g : SmoothRiemannianMetric J M') {f f' : M → M'}
    (hf : IsLocalDiffeomorph I J ∞ f) (hf' : IsLocalDiffeomorph I J ∞ f') (h : f = f') :
    localPullMetric g f hf = localPullMetric g f' hf' := by
  cases h
  rfl

omit [FiniteDimensional ℝ F] in
theorem localPullMetric_eq_pullback [T2Space M]
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) :
    localPullMetric (I := I) (J := J) g f hf =
      Bundle.ContMDiffRiemannianMetric.pullback g f hf.contMDiff
        (fun x => by
          rw [← hf.mfderivToContinuousLinearEquiv_coe Local.infty_ne_zero]
          exact (hf.mfderivToContinuousLinearEquiv Local.infty_ne_zero x).injective)
        le_rfl (by rw [ENat.coe_top_add_one]) := by
  apply _root_.DifferentialGeometry.SmoothRiemannianMetric.ext_inner
  intro x v w
  rfl

@[simp]
theorem SmoothRiemannianMetric.pullbackOfImmersion_id [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    g.pullbackOfImmersion (id : M → M) contMDiff_id
      (fun x => by rw [mfderiv_id]; exact Function.injective_id) = g := by
  ext x v w
  rw [SmoothRiemannianMetric.pullbackOfImmersion_inner, mfderiv_id]
  rfl

theorem SmoothRiemannianMetric.pullbackOfImmersion_comp
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Type*} [TopologicalSpace K] {L : ModelWithCorners ℝ V K}
    {P : Type*} [TopologicalSpace P] [ChartedSpace K P] [IsManifold L ∞ P]
    [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric L P) (h : N → P) (f : M → N)
    (hh : ContMDiff J L ∞ h) (hf : ContMDiff I J ∞ f)
    (hhinj : ∀ x, Function.Injective (mfderiv J L h x))
    (hfinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    (g.pullbackOfImmersion h hh hhinj).pullbackOfImmersion f hf hfinj =
      g.pullbackOfImmersion (h ∘ f) (hh.comp hf)
        (fun x => by
          rw [mfderiv_comp x (hh.mdifferentiableAt Local.infty_ne_zero)
            (hf.mdifferentiableAt Local.infty_ne_zero)]
          exact (hhinj (f x)).comp (hfinj x)) := by
  ext x v w
  rw [SmoothRiemannianMetric.pullbackOfImmersion_inner,
    SmoothRiemannianMetric.pullbackOfImmersion_inner,
    SmoothRiemannianMetric.pullbackOfImmersion_inner,
    mfderiv_comp x (hh.mdifferentiableAt Local.infty_ne_zero)
      (hf.mdifferentiableAt Local.infty_ne_zero)]
  rfl

omit [FiniteDimensional ℝ F] in
theorem localPull_enorm
    [T2Space M]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (g : SmoothRiemannianMetric J N)
    (hEnorm : ∀ (y : N) (w : TangentSpace J y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f)
    (x : M) (v : TangentSpace I x) :
    letI : RiemannianBundle
        (fun y : M ↦ TangentSpace I y) :=
      ⟨(localPullMetric (I := I) (J := J) g f hf).toRiemannianMetric⟩
    ‖mfderiv I J f x v‖ₑ = ‖v‖ₑ := by
  let : RiemannianBundle
      (fun y : M ↦ TangentSpace I y) :=
    ⟨(localPullMetric (I := I) (J := J) g f hf).toRiemannianMetric⟩
  rw [hEnorm, ← ofReal_norm, norm_eq_sqrt_real_inner]
  have hsrc :
      (inner Real v v : Real) =
        (localPullMetric (I := I) (J := J) g f hf).inner x v v :=
    rfl
  rw [hsrc, localPullMetric_inner]

omit [FiniteDimensional ℝ F] in
theorem localPull_pathLen
    [T2Space M]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (g : SmoothRiemannianMetric J N)
    (hEnorm : ∀ (y : N) (w : TangentSpace J y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f)
    {γ : Real → M} {a b : Real}
    (hγ : ContMDiffOn 𝓘(Real, Real) I 1 γ (Set.Icc a b)) :
    letI : RiemannianBundle
        (fun y : M ↦ TangentSpace I y) :=
      ⟨(localPullMetric (I := I) (J := J) g f hf).toRiemannianMetric⟩
    Manifold.pathELength J (f ∘ γ) a b =
      Manifold.pathELength I γ a b := by
  let : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨(localPullMetric (I := I) (J := J) g f hf).toRiemannianMetric⟩
  apply Manifold.pathELength_comp_eq_of_enorm_mfderiv_eq f
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    exact ((hγ.mdifferentiableOn one_ne_zero) t ⟨ht.1.le, ht.2.le⟩).mdifferentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  · exact Filter.Eventually.of_forall
      (fun _ => hf.contMDiff.mdifferentiableAt (by decide))
  · exact Filter.Eventually.of_forall
      (fun t => localPull_enorm g hEnorm f hf (γ t) _)

theorem localPullMetric_subtype_val
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [T2Space U] :
    localPullMetric g (Subtype.val : U → M) (isLocalDiffeomorph_subtype_val U) =
      g.restrictOpen U := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner, SmoothRiemannianMetric.restrictOpen_inner,
    mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]

omit [FiniteDimensional ℝ F] in
theorem Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_localPullMetric
    [T2Space M]
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ = localPullMetric g Φ Φ.isLocalDiffeomorph := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, localPullMetric_inner]

end DifferentialGeometry
