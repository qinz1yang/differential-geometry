module

public import DifferentialGeometry.Geometry.Geodesic.InjectivityRadius

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Geodesic.Naturality

open DifferentialGeometry.Geometry.Geodesic.Equation.MetricSpray (raisedKoszulOp)
open DifferentialGeometry.Geometry.Geodesic.Equation (raisedKoszulOp_eq koszulVec)
open DifferentialGeometry.Geometry (pullbackMetricCoefficients pullbackMetricCoefficients_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section Bridge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartChristoffelContraction_eq_koszulVec (g : SmoothRiemannianMetric I M) (α : M)
    (v : E) :
    have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    Equation.chartChristoffelContraction g α v v (extChartAt I α α) =
      koszulVec (g.isCoercive_chartInner α (mem_extChartAt_target α))
        (fderiv ℝ (g.chartInner α) (extChartAt I α α)) v v := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h := congrArg Prod.snd
    (ContMDiffRiemannianMetric.geodesicSpray_eq_geodesicVectorField g
      (⟨α, v⟩ : TangentBundle I M))
  have h' : -(raisedKoszulOp (g.chartInner α (extChartAt I α α))
      (fderiv ℝ (g.chartInner α) (extChartAt I α α)) v v) =
      -Equation.chartChristoffelContraction g α v v (extChartAt I α α) := h
  rw [raisedKoszulOp_eq (g.isCoercive_chartInner α (mem_extChartAt_target α))] at h'
  exact (neg_inj.mp h').symm

end Bridge

section Equation

variable [DifferentialGeometry.ContinuousDualEquiv E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem hasGeodesicEquationAt_comp_of_pullback (g : SmoothRiemannianMetric I M)
    {F : E → M} {U : Set E} (hU : IsOpen U) (hF : ContMDiffOn 𝓘(ℝ, E) I 2 F U)
    (hinj : ∀ x ∈ U, Injective (mfderiv 𝓘(ℝ, E) I F x))
    {γ γ' : ℝ → E} {t : ℝ} (hγt : γ t ∈ U) (hd : ∀ᶠ s in 𝓝 t, HasDerivAt γ (γ' s) s)
    (hd' : HasDerivAt γ' (-(raisedKoszulOp (pullbackMetricCoefficients g F (γ t))
      (fderiv ℝ (pullbackMetricCoefficients g F) (γ t)) (γ' t) (γ' t))) t) :
    Equation.HasGeodesicEquationAt g (fun s => F (γ s)) t := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set α : M := F (γ t) with hα
  set e := extChartAt I α with he
  set U' : Set E := U ∩ F ⁻¹' e.source with hU'
  have hU'o : IsOpen U' :=
    hF.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source α)
  have htU' : γ t ∈ U' := ⟨hγt, mem_extChartAt_source α⟩
  set φ : E → E := fun y => e (F y) with hφ_def
  have hφ : ContDiffOn ℝ 2 φ U' := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 2 φ U' :=
      ((contMDiffOn_extChartAt (I := I) (x := α) (n := 2)).comp (hF.mono inter_subset_left)
        (fun y hy => by rw [← extChartAt_source (I := I)]; exact hy.2))
    exact h1.contDiffOn
  have hφd : ∀ y ∈ U', DifferentiableAt ℝ φ y := fun y hy =>
    (hφ.differentiableOn (by norm_num) y hy).differentiableAt (hU'o.mem_nhds hy)
  have hsymmd : ∀ z ∈ e.target, MDifferentiableAt 𝓘(ℝ, E) I e.symm z := fun z hz =>
    ((contMDiffOn_extChartAt_symm (I := I) (n := 1) α).contMDiffAt
      ((isOpen_extChartAt_target α).mem_nhds hz)).mdifferentiableAt (by norm_num)
  have hcomp : ∀ y ∈ U', mfderiv 𝓘(ℝ, E) I F y =
      (mfderiv 𝓘(ℝ, E) I e.symm (φ y)).comp (fderiv ℝ φ y) := by
    intro y hy
    have hev : F =ᶠ[𝓝 y] e.symm ∘ φ := by
      filter_upwards [hU'o.mem_nhds hy] with z hz
      exact (e.left_inv hz.2).symm
    have hcd : HasMFDerivAt 𝓘(ℝ, E) I (e.symm ∘ φ) y
        ((mfderiv 𝓘(ℝ, E) I e.symm (φ y)).comp (fderiv ℝ φ y)) :=
      (hsymmd _ (e.map_source hy.2)).hasMFDerivAt.comp y (hφd y hy).hasFDerivAt.hasMFDerivAt
    exact (hcd.congr_of_eventuallyEq_abuse hev).mfderiv
  set c := g.chartInner α with hc_def
  have hpull : ∀ y ∈ U', ∀ u v : E, pullbackMetricCoefficients g F y u v =
      c (φ y) (fderiv ℝ φ y u) (fderiv ℝ φ y v) := by
    intro y hy u v
    have hl : e.symm (φ y) = F y := e.left_inv hy.2
    rw [pullbackMetricCoefficients_apply, hcomp y hy]
    change (g.inner (F y) : E →L[ℝ] E →L[ℝ] ℝ)
        (mfderiv 𝓘(ℝ, E) I e.symm (φ y) (fderiv ℝ φ y u))
        (mfderiv 𝓘(ℝ, E) I e.symm (φ y) (fderiv ℝ φ y v)) =
      (g.inner (e.symm (φ y)) : E →L[ℝ] E →L[ℝ] ℝ)
        (mfderiv 𝓘(ℝ, E) I e.symm (φ y) (fderiv ℝ φ y u))
        (mfderiv 𝓘(ℝ, E) I e.symm (φ y) (fderiv ℝ φ y v))
    rw [hl]
  have hinvφ : ∀ y ∈ U', (fderiv ℝ φ y).IsInvertible := by
    intro y hy
    have hi : Injective (fderiv ℝ φ y) := by
      intro a b hab
      apply hinj y hy.1
      rw [hcomp y hy]
      change mfderiv 𝓘(ℝ, E) I e.symm (φ y) (fderiv ℝ φ y a) =
        mfderiv 𝓘(ℝ, E) I e.symm (φ y) (fderiv ℝ φ y b)
      rw [hab]
    exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ φ y : E →ₗ[ℝ] E) hi).toContinuousLinearEquiv,
      by ext a; rfl⟩
  have hcC1 : ContDiffOn ℝ 1 c e.target :=
    (g.contDiffOn_chartInner (r := ⊤) α).of_le (by exact_mod_cast le_top)
  have hkey := DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.fderiv_fderiv_eq_raisedKoszulOp_of_pullback
    hU'o (isOpen_extChartAt_target α) hcC1 (fun z _ u v => g.chartInner_symm α z u v)
    (fun z hz => g.isCoercive_chartInner α hz) hφ (fun y hy => e.map_source hy.2) hinvφ hpull
    htU' (γ' t) (γ' t)
  have hev1 : ∀ᶠ s in 𝓝 t, γ s ∈ U' ∧ HasDerivAt γ (γ' s) s := by
    filter_upwards [hd.self_of_nhds.continuousAt.preimage_mem_nhds (hU'o.mem_nhds htU'), hd]
      with s h1 h2
    exact ⟨h1, h2⟩
  have hu : ∀ᶠ s in 𝓝 t, HasDerivAt (fun r => φ (γ r)) (fderiv ℝ φ (γ s) (γ' s)) s := by
    filter_upwards [hev1] with s hs
    exact (hφd _ hs.1).hasFDerivAt.comp_hasDerivAt s hs.2
  have hDφ : DifferentiableAt ℝ (fderiv ℝ φ) (γ t) :=
    ((hφ.fderiv_of_isOpen hU'o (m := 1) (by norm_num)).differentiableOn (by norm_num) _
      htU').differentiableAt (hU'o.mem_nhds htU')
  have hA : HasDerivAt (fun s => fderiv ℝ φ (γ s))
      (fderiv ℝ (fderiv ℝ φ) (γ t) (γ' t)) t :=
    hDφ.hasFDerivAt.comp_hasDerivAt t hd.self_of_nhds
  have hB := hA.clm_apply hd'
  have hderiv_ev : (fun s => deriv (fun r => φ (γ r)) s) =ᶠ[𝓝 t]
      (fun s => fderiv ℝ φ (γ s) (γ' s)) := by
    filter_upwards [hu] with s hs
    exact hs.deriv
  refine ⟨ContinuousAt.comp (f := γ) (hF.continuousOn.continuousAt (hU.mem_nhds hγt))
    hd.self_of_nhds.continuousAt, fderiv ℝ φ (γ t) (γ' t), _, hu.self_of_nhds,
    ?_, hB.congr_of_eventuallyEq hderiv_ev, ?_⟩
  · filter_upwards [hu] with s hs
    change HasDerivAt (fun r => φ (γ r)) (deriv (fun r => φ (γ r)) s) s
    rw [hs.deriv]
    exact hs
  · have hcc := chartChristoffelContraction_eq_koszulVec g α (fderiv ℝ φ (γ t) (γ' t))
    change fderiv ℝ (fderiv ℝ φ) (γ t) (γ' t) (γ' t) +
        fderiv ℝ φ (γ t) (-(raisedKoszulOp (pullbackMetricCoefficients g F (γ t))
          (fderiv ℝ (pullbackMetricCoefficients g F) (γ t)) (γ' t) (γ' t))) +
        Equation.chartChristoffelContraction g α (fderiv ℝ φ (γ t) (γ' t)) (fderiv ℝ φ (γ t) (γ' t))
          (extChartAt I α α) = 0
    rw [hcc, hkey, map_neg, ← raisedKoszulOp_eq (g.isCoercive_chartInner α (mem_extChartAt_target α))]
    change _ - raisedKoszulOp (c (e α)) (fderiv ℝ c (e α)) _ _ + _ +
      raisedKoszulOp (c (e α)) (fderiv ℝ c (e α)) _ _ = 0
    abel

end Equation

section Loop

variable [DifferentialGeometry.ContinuousDualEquiv E]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [DifferentialGeometry.ContinuousDualEquiv E]
  [IsManifold I ∞ M] in
theorem mfderiv_comp_curve_apply_one {F : E → M} {U : Set E} (hU : IsOpen U)
    (hF : ContMDiffOn 𝓘(ℝ, E) I 2 F U) {c : ℝ → E} {s : ℝ} {v : E} (hcs : c s ∈ U)
    (hc : HasDerivAt c v s) :
    mfderiv 𝓘(ℝ, ℝ) I (fun r => F (c r)) s 1 = mfderiv 𝓘(ℝ, E) I F (c s) v := by
  have hFd : MDifferentiableAt 𝓘(ℝ, E) I F (c s) :=
    (hF.contMDiffAt (hU.mem_nhds hcs)).mdifferentiableAt (by norm_num)
  have hcm : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c s ((1 : ℝ →L[ℝ] ℝ).smulRight v) :=
    hc.hasFDerivAt.hasMFDerivAt
  have h := (hFd.hasMFDerivAt.comp s hcm).mfderiv
  change mfderiv 𝓘(ℝ, ℝ) I (F ∘ c) s 1 = _
  rw [h]
  change mfderiv 𝓘(ℝ, E) I F (c s) ((1 : ℝ →L[ℝ] ℝ).smulRight v 1) = _
  rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]

variable [CompleteSpace M]

omit [DifferentialGeometry.ContinuousDualEquiv E] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem geodesicFlowDomain_eq_univ_of_riemannianEDistOf (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) :
    g.geodesicFlowDomain = univ := by
  let _ : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have _ : IsRiemannianManifold I M := ⟨fun a b => by
    change edist a b = riemannianEDistOf g a b
    rw [edist_dist, hmetric]⟩
  exact g.geodesicFlowDomain_eq_univ_of_one_le (r := ⊤) le_top
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle g)

variable [T2Space (TangentBundle I M)]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace
theorem eq_of_pullback_geodesic_loop (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    {F : E → M} {U : Set E} (hU : IsOpen U) (hF : ContMDiffOn 𝓘(ℝ, E) I 2 F U)
    (hinj : ∀ x ∈ U, Injective (mfderiv 𝓘(ℝ, E) I F x))
    {γ γ' : ℝ → E}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U ∧ HasDerivWithinAt γ (γ' t) (Icc 0 1) t ∧
      HasDerivWithinAt γ' (-(raisedKoszulOp (pullbackMetricCoefficients g F (γ t))
        (fderiv ℝ (pullbackMetricCoefficients g F) (γ t)) (γ' t) (γ' t))) (Icc 0 1) t)
    (hloop : F (γ 0) = F (γ 1)) {ι : ℝ} (hι : 0 < ι)
    (hspeed : pullbackMetricCoefficients g F (γ (1 / 2)) (γ' (1 / 2)) (γ' (1 / 2)) <
      (2 * ι) ^ 2)
    (hexp : InjOn (fun v : TangentSpace I (F (γ (1 / 2))) =>
        Exponential.expMap g (F (γ (1 / 2))) v)
      {v | Real.sqrt (g.inner (F (γ (1 / 2))) v v) < ι}) :
    γ 0 = γ 1 := by
  have hdom : g.geodesicFlowDomain = univ :=
    geodesicFlowDomain_eq_univ_of_riemannianEDistOf g hmetric
  have hdomP : ∀ (P : TangentBundle I M) (τ : ℝ), (P, τ) ∈ g.geodesicFlowDomain := by
    intro P τ
    rw [hdom]
    exact mem_univ _
  have hint : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' τ) τ ∧
      HasDerivAt γ' (-(raisedKoszulOp (pullbackMetricCoefficients g F (γ τ))
        (fderiv ℝ (pullbackMetricCoefficients g F) (γ τ)) (γ' τ) (γ' τ))) τ := by
    intro τ hτ
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 τ := Icc_mem_nhds hτ.1 hτ.2
    exact ⟨(hγ τ hτ').2.1.hasDerivAt hnhds, (hγ τ hτ').2.2.hasDerivAt hnhds⟩
  set γ₁ : ℝ → E := fun s => γ (s + 1 / 2) with hγ₁_def
  set γ₁' : ℝ → E := fun s => γ' (s + 1 / 2) with hγ₁'_def
  set J : Set ℝ := Ioo (-(1 / 2) : ℝ) (1 / 2) with hJ_def
  have hJ : ∀ s ∈ J, s + 1 / 2 ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hγ₁U : ∀ s ∈ J, γ₁ s ∈ U := fun s hs => (hγ _ (Ioo_subset_Icc_self (hJ s hs))).1
  have hγ₁d : ∀ s ∈ J, HasDerivAt γ₁ (γ₁' s) s := fun s hs =>
    (hint _ (hJ s hs)).1.comp_add_const s (1 / 2)
  have hgeo : Equation.IsGeodesicOn g (fun s => F (γ₁ s)) J := by
    intro s hs
    refine hasGeodesicEquationAt_comp_of_pullback g hU hF hinj (γ' := γ₁') (hγ₁U s hs) ?_ ?_
    · filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact hγ₁d r hr
    · exact (hint _ (hJ s hs)).2.comp_add_const s (1 / 2)
  have hcont : ContinuousOn (fun s => F (γ₁ s)) J := fun s hs =>
    ((hF.continuousOn.continuousAt (hU.mem_nhds (hγ₁U s hs))).comp
      (hγ₁d s hs).continuousAt).continuousWithinAt
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hγc : ContinuousOn γ (Icc 0 1) := fun t ht => (hγ t ht).2.1.continuousWithinAt
  have hgeo0 : Equation.IsGeodesicOn g (fun t => F (γ t)) (Ioo (0 : ℝ) 1) := by
    intro t ht
    refine hasGeodesicEquationAt_comp_of_pullback g hU hF hinj (γ' := γ')
      (hγ t (Ioo_subset_Icc_self ht)).1 ?_ ?_
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      exact (hγ r (Ioo_subset_Icc_self hr)).2.1.hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    · exact (hγ t (Ioo_subset_Icc_self ht)).2.2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hcont0 : ContinuousOn (fun t => F (γ t)) (Icc (0 : ℝ) 1) :=
    hF.continuousOn.comp hγc fun t ht => (hγ t ht).1
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hγmid := hγ (1 / 2) (Ioo_subset_Icc_self hmid)
  have hsnd0 : mfderiv 𝓘(ℝ, ℝ) I (fun t => F (γ t)) (1 / 2) (1 : ℝ) =
      mfderiv 𝓘(ℝ, E) I F (γ (1 / 2)) (γ' (1 / 2)) :=
    mfderiv_comp_curve_apply_one hU hF hγmid.1
      (hγmid.2.1.hasDerivAt (Icc_mem_nhds hmid.1 hmid.2))
  have hspeed0 : g.inner (F (γ (1 / 2)))
      (mfderiv 𝓘(ℝ, ℝ) I (fun t => F (γ t)) (1 / 2) (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I (fun t => F (γ t)) (1 / 2) (1 : ℝ)) < (2 * ι) ^ 2 := by
    rw [hsnd0]
    change pullbackMetricCoefficients g F (γ (1 / 2)) (γ' (1 / 2)) (γ' (1 / 2)) < _
    exact hspeed
  have hnorm0 : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle (I := I) (M := M) g
  have hC1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun t => F (γ t)) (Ioo (0 : ℝ) 1) :=
    Comparison.HopfRinow.isGeodesicOn_contMDiffOn_one g isOpen_Ioo hgeo0
      (hcont0.mono Ioo_subset_Icc_self)
  have hspeedSq : ∀ t ∈ Ioo (0 : ℝ) 1,
      g.inner (F (γ t)) (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (γ s)) t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (γ s)) t (1 : ℝ)) =
      g.inner (F (γ (1 / 2)))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (γ s)) (1 / 2) (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (γ s)) (1 / 2) (1 : ℝ)) := by
    intro t ht
    exact (Comparison.HopfRinow.isGeodesicOn_speedSq_const g (t₀ := 1 / 2) (t₁ := t)
      isOpen_Ioo hgeo0 hC1 (fun r hr =>
        ⟨(lt_min (by norm_num) ht.1).trans_le hr.1,
          hr.2.trans_lt (max_lt (by norm_num) ht.2)⟩)).symm
  have hconst : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, ℝ) I (fun s => F (γ s)) t (1 : ℝ)‖ₑ =
        ENNReal.ofReal (Real.sqrt (g.inner (F (γ (1 / 2)))
          (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (γ s)) (1 / 2) (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (γ s)) (1 / 2) (1 : ℝ)))) := by
    intro t ht
    exact (hnorm0 _ _).trans (congrArg ENNReal.ofReal
      (congrArg Real.sqrt (hspeedSq t ht)))
  have hsqrt_lt : Real.sqrt (g.inner (F (γ (1 / 2)))
      (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (γ s)) (1 / 2) (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (γ s)) (1 / 2) (1 : ℝ))) < 2 * ι := by
    rw [Real.sqrt_lt' (by positivity : (0 : ℝ) < 2 * ι)]
    exact hspeed0
  have hlen0 : pathELength I (fun t => F (γ t)) 0 1 < ENNReal.ofReal (2 * ι) := by
    rw [pathELength_eq_of_const_speed_Ioo (I := I) (γ := fun t => F (γ t))
      (a := 0) (b := 1)
      (c := Real.sqrt (g.inner (F (γ (1 / 2)))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (γ s)) (1 / 2) (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (γ s)) (1 / 2) (1 : ℝ))))
      (Real.sqrt_nonneg _) hconst]
    have harg : Real.sqrt (g.inner (F (γ (1 / 2)))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (γ s)) (1 / 2) (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (γ s)) (1 / 2) (1 : ℝ))) * (1 - 0) =
        Real.sqrt (g.inner (F (γ (1 / 2)))
          (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (γ s)) (1 / 2) (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I (fun s => F (γ s)) (1 / 2) (1 : ℝ))) := by
      ring
    rw [harg]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < 2 * ι)).mpr hsqrt_lt
  have hallF := eq_of_geodesic_loop_of_length_lt_two_mul_injectivity_radius g hmetric
    hgeo0 hcont0 hloop hι hexp hlen0
  have hzero : EqOn γ' (fun _ => (0 : E)) (Ioo (0 : ℝ) 1) := by
    intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hloc : (fun s => F (γ s)) =ᶠ[𝓝 t] (fun _ => F (γ (1 / 2))) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hallF s (Ioo_subset_Icc_self hs)
    have hder : mfderiv 𝓘(ℝ, ℝ) I (fun s => F (γ s)) t (1 : ℝ) = 0 := by
      rw [hloc.mfderiv_eq, mfderiv_const]
      rfl
    have hsndt : mfderiv 𝓘(ℝ, ℝ) I (fun s => F (γ s)) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, E) I F (γ t) (γ' t) :=
      mfderiv_comp_curve_apply_one hU hF (hγ t htIcc).1
        ((hγ t htIcc).2.1.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    rw [hsndt] at hder
    exact (hinj (γ t) (hγ t htIcc).1) (hder.trans (map_zero _).symm)
  have hγ'c : ContinuousOn γ' (Icc (0 : ℝ) 1) := fun t ht =>
    (hγ t ht).2.2.continuousWithinAt
  have hzeroI := hzero.of_subset_closure hγ'c continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num)])
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := γ) (C := 0)
    (fun t ht => (hγ t ht).2.1)
    (fun t ht => by rw [hzeroI (Ico_subset_Icc_self ht), norm_zero])
    1 ⟨zero_le_one, le_rfl⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
  exact hmvt.symm

end Loop

end DifferentialGeometry.Geometry.Geodesic.Naturality
