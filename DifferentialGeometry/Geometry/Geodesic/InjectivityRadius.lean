module

public import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.Completeness
public import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.FiniteMetricGeodesicFlow
public import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.SmoothSpray

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Function Manifold MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Geodesic

open DifferentialGeometry.Geometry.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

omit [I.Boundaryless] [T2Space (TangentBundle I M)] in
private theorem isGeodesicOn_comp_add {g : SmoothRiemannianMetric I M} {γ : ℝ → M} {s : Set ℝ}
    (hγ : Equation.IsGeodesicOn g γ s) (b : ℝ) :
    Equation.IsGeodesicOn g (fun t => γ (t + b)) {t | t + b ∈ s} := by
  intro t ht
  obtain ⟨hcont, v, a, hv, hev, ha, hgeo⟩ := hγ (t + b) (by simpa using ht)
  have hshift : Equation.chartLocalCurve (I := I) (fun u => γ (u + b)) t =
      fun u => Equation.chartLocalCurve (I := I) γ (t + b) (u + b) := by
    funext u
    rfl
  refine ⟨ContinuousAt.comp (f := fun u => u + b) hcont
    (continuous_add_const b).continuousAt, v, a, ?_, ?_, ?_, ?_⟩
  · rw [hshift]
    exact hv.comp_add_const t b
  · rw [hshift]
    have hderiv : ∀ u,
        deriv (fun u => Equation.chartLocalCurve (I := I) γ (t + b) (u + b)) u =
          deriv (Equation.chartLocalCurve (I := I) γ (t + b)) (u + b) := by
      intro u
      exact deriv_comp_add_const (Equation.chartLocalCurve (I := I) γ (t + b)) b u
    have hev' : ∀ᶠ u in nhds t, HasDerivAt
        (Equation.chartLocalCurve (I := I) γ (t + b))
        (deriv (Equation.chartLocalCurve (I := I) γ (t + b)) (u + b)) (u + b) := by
      have hcont : Filter.Tendsto (fun u : ℝ => u + b) (nhds t) (nhds (t + b)) :=
        (continuous_add_const b).continuousAt
      exact hcont.eventually hev
    filter_upwards [hev'] with u hu
    rw [hderiv u]
    exact hu.comp_add_const u b
  · rw [hshift]
    have hd2 : (fun u => deriv
        (fun u => Equation.chartLocalCurve (I := I) γ (t + b) (u + b)) u) =
        fun u => deriv (Equation.chartLocalCurve (I := I) γ (t + b)) (u + b) := by
      funext u
      exact deriv_comp_add_const (Equation.chartLocalCurve (I := I) γ (t + b)) b u
    rw [hd2]
    exact ha.comp_add_const t b
  · exact hgeo

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem pathELength_eq_of_const_speed_Ioo
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {γ : ℝ → M} {a b c : ℝ} (hc : 0 ≤ c)
    (hconst : ∀ τ ∈ Ioo a b,
      ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ = ENNReal.ofReal c) :
    pathELength I γ a b = ENNReal.ofReal (c * (b - a)) := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  calc
    ∫⁻ τ in Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ =
        ∫⁻ _τ in Ioo a b, ENNReal.ofReal c := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      exact hconst
    _ = ENNReal.ofReal c * volume (Ioo a b) := by rw [setLIntegral_const]
    _ = ENNReal.ofReal c * ENNReal.ofReal (b - a) := by rw [Real.volume_Ioo]
    _ = ENNReal.ofReal (c * (b - a)) := by rw [ENNReal.ofReal_mul hc]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem eq_of_geodesic_loop_of_length_lt_two_mul_injectivity_radius
    (g : SmoothRiemannianMetric I M) [CompleteSpace M]
    (hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    {γ : ℝ → M} (hγ : Equation.IsGeodesicOn g γ (Ioo (0 : ℝ) 1))
    (hcont : ContinuousOn γ (Icc (0 : ℝ) 1)) (hloop : γ 0 = γ 1)
    {ι : ℝ} (hι : 0 < ι)
    (hinj : InjOn (fun v : TangentSpace I (γ (1 / 2)) => expMap g (γ (1 / 2)) v)
      {v | Real.sqrt (g.inner (γ (1 / 2)) v v) < ι})
    (hlen : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      pathELength I γ 0 1 < ENNReal.ofReal (2 * ι)) :
    ∀ t ∈ Icc (0 : ℝ) 1, γ t = γ (1 / 2) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsRiemannianManifold I M := ⟨fun a b => by
    change edist a b = riemannianEDistOf g a b
    rw [edist_dist, hmetric]⟩
  have hnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle (I := I) (M := M) g
  have hdom : g.geodesicFlowDomain = univ :=
    g.geodesicFlowDomain_eq_univ_of_one_le (r := ⊤) le_top hnorm
  have hdomP : ∀ (P : TangentBundle I M) (τ : ℝ), (P, τ) ∈ g.geodesicFlowDomain := by
    intro P τ
    rw [hdom]
    exact mem_univ _
  set J : Set ℝ := Ioo (-(1 / 2) : ℝ) (1 / 2) with hJ_def
  have hJ : ∀ s ∈ J, s + 1 / 2 ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set γ₁ : ℝ → M := fun s => γ (s + 1 / 2) with hγ₁_def
  set P : TangentBundle I M := velocityLift (I := I) γ₁ 0 with hP_def
  have hγ₁geo : Equation.IsGeodesicOn g γ₁ J := by
    have hpre : {t : ℝ | t + 1 / 2 ∈ Ioo (0 : ℝ) 1} = J := by
      ext t
      change (t + 1 / 2 ∈ Ioo (0 : ℝ) 1) ↔ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
      simp only [mem_Ioo]
      constructor <;> intro ht <;> constructor <;> linarith [ht.1, ht.2]
    simpa only [hγ₁_def, hpre] using
      isGeodesicOn_comp_add (g := g) (γ := γ) (s := Ioo (0 : ℝ) 1) hγ (1 / 2)
  have hγ₁cont : ContinuousOn γ₁ J := by
    exact hcont.comp (continuousOn_id.add continuousOn_const)
      (fun s hs => Ioo_subset_Icc_self (hJ s hs))
  have hic := Geodesic.Flow.isMIntegralCurveOn_velocityLift g isOpen_Ioo hγ₁geo hγ₁cont
  rw [← ContMDiffRiemannianMetric.geodesicSpray_eq_geodesicVectorField_fun g] at hic
  have h0J : (0 : ℝ) ∈ J := ⟨by norm_num, by norm_num⟩
  have heq : EqOn (g.geodesicFlow P) (velocityLift (I := I) γ₁) J :=
    hic.eqOn_maximalIntegralCurve
      ((g.contMDiff_geodesicSpray (r := ⊤)).of_le (by exact_mod_cast le_top)) h0J rfl
  have hpos : EqOn (fun s => (g.geodesicFlow P s).proj) γ₁ J := fun s hs => by
    change (g.geodesicFlow P s).proj = (velocityLift (I := I) γ₁ s).proj
    rw [heq hs]
  have hflowc : ContinuousOn (fun s => (g.geodesicFlow P s).proj)
      (Icc (-(1 / 2) : ℝ) (1 / 2)) := fun s _ =>
    (g.hasMFDerivAt_geodesicFlow_proj (r := ⊤) le_top (hdomP P s)).continuousAt.continuousWithinAt
  have hγ₁c : ContinuousOn γ₁ (Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    have hmaps : MapsTo (fun s : ℝ => s + 1 / 2) (Icc (-(1 / 2) : ℝ) (1 / 2)) (Icc 0 1) :=
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact hcont.comp (continuousOn_id.add continuousOn_const) hmaps
  have hpos' := hpos.of_subset_closure hflowc hγ₁c Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num)])
  have hend0 : (g.geodesicFlow P (-(1 / 2))).proj = γ 0 := by
    refine (hpos' (show (-(1 / 2) : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) from
      ⟨le_rfl, by norm_num⟩)).trans ?_
    change γ (-(1 / 2) + 1 / 2) = γ 0
    norm_num
  have hend1 : (g.geodesicFlow P (1 / 2)).proj = γ 1 := by
    refine (hpos' (show (1 / 2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) from
      ⟨by norm_num, le_rfl⟩)).trans ?_
    change γ (1 / 2 + 1 / 2) = γ 1
    norm_num
  have hexpEq : ∀ τ : ℝ, expMap g P.proj (τ • P.snd) =
      (g.geodesicFlow P τ).proj := by
    intro τ
    have h1 := g.expMap_smul_eq_proj_geodesicFlow (r := ⊤) le_top P.proj P.snd τ (hdomP _ _)
    have h2 := ContMDiffRiemannianMetric.proj_geodesicFlow_eq_maximalGeodesic g P.proj
      (τ • P.snd) (t := 1) (hdomP _ _)
    rw [Exponential.expMap_def, ← h2]
    exact h1
  have hP : P.proj = γ (1 / 2) := by
    simp [P, hγ₁_def]
  have hc_eq : EqOn (fun t : ℝ => (g.geodesicFlow P (t - 1 / 2)).proj) γ (Icc (0 : ℝ) 1) := by
    intro t ht
    have hs : t - 1 / 2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := hpos' hs
    simpa only [hγ₁_def, sub_add_cancel] using h
  have hflow_len : pathELength I (fun τ => (g.geodesicFlow P τ).proj) (-(1 / 2)) (1 / 2) =
      ENNReal.ofReal (Real.sqrt (g.inner P.proj P.snd P.snd)) := by
    have hconst : ∀ τ ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
        ‖mfderiv 𝓘(ℝ, ℝ) I (fun σ => (g.geodesicFlow P σ).proj) τ (1 : ℝ)‖ₑ =
          ENNReal.ofReal (Real.sqrt (g.inner P.proj P.snd P.snd)) := by
      intro τ hτ
      have hsub : (P, τ) ∈ g.geodesicFlowDomain := hdomP P τ
      have h1 : (mfderiv 𝓘(ℝ, ℝ) I (fun σ => (g.geodesicFlow P σ).proj) τ (1 : ℝ) :
          TangentSpace I (g.geodesicFlow P τ).proj) = (g.geodesicFlow P τ).snd := by
        have hd := (g.hasMFDerivAt_geodesicFlow_proj (r := ⊤) le_top hsub).mfderiv
        exact (congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) τ →L[ℝ]
          TangentSpace I (g.geodesicFlow P τ).proj => L (1 : ℝ)) hd).trans (one_smul ℝ _)
      rw [h1, hnorm]
      exact congrArg ENNReal.ofReal (congrArg Real.sqrt
        (g.inner_geodesicFlow_eq (r := ⊤) le_top P τ hsub))
    calc
      pathELength I (fun τ => (g.geodesicFlow P τ).proj) (-(1 / 2)) (1 / 2) =
          ENNReal.ofReal (Real.sqrt (g.inner P.proj P.snd P.snd) *
            ((1 / 2 : ℝ) - (-(1 / 2)))) :=
        DifferentialGeometry.Geometry.Metric.pathELength_eq_of_const_speed
          (γ := fun τ => (g.geodesicFlow P τ).proj) (s := -(1 / 2)) (t := 1 / 2)
          (c := Real.sqrt (g.inner P.proj P.snd P.snd)) (Real.sqrt_nonneg _) hconst
      _ = ENNReal.ofReal (Real.sqrt (g.inner P.proj P.snd P.snd)) := by
        congr 1
        ring
  have hshift : pathELength I (fun t : ℝ => (g.geodesicFlow P (t - 1 / 2)).proj) 0 1 =
      pathELength I (fun τ => (g.geodesicFlow P τ).proj) (-(1 / 2)) (1 / 2) := by
    have hflow_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1
        (fun τ => (g.geodesicFlow P τ).proj) (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
      g.contMDiffOn_proj_geodesicFlow (r := ⊤) le_top
        (fun τ _ => hdomP P τ)
    have hflow_mdiff : MDiff[Icc (-(1 / 2) : ℝ) (1 / 2)]
        (fun τ => (g.geodesicFlow P τ).proj) :=
      hflow_smooth.mdifferentiableOn (by norm_num)
    have hcomp := Manifold.pathELength_comp_of_monotoneOn
      (I := I) (γ := fun τ => (g.geodesicFlow P τ).proj)
      (f := fun t : ℝ => t - 1 / 2) (a := 0) (b := 1)
      (by norm_num)
      (by intro x hx y hy hxy; dsimp only; linarith)
      (by fun_prop)
      (by
        convert hflow_mdiff using 1
        norm_num)
    change pathELength I ((fun τ => (g.geodesicFlow P τ).proj) ∘
      (fun t : ℝ => t - 1 / 2)) 0 1 =
        pathELength I (fun τ => (g.geodesicFlow P τ).proj) (-(1 / 2)) (1 / 2)
    have h0 : (0 : ℝ) - 1 / 2 = -(1 / 2) := by norm_num
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h0, h1] at hcomp
    exact hcomp
  have hlen_c : pathELength I γ 0 1 =
      ENNReal.ofReal (Real.sqrt (g.inner P.proj P.snd P.snd)) := by
    rw [← pathELength_congr hc_eq, hshift, hflow_len]
  have hspeed_lt : Real.sqrt (g.inner P.proj P.snd P.snd) < 2 * ι := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < 2 * ι)).mp
    calc
      ENNReal.ofReal (Real.sqrt (g.inner P.proj P.snd P.snd)) =
          pathELength I γ 0 1 := hlen_c.symm
      _ < ENNReal.ofReal (2 * ι) := hlen
  have hspeed' : g.inner P.proj P.snd P.snd < (2 * ι) ^ 2 := by
    have hnn : 0 ≤ g.inner P.proj P.snd P.snd := metric_inner_self_nonneg g P.proj P.snd
    nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (g.inner P.proj P.snd P.snd), hspeed_lt, hι]
  have hsnd : g.inner P.proj P.snd P.snd < (2 * ι) ^ 2 := hspeed'
  rw [← hP] at hinj
  have hmem : ∀ a : ℝ, a ^ 2 = 1 / 4 →
      a • P.snd ∈ {v : TangentSpace I P.proj | Real.sqrt (g.inner P.proj v v) < ι} := by
    intro a ha
    change Real.sqrt (g.inner P.proj (a • P.snd) (a • P.snd)) < ι
    rw [ContMDiffRiemannianMetric.inner_smul_self_smul (r := ⊤) g, ha, Real.sqrt_lt' hι]
    nlinarith [hsnd]
  have hsame := hinj (hmem (-(1 / 2)) (by norm_num)) (hmem (1 / 2) (by norm_num))
    (by
      change expMap g P.proj ((-(1 / 2) : ℝ) • P.snd) =
        expMap g P.proj ((1 / 2 : ℝ) • P.snd)
      rw [hexpEq, hexpEq, hend0, hend1, hloop])
  have hw0 : P.snd = 0 := by
    have h1 : ((-(1 / 2) : ℝ) - 1 / 2) • P.snd = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr hsame
    rcases smul_eq_zero.mp h1 with h | h
    · norm_num at h
    · exact h
  have hP0 : P = (⟨P.proj, 0⟩ : TangentBundle I M) := by
    change (⟨P.proj, P.snd⟩ : TangentBundle I M) = ⟨P.proj, 0⟩
    rw [hw0]
  have hflow_const (s : ℝ) : (g.geodesicFlow P s).proj = P.proj := by
    rw [hP0]
    exact congrArg (fun q : TangentBundle I M => q.proj)
      (g.geodesicFlow_zeroSection (r := ⊤) le_top P.proj s)
  have hconstJ : ∀ s ∈ J, γ₁ s = γ (1 / 2) := by
    intro s hs
    have h1 := hpos hs
    have h2 := hflow_const s
    exact (h1.symm.trans h2).trans hP
  have hconstIoo : EqOn γ (fun _ => γ (1 / 2)) (Ioo (0 : ℝ) 1) := by
    intro t ht
    have hs : t - 1 / 2 ∈ J := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := hconstJ (t - 1 / 2) hs
    simpa only [hγ₁_def, sub_add_cancel] using h
  have hconstIcc : EqOn γ (fun _ => γ (1 / 2)) (Icc (0 : ℝ) 1) :=
    hconstIoo.of_subset_closure hcont continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo (by norm_num)])
  exact hconstIcc

end DifferentialGeometry.Geometry.Geodesic
