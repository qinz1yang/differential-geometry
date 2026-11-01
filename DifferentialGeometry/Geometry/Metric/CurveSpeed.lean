import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import DifferentialGeometry.Analysis.Calculus.AbsolutelyContinuous
import DifferentialGeometry.Analysis.ODE.Flow.Complete
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Bijective.ChartCoverBijective
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.ChartLocalPicard
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.ChartOverlapUniqueness
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.CompactTrajectory
import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
import DifferentialGeometry.Geometry.Comparison.Distance.DistanceSpeed
import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Basic
import DifferentialGeometry.Geometry.Exponential.ChartFlow.Continuity
import DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit.UniformUniqueness
import DifferentialGeometry.Geometry.Geodesic.Equation.ProjectionDerivative
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Metric.Path.Speed

noncomputable section

open Set Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Topology ContDiff Manifold Bundle ENNReal NNReal

namespace DifferentialGeometry.Geometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianEDistOf_le_of_curve_speed_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {a b C : ℝ}
    (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hC : ∀ t ∈ Ioo a b, Real.sqrt (g.inner (γ t)
      (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)) ≤ C) :
    riemannianEDistOf g (γ a) (γ b) ≤ ENNReal.ofReal C * ENNReal.ofReal (b - a) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply Manifold.riemannianEDist_le_of_curve_speed_bound hab hγ
  intro t ht
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  exact ENNReal.ofReal_le_ofReal (hC t ht)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem riemannian_curve_edist_le_of_speed_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : ℝ → M} {C : ℝ≥0}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ)
    (hC : ∀ t, Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ))) ≤ C) (x y : ℝ) :
    riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist 𝓘(ℝ, E) (γ x) (γ y) ≤ _
  have hnorm (t : ℝ) : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)‖ₑ ≤ (C : ℝ≥0∞) := by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    simpa only [ENNReal.ofReal_coe_nnreal] using! ENNReal.ofReal_le_ofReal (hC t)
  have hordered (a b : ℝ) (hab : a ≤ b) :
      Manifold.riemannianEDist 𝓘(ℝ, E) (γ a) (γ b) ≤ (C : ℝ≥0∞) * edist a b := by
    apply (riemannianEDist_le_pathELength hγ.contMDiffOn rfl rfl hab).trans
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    calc
      (∫⁻ t in Icc a b, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)‖ₑ) ≤
          ∫⁻ _t in Icc a b, (C : ℝ≥0∞) := lintegral_mono (fun t => hnorm t)
      _ = (C : ℝ≥0∞) * edist a b := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
          edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  rcases le_total x y with hxy | hyx
  · exact hordered x y hxy
  · rw [riemannianEDist_comm, edist_comm x y]
    exact hordered y x hyx

end DifferentialGeometry.Geometry

noncomputable section
open Filter

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem inner_mfderiv_self_eq_sq_of_edist_eq_on_interval
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {a b c t : ℝ} (hc : 0 ≤ c)
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) (ht : t ∈ Ioo a b)
    (hdist : ∀ s ∈ Icc a b, ∀ u ∈ Icc a b,
      riemannianEDistOf g (γ s) (γ u) = ENNReal.ofReal (c * |s - u|)) :
    g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1) = c ^ 2 := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let _ : Subsingleton E := (Module.finrank_zero_iff (R := ℝ)).mp hdim
    let _ : Subsingleton H := I.injective.subsingleton
    let _ : DiscreteTopology M := ChartedSpace.discreteTopology H M
    have hpre := isPreconnected_Icc.image γ hγ.continuousOn
    have heq : γ t = γ b := hpre.subsingleton
      ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩ ⟨b, ⟨ht.1.le.trans ht.2.le, le_rfl⟩, rfl⟩
    have hz := hdist t ⟨ht.1.le, ht.2.le⟩ b ⟨ht.1.le.trans ht.2.le, le_rfl⟩
    rw [heq, riemannianEDistOf_self] at hz
    have hprod : c * |t - b| ≤ 0 := ENNReal.ofReal_eq_zero.mp hz.symm
    have hc0 : c = 0 := by
      have hpos : 0 < |t - b| := abs_pos.mpr (sub_ne_zero.mpr ht.2.ne)
      nlinarith
    let _ : Subsingleton (TangentSpace I (γ t)) := (inferInstance : Subsingleton E)
    have hzero : mfderiv 𝓘(ℝ) I γ t (1 : ℝ) = 0 := Subsingleton.elim _ _
    change (g.inner (γ t) : E →L[ℝ] E →L[ℝ] ℝ)
      (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1) = c ^ 2
    change (mfderiv 𝓘(ℝ) I γ t 1 : E) = 0 at hzero
    simp only [hc0, hzero, map_zero, zero_pow (by norm_num : 2 ≠ 0)]
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  have hdiff : MDifferentiableAt 𝓘(ℝ) I γ t :=
    (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt (by decide)
  have hspeed := riemannianEDistOf_div_tendsto_speed g γ t hdiff
  have hlimit : Tendsto
      (fun h : ℝ => (riemannianEDistOf g (γ (t + h)) (γ t)).toReal / h)
      (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
    have hmem : t + h ∈ Icc a b := ⟨by linarith [hh.1, ht.1], by linarith [hh.2]⟩
    rw [hdist (t + h) hmem t ⟨ht.1.le, ht.2.le⟩, add_sub_cancel_left,
      abs_of_pos hh.1, ENNReal.toReal_ofReal (mul_nonneg hc hh.1.le)]
    field_simp [hh.1.ne']
  have hsqrt := tendsto_nhds_unique hspeed hlimit
  exact (Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g _ _)).symm.trans
    (congrArg (fun z : ℝ => z ^ 2) hsqrt)

theorem inner_mfderiv_self_eq_one_of_edist_eq_on_interval
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {a b t : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) (ht : t ∈ Ioo a b)
    (hdist : ∀ s ∈ Icc a b, ∀ u ∈ Icc a b,
      riemannianEDistOf g (γ s) (γ u) = ENNReal.ofReal |s - u|) :
    g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1) = 1 := by
  simpa only [one_pow] using inner_mfderiv_self_eq_sq_of_edist_eq_on_interval g
    (c := 1) zero_le_one hγ ht (by simpa only [one_mul] using hdist)

end DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Metric

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_speed_sq_le_of_periodic (g : SmoothRiemannianMetric I M) (f : ℝ → M)
    (hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ f) (hper : ∀ s, f (s + 1) = f s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ,
      g.inner (f s) (mfderiv 𝓘(ℝ, ℝ) I f s 1) (mfderiv 𝓘(ℝ, ℝ) I f s 1) ≤ B := by
  let sp : ℝ → ℝ := fun s =>
    g.inner (f s) (mfderiv 𝓘(ℝ, ℝ) I f s 1) (mfderiv 𝓘(ℝ, ℝ) I f s 1)
  have hcont : Continuous sp := by
    let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    have hbundle : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
    have hv : Continuous fun s : ℝ =>
        (⟨f s, mfderiv 𝓘(ℝ, ℝ) I f s 1⟩ : TangentBundle I M) := by
      have h1 : Continuous (tangentMap 𝓘(ℝ, ℝ) I f) := hf.continuous_tangentMap (by simp)
      have h2 : Continuous fun s : ℝ =>
          (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
        (tangentBundleModelSpaceHomeomorph (𝓘(ℝ, ℝ))).symm.continuous.comp
          (continuous_id.prodMk continuous_const)
      exact h1.comp h2
    have hcanon : Continuous fun s : ℝ =>
        inner ℝ (mfderiv 𝓘(ℝ, ℝ) I f s 1) (mfderiv 𝓘(ℝ, ℝ) I f s 1) :=
      Continuous.inner_bundle hv hv
    exact hcanon.congr fun s => rfl
  have hd : ∀ y : ℝ, mfderiv 𝓘(ℝ, ℝ) I f (y + 1) = mfderiv 𝓘(ℝ, ℝ) I f y := by
    intro y
    have htr : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z : ℝ => z + 1) y =
        ContinuousLinearMap.id ℝ ℝ := by
      rw [mfderiv_eq_fderiv]
      exact ((hasFDerivAt_id y).add_const 1).fderiv
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I)
      (f := fun z : ℝ => z + 1) (g := f) y
      (hf.mdifferentiable (by simp) (y + 1))
      ((contDiff_id.add contDiff_const : ContDiff ℝ 1 (fun z : ℝ => z + 1)).contMDiff.mdifferentiable
        (by simp) y)
    have hfun : (f ∘ fun z : ℝ => z + 1) = f := funext hper
    rw [hfun, htr] at hcomp
    exact hcomp.symm
  have hp : Function.Periodic sp 1 := by
    intro s
    have h1 : (mfderiv 𝓘(ℝ, ℝ) I f (s + 1) 1 : E) = (mfderiv 𝓘(ℝ, ℝ) I f s 1 : E) :=
      congrArg (fun L => (L 1 : E)) (hd s)
    change g.inner (f (s + 1)) (mfderiv 𝓘(ℝ, ℝ) I f (s + 1) 1)
        (mfderiv 𝓘(ℝ, ℝ) I f (s + 1) 1) =
      g.inner (f s) (mfderiv 𝓘(ℝ, ℝ) I f s 1) (mfderiv 𝓘(ℝ, ℝ) I f s 1)
    rw [h1]
    have hsub : ∀ (a b : M), a = b → ∀ u : E, g.inner a u u = g.inner b u u := by
      intro a b hab u
      subst hab
      rfl
    exact hsub _ _ (hper s) _
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hcont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun s => ?_⟩
  obtain ⟨t, ht, hst⟩ := hp.exists_mem_Ico₀ one_pos s
  have : sp s ≤ B := by
    rw [hst]
    exact hB ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  exact this.trans (le_max_left _ _)

end DifferentialGeometry.Geometry.Metric
