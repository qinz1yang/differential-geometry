module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import DifferentialGeometry.Analysis.Calculus.Compactness.Superposition
public import DifferentialGeometry.Topology.LoopSpace.Regular
public import DifferentialGeometry.Topology.LoopSpace.UniformSmoothing
public import Mathlib.Analysis.Calculus.ParametricIntegral

public section

noncomputable section

open Set Function ContinuousMap Manifold
open scoped Topology ContDiff

namespace DifferentialGeometry.Topology

section SmoothingDerivatives

open Set Filter Function ContinuousMap MeasureTheory ContinuousLinearMap
open scoped Convolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem deriv_smoothPeriodic (φ : ContDiffBump (0 : ℝ)) (γ : freeLoop F)
    (hγ : ContDiff ℝ 1 (fun t : ℝ => γ (t : loopCircle))) :
    deriv (DifferentialGeometry.Analysis.smoothPeriodic φ (fun t : ℝ => γ (t : loopCircle))) =
      DifferentialGeometry.Analysis.smoothPeriodic φ (deriv (fun t : ℝ => γ (t : loopCircle))) := by
  let f : ℝ → F := fun t => γ (t : loopCircle)
  have hf : Continuous f := hγ.continuous
  have hdf : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using (contDiff_nat_iff_iteratedDeriv.mp hγ).1 1 le_rfl
  have hper : Periodic (deriv f) 1 := by
    simpa only [iteratedDeriv_one] using periodic_iteratedDeriv (f := f) (n := 1) (by
      intro t
      simp only [f, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero])
  let dγ : freeLoop F := periodicLoop (deriv f) hper hdf
  have hbound (x : ℝ) : ‖deriv f x‖ ≤ ‖dγ‖ := dγ.norm_coe_le_norm (x : loopCircle)
  funext x
  have hi : Integrable (fun t => φ.normed volume t • f (x - t)) :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
      φ.integrable_normed.locallyIntegrable hf x
  have hm : ∀ᶠ y : ℝ in 𝓝 x,
      AEStronglyMeasurable (fun t => φ.normed volume t • f (y - t)) := by
    exact Eventually.of_forall fun y =>
      (φ.continuous_normed.smul (hf.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hdm : AEStronglyMeasurable (fun t => φ.normed volume t • deriv f (x - t)) :=
    (φ.continuous_normed.smul (hdf.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hb : ∀ᵐ t : ℝ, ∀ y ∈ (Set.univ : Set ℝ),
      ‖φ.normed volume t • deriv f (y - t)‖ ≤ φ.normed volume t * ‖dγ‖ := by
    filter_upwards [] with t y _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t)]
    exact mul_le_mul_of_nonneg_left (hbound (y - t)) (φ.nonneg_normed t)
  have hd : ∀ᵐ t : ℝ, ∀ y ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun y => φ.normed volume t • f (y - t))
        (φ.normed volume t • deriv f (y - t)) y := by
    filter_upwards [] with t y _
    apply HasDerivAt.const_smul
    simpa only [one_smul, f, Function.comp_def, id_eq] using ((hγ.differentiable one_ne_zero (y - t)).hasDerivAt.scomp y
      ((hasDerivAt_id y).sub_const t))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Filter.univ_mem : (Set.univ : Set ℝ) ∈ 𝓝 x) hm hi hdm hb
    (φ.integrable_normed.mul_const ‖dγ‖) hd).2.deriv
  change deriv (fun y => ∫ t, φ.normed volume t • f (y - t)) x =
    ∫ t, φ.normed volume t • deriv f (x - t)
  exact h

end SmoothingDerivatives

section SmoothingC1

variable {K F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem smoothPeriodic_uniform_C1_approximation (Γ : C(K, freeLoop F))
    (hΓ : ∀ k, ContDiff ℝ 1 (fun t : ℝ => Γ k (t : loopCircle)))
    (hd : Continuous (fun p : K × ℝ => deriv (fun t : ℝ => Γ p.1 (t : loopCircle)) p.2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < δ → ∀ k t,
      dist (DifferentialGeometry.Analysis.smoothPeriodic φ (fun s : ℝ => Γ k (s : loopCircle)) t)
        (Γ k (t : loopCircle)) < ε ∧
      dist (deriv (DifferentialGeometry.Analysis.smoothPeriodic φ (fun s : ℝ => Γ k (s : loopCircle))) t)
        (deriv (fun s : ℝ => Γ k (s : loopCircle)) t) < ε := by
  let D : K → freeLoop F := fun k => regularLoopDerivative (id : F → F) contMDiff_id
    ⟨Γ k, (hΓ k).contMDiff⟩
  have hD : Continuous D := continuous_periodicLoop_family hd _
  obtain ⟨a, ha, haΓ⟩ := smoothPeriodic_uniform_approximation Γ.uncurry.continuous hε
  obtain ⟨b, hb, hbD⟩ := smoothPeriodic_uniform_approximation
    (FreeLoop.continuous_family_iff D |>.mp hD) hε
  refine ⟨min a b, lt_min ha hb, fun φ hφ k t => ?_⟩
  refine ⟨haΓ φ (hφ.trans_le (min_le_left _ _)) k t, ?_⟩
  rw [deriv_smoothPeriodic φ (Γ k) (hΓ k)]
  exact hbD φ (hφ.trans_le (min_le_right _ _)) k t

end SmoothingC1

section SmoothingSuperposition

variable {K F G : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem smoothPeriodic_uniform_C1_superposition (Γ : C(K, freeLoop F))
    (hΓ : ∀ k, ContDiff ℝ 1 (fun t : ℝ => Γ k (t : loopCircle)))
    (hd : Continuous (fun p : K × ℝ => deriv (fun t : ℝ => Γ p.1 (t : loopCircle)) p.2))
    {g : F → G} {U : Set F} (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U)
    (hmap : ∀ k θ, Γ k θ ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < δ → ∀ k t,
      DifferentialGeometry.Analysis.smoothPeriodic φ (fun s : ℝ => Γ k (s : loopCircle)) t ∈ U ∧
      dist (g (DifferentialGeometry.Analysis.smoothPeriodic φ (fun s : ℝ => Γ k (s : loopCircle)) t))
        (g (Γ k (t : loopCircle))) < ε ∧
      dist (deriv (fun x => g (DifferentialGeometry.Analysis.smoothPeriodic φ
          (fun s : ℝ => Γ k (s : loopCircle)) x)) t)
        (deriv (fun s : ℝ => g (Γ k (s : loopCircle))) t) < ε := by
  let D : K → freeLoop F := fun k => regularLoopDerivative (id : F → F) contMDiff_id
    ⟨Γ k, (hΓ k).contMDiff⟩
  have hD : Continuous D := continuous_periodicLoop_family hd _
  let c : K × loopCircle → F × F := fun p => (Γ p.1 p.2, D p.1 p.2)
  have hc : Continuous c := Γ.uncurry.continuous.prodMk
    ((FreeLoop.continuous_family_iff D).mp hD)
  let J : F × F → G × G := fun p => (g p.1, fderiv ℝ g p.1 p.2)
  have hJU : ContinuousOn J (U ×ˢ univ) := by
    have h₀ : ContinuousOn (fun p : F × F => g p.1) (U ×ˢ univ) :=
      hg.continuousOn.comp continuous_fst.continuousOn (fun p hp => hp.1)
    have h₁ : ContinuousOn (fun p : F × F => fderiv ℝ g p.1) (U ×ˢ univ) :=
      (hg.continuousOn_fderiv_of_isOpen hU le_rfl).comp
      continuous_fst.continuousOn (fun p hp => hp.1)
    exact h₀.prodMk (h₁.clm_apply continuous_snd.continuousOn)
  have hcU : range c ⊆ U ×ˢ univ := by
    rintro _ ⟨p, rfl⟩
    exact ⟨hmap p.1 p.2, mem_univ _⟩
  obtain ⟨a, ha, haJ⟩ := DifferentialGeometry.Analysis.exists_uniform_superposition_radius
    hc (hU.prod isOpen_univ) hcU hJU hε
  obtain ⟨δ, hδ, hδΓ⟩ := smoothPeriodic_uniform_C1_approximation Γ hΓ hd ha
  refine ⟨δ, hδ, fun φ hφ k t => ?_⟩
  let b := DifferentialGeometry.Analysis.smoothPeriodic φ (fun s : ℝ => Γ k (s : loopCircle))
  have hbt := hδΓ φ hφ k t
  have hpair : dist (b t, deriv b t) (c (k, (t : loopCircle))) < a := by
    exact max_lt hbt.1 hbt.2
  obtain ⟨hbU, hJ⟩ := haJ (k, (t : loopCircle)) (b t, deriv b t) hpair
  have hb : ContDiff ℝ ∞ b := DifferentialGeometry.Analysis.smoothPeriodic_contDiff φ
    ((Γ k).continuous.comp (AddCircle.continuous_mk' (1 : ℝ)))
  have hgb := ((hg _ hbU.1).contDiffAt (hU.mem_nhds hbU.1)).differentiableAt one_ne_zero
  have hgo := ((hg _ (hmap k (t : loopCircle))).contDiffAt
    (hU.mem_nhds (hmap k (t : loopCircle)))).differentiableAt one_ne_zero
  have hdnew : deriv (fun x => g (b x)) t = fderiv ℝ g (b t) (deriv b t) :=
    (hgb.hasFDerivAt.comp_hasDerivAt t ((hb.differentiable (by simp)) t).hasDerivAt).deriv
  have hdold : deriv (fun s : ℝ => g (Γ k (s : loopCircle))) t =
      fderiv ℝ g (Γ k (t : loopCircle)) (deriv (fun s : ℝ => Γ k (s : loopCircle)) t) :=
    (hgo.hasFDerivAt.comp_hasDerivAt t ((hΓ k).differentiable one_ne_zero t).hasDerivAt).deriv
  change max (dist (g (b t)) (g (Γ k (t : loopCircle))))
    (dist (fderiv ℝ g (b t) (deriv b t))
      (fderiv ℝ g (Γ k (t : loopCircle)) (deriv (fun s : ℝ => Γ k (s : loopCircle)) t))) < ε at hJ
  refine ⟨hbU.1, (max_lt_iff.mp hJ).1, ?_⟩
  rw [hdnew, hdold]
  exact (max_lt_iff.mp hJ).2

end SmoothingSuperposition

end DifferentialGeometry.Topology
