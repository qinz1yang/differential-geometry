module

public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.ClosedGeodesicSubmanifold
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.ClosedGeodesicSlice
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CourantLebesgueCircle
public import DifferentialGeometry.Geometry.VectorField.VelocityExtension
public import Mathlib.Analysis.CStarAlgebra.Classes

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

section LocalInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_local_leftInverse_curve {n : ℕ∞} (hn : 1 ≤ n) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ) {t₀ : ℝ} {v : E}
    (hv : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t₀ ((1 : ℝ →L[ℝ] ℝ).smulRight v)) (hv0 : v ≠ 0) :
    ∃ η > 0, ∃ U : Set M, IsOpen U ∧ γ t₀ ∈ U ∧ ∃ ρ : M → ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ) n ρ U ∧ ∀ t ∈ Ioo (t₀ - η) (t₀ + η), ρ (γ t) = t := by
  have hn' : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hn
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := (zero_lt_one.trans_le hn').ne'
  set x₀ : M := γ t₀ with hx₀
  set φ := extChartAt I x₀ with hφ
  set O : Set ℝ := γ ⁻¹' (chartAt H x₀).source with hO
  have hOo : IsOpen O := (chartAt H x₀).open_source.preimage hγ.continuous
  have ht₀O : t₀ ∈ O := mem_chart_source H x₀
  set c : ℝ → E := fun t => φ (γ t) with hc
  have hcO : ContDiffOn ℝ n c O := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n (fun t => φ (γ t)) O :=
      (contMDiffOn_extChartAt (n := (n : WithTop ℕ∞))).comp hγ.contMDiffOn (fun t ht => ht)
    exact contMDiffOn_iff_contDiffOn.mp h1
  have hcder : HasDerivAt c v t₀ := by
    have hφd : HasMFDerivAt I 𝓘(ℝ, E) φ x₀ (mfderiv I 𝓘(ℝ, E) φ x₀) :=
      (mdifferentiableAt_extChartAt (mem_chart_source H x₀)).hasMFDerivAt
    have hcomp := hφd.comp t₀ hv
    rw [mfderiv_extChartAt_self] at hcomp
    have hF : HasFDerivAt c ((ContinuousLinearMap.id ℝ E).comp ((1 : ℝ →L[ℝ] ℝ).smulRight v))
        t₀ := hasMFDerivAt_iff_hasFDerivAt.mp hcomp
    rw [ContinuousLinearMap.id_comp] at hF
    exact hasDerivAt_iff_hasFDerivAt.mpr hF
  obtain ⟨L, hL⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv0
  set O' : Set ℝ := (fun τ => t₀ + τ) ⁻¹' O with hO'
  have hO'o : IsOpen O' := hOo.preimage (continuous_const.add continuous_id)
  have h0O' : (0 : ℝ) ∈ O' := by simpa [hO'] using ht₀O
  set h : ℝ → ℝ := fun τ => L (c (t₀ + τ) - c t₀) with hh
  have hhO' : ContDiffOn ℝ n h O' := by
    have hshift : ContDiffOn ℝ n (fun τ => c (t₀ + τ)) O' :=
      hcO.comp (contDiff_const.add contDiff_id).contDiffOn (fun τ hτ => hτ)
    exact L.contDiff.comp_contDiffOn (hshift.sub contDiffOn_const)
  have hh0 : h 0 = 0 := by simp [hh]
  have hhder0 : HasDerivAt h 1 0 := by
    have h1 : HasDerivAt (fun τ => c (t₀ + τ)) v 0 :=
      HasDerivAt.comp_const_add t₀ 0 (by rw [add_zero]; exact hcder)
    have h2 : HasDerivAt h (L v) 0 :=
      L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.sub_const (c t₀))
    rwa [hL] at h2
  have hhcd : ∀ τ ∈ O', ContDiffAt ℝ n h τ := fun τ hτ =>
    (hhO' τ hτ).contDiffAt (hO'o.mem_nhds hτ)
  have hstrict : HasStrictDerivAt h 1 0 := by
    have := (hhcd 0 h0O').hasStrictDerivAt_deriv hn0
    rwa [hhder0.deriv] at this
  have hstrictF : HasStrictFDerivAt h
      ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) 0 := by
    have h1 := hstrict.hasStrictFDerivAt
    have h2 : ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by
      ext; simp
    rw [h2] at h1
    exact h1
  set Φ := hstrictF.toOpenPartialHomeomorph h with hΦ
  have hΦcoe : (Φ : ℝ → ℝ) = h := rfl
  have h0src : (0 : ℝ) ∈ Φ.source := hstrictF.mem_toOpenPartialHomeomorph_source
  have hderc : ContinuousOn (deriv h) O' := hhO'.continuousOn_deriv_of_isOpen hO'o hn'
  set W : Set ℝ := Φ.source ∩ (O' ∩ {τ | deriv h τ ≠ 0}) with hW
  have hWo : IsOpen W :=
    Φ.open_source.inter (hderc.isOpen_inter_preimage hO'o isOpen_compl_singleton)
  have h0W : (0 : ℝ) ∈ W := ⟨h0src, h0O', show deriv h 0 ≠ 0 by
    rw [hhder0.deriv]; exact one_ne_zero⟩
  have hWsub : W ⊆ Φ.source := inter_subset_left
  set T : Set ℝ := Φ '' W with hT
  have hTo : IsOpen T := Φ.isOpen_image_of_subset_source hWo hWsub
  have hsymm : ∀ a ∈ T, ContDiffAt ℝ n Φ.symm a := by
    rintro a ⟨τ, hτW, rfl⟩
    have hτs : Φ.symm (Φ τ) = τ := Φ.left_inv hτW.1
    have hdiff : DifferentiableAt ℝ h τ :=
      (hhcd τ hτW.2.1).differentiableAt hn0
    refine Φ.contDiffAt_symm_deriv (f₀' := deriv h τ) hτW.2.2
      (Φ.map_source hτW.1) ?_ ?_
    · rw [hτs]; exact hdiff.hasDerivAt
    · rw [hτs]; exact hhcd τ hτW.2.1
  refine ⟨?_, ?_, {y | y ∈ (chartAt H x₀).source ∧ L (φ y - c t₀) ∈ T}, ?_, ?_,
    fun y => t₀ + Φ.symm (L (φ y - c t₀)), ?_, ?_⟩
  · exact Classical.choose (Metric.isOpen_iff.mp (Φ.open_source.inter hO'o) 0 ⟨h0src, h0O'⟩)
  · exact (Classical.choose_spec
      (Metric.isOpen_iff.mp (Φ.open_source.inter hO'o) 0 ⟨h0src, h0O'⟩)).1
  · have h1 : ContinuousOn φ (chartAt H x₀).source := by
      rw [← extChartAt_source (I := I)]; exact continuousOn_extChartAt x₀
    have hcont : ContinuousOn (fun y => L (φ y - c t₀)) (chartAt H x₀).source :=
      L.continuous.comp_continuousOn (h1.sub continuousOn_const)
    exact hcont.isOpen_inter_preimage (chartAt H x₀).open_source hTo
  · refine ⟨mem_chart_source H x₀, ?_⟩
    have : L (φ x₀ - c t₀) = Φ 0 := by rw [hΦcoe, hh0]; simp [hc, hx₀]
    rw [this]
    exact mem_image_of_mem _ h0W
  · intro y hy
    have hyc : ContMDiffAt I 𝓘(ℝ, E) n φ y :=
      (contMDiffOn_extChartAt (n := (n : WithTop ℕ∞))).contMDiffAt
        ((chartAt H x₀).open_source.mem_nhds hy.1)
    have hinner : ContMDiffAt I 𝓘(ℝ, ℝ) n (fun y => L (φ y - c t₀)) y :=
      L.contDiff.contMDiff.contMDiffAt.comp y (hyc.sub contMDiffAt_const)
    have hs := (hsymm _ hy.2).contMDiffAt.comp y hinner
    exact (contMDiffAt_const.add hs).contMDiffWithinAt
  · intro t ht
    set η := Classical.choose
      (Metric.isOpen_iff.mp (Φ.open_source.inter hO'o) 0 ⟨h0src, h0O'⟩) with hη
    have hball := (Classical.choose_spec
      (Metric.isOpen_iff.mp (Φ.open_source.inter hO'o) 0 ⟨h0src, h0O'⟩)).2
    have hmem : t - t₀ ∈ Φ.source ∩ O' := by
      apply hball
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have hcalc : L (φ (γ t) - c t₀) = Φ (t - t₀) := by
      rw [hΦcoe]
      simp only [hh, hc]
      congr 2
      ring_nf
    change t₀ + Φ.symm (L (φ (γ t) - c t₀)) = t
    rw [hcalc, Φ.left_inv hmem.1]
    ring

end LocalInverse

section Gluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem cexp_two_pi_mul_I_eq_of_coe_eq {a b : ℝ}
    (h : (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ))) :
    Complex.exp (((2 * Real.pi * a : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * b : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨k, rfl⟩ := DifferentialGeometry.Geometry.exists_int_of_coe_eq h
  have : (((2 * Real.pi * (a + k) : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem coe_arg_mul_cexp_div_two_pi {w : ℂ} (hw : w ≠ 0) (σ : ℝ) :
    ((σ + Complex.arg (w * Complex.exp (((-(2 * Real.pi * σ)) : ℝ) * Complex.I)) /
      (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
      ((Complex.arg w / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  set u : ℂ := Complex.exp (((-(2 * Real.pi * σ)) : ℝ) * Complex.I) with hu
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hangle := Complex.arg_mul_coe_angle hw hu0
  have huarg : (Complex.arg u : Real.Angle) = ((-(2 * Real.pi * σ) : ℝ) : Real.Angle) := by
    rw [hu, Complex.arg_exp]
    have him : (((((-(2 * Real.pi * σ)) : ℝ) : ℂ) * Complex.I).im) = -(2 * Real.pi * σ) := by
      simp
    rw [him, Real.Angle.coe_toIocMod]
  rw [huarg, ← Real.Angle.coe_add] at hangle
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hangle
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have heq : σ + Complex.arg (w * u) / (2 * Real.pi) =
      Complex.arg w / (2 * Real.pi) + (k : ℝ) := by
    field_simp
    linarith
  rw [heq, VectorField.coe_add_intCast_period]

theorem exists_leftInverse_addCircle_of_local {n : ℕ∞} {b : AddCircle (1 : ℝ) → M}
    (hb : Continuous b)
    (hloc : ∀ z : AddCircle (1 : ℝ), ∃ U : Set M, IsOpen U ∧ b z ∈ U ∧ ∃ ρ : M → ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ) n ρ U ∧
        ∀ z' : AddCircle (1 : ℝ), b z' ∈ U → ((ρ (b z') : ℝ) : AddCircle (1 : ℝ)) = z') :
    ∃ R : M → AddCircle (1 : ℝ), (∀ s, R (b s) = s) ∧
      ∀ s, ContMDiffAt I 𝓘(ℝ, ℝ) n R (b s) := by
  classical
  choose U hUo hzU ρ hρ hρinv using hloc
  have hbump : ∀ z : AddCircle (1 : ℝ), ∃ f : SmoothBumpFunction I (b z), tsupport ⇑f ⊆ U z :=
    fun z => by
      obtain ⟨f, -, hf⟩ :=
        (SmoothBumpFunction.nhds_basis_tsupport (I := I) (b z)).mem_iff.mp
          ((hUo z).mem_nhds (hzU z))
      exact ⟨f, hf⟩
  choose f hf using hbump
  have hf1 : ∀ z, f z (b z) = 1 := fun z => (f z).eventuallyEq_one.eq_of_nhds
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun z : AddCircle (1 : ℝ) => b ⁻¹' support (f z))
    (fun z => (f z).continuous.isOpen_support.preimage hb)
    (fun s _ => mem_iUnion.mpr ⟨s, by
      change f s (b s) ≠ 0
      rw [hf1]; exact one_ne_zero⟩)
  set G : AddCircle (1 : ℝ) → M → ℂ := fun z y =>
    Complex.exp (((2 * Real.pi * ρ z y : ℝ) : ℂ) * Complex.I) with hG
  set F : M → ℂ := fun y => ∑ z ∈ t, (f z y : ℝ) • G z y with hF
  have hsum_pos : ∀ s, 0 < ∑ z ∈ t, f z (b s) := by
    intro s
    obtain ⟨z, hzt, hz⟩ := mem_iUnion₂.mp (ht (mem_univ s))
    have hz' : f z (b s) ≠ 0 := hz
    refine Finset.sum_pos' (fun i _ => (f i).nonneg) ⟨z, hzt, ?_⟩
    exact lt_of_le_of_ne (f z).nonneg (Ne.symm hz')
  have hFb : ∀ σ : ℝ, F (b σ) = (∑ z ∈ t, f z (b σ) : ℝ) •
      Complex.exp (((2 * Real.pi * σ : ℝ) : ℂ) * Complex.I) := by
    intro σ
    rw [hF, Finset.sum_smul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hfz : f z (b σ) = 0
    · rw [hfz, zero_smul, zero_smul]
    · have hmem : b σ ∈ U z := hf z (subset_tsupport _ hfz)
      have hcl := hρinv z (σ : AddCircle (1 : ℝ)) hmem
      change (f z (b σ) : ℝ) • Complex.exp (((2 * Real.pi * ρ z (b σ) : ℝ) : ℂ) * Complex.I) = _
      rw [cexp_two_pi_mul_I_eq_of_coe_eq hcl]
  set R : M → AddCircle (1 : ℝ) := fun y =>
    ((Complex.arg (F y) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) with hR
  have hRb : ∀ s, R (b s) = s := by
    intro s
    induction s using QuotientAddGroup.induction_on with
    | H σ =>
      change ((Complex.arg (F (b σ)) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) = σ
      rw [hFb σ, Complex.real_smul, Complex.arg_real_mul _ (hsum_pos σ)]
      exact Topology.circleMap_arg_twoPi σ
  refine ⟨R, hRb, fun s => ?_⟩
  obtain ⟨σ, rfl⟩ := QuotientAddGroup.mk_surjective s
  set x : M := b σ with hx
  have hexp : ContDiff ℝ ∞ (fun τ : ℝ => Complex.exp (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I)) := by
    have h1 : ContDiff ℝ ∞ (fun τ : ℝ => ((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
    exact (Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).comp h1
  have hFs : ContMDiffAt I 𝓘(ℝ, ℂ) n F x := by
    refine contMDiffAt_finsetSum fun z _ => ?_
    by_cases hxz : x ∈ U z
    · have hρx : ContMDiffAt I 𝓘(ℝ, ℝ) n (ρ z) x := (hρ z).contMDiffAt ((hUo z).mem_nhds hxz)
      have hGx : ContMDiffAt I 𝓘(ℝ, ℂ) n (G z) x :=
        (hexp.contMDiff.of_le (by exact_mod_cast le_top)).contMDiffAt.comp x hρx
      exact ((f z).contMDiffAt.of_le (by exact_mod_cast le_top)).smul hGx
    · have hxt : x ∉ tsupport ⇑(f z) := fun h => hxz (hf z h)
      have hev : (fun y => (f z y : ℝ) • G z y) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxt] with y hy
        rw [hy, Pi.zero_apply, zero_smul]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  set u : ℂ := Complex.exp ((((-(2 * Real.pi * σ)) : ℝ) : ℂ) * Complex.I) with hu
  have hwx : F x * u = ((∑ z ∈ t, f z x : ℝ) : ℂ) := by
    rw [hx, hFb σ, Complex.real_smul, mul_assoc, hu, ← Complex.exp_add]
    have : (((2 * Real.pi * σ : ℝ) : ℂ) * Complex.I) +
        ((((-(2 * Real.pi * σ)) : ℝ) : ℂ) * Complex.I) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, mul_one]
  have hslit : F x * u ∈ Complex.slitPlane := by
    rw [hwx]
    exact Complex.ofReal_mem_slitPlane.mpr (hsum_pos σ)
  have harg : ContDiffAt ℝ n Complex.arg (F x * u) := by
    have hlog : ContDiffAt ℝ n Complex.log (F x * u) :=
      (Complex.contDiffAt_log hslit).restrict_scalars ℝ
    have h1 : ContDiffAt ℝ n (fun w : ℂ => (Complex.log w).im) (F x * u) :=
      Complex.imCLM.contDiff.contDiffAt.comp _ hlog
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    exact (Complex.log_im w).symm
  have hlift : ContMDiffAt I 𝓘(ℝ, ℝ) n
      (fun y => σ + Complex.arg (F y * u) / (2 * Real.pi)) x := by
    have hmulu : ContDiff ℝ ∞ (fun w : ℂ => w * u) := contDiff_id.mul contDiff_const
    have hw : ContMDiffAt I 𝓘(ℝ, ℂ) n (fun y => F y * u) x :=
      (hmulu.contMDiff.of_le (by exact_mod_cast le_top)).contMDiffAt.comp x hFs
    have h2 : ContMDiffAt I 𝓘(ℝ, ℝ) n (fun y => Complex.arg (F y * u)) x :=
      harg.contMDiffAt.comp x hw
    exact contMDiffAt_const.add (h2.div_const _)
  have hFx0 : F x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hwx
    exact (hsum_pos σ).ne' (by exact_mod_cast hwx.symm)
  have hev : R =ᶠ[𝓝 x] fun y =>
      ((σ + Complex.arg (F y * u) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
    filter_upwards [hFs.continuousAt.eventually_ne hFx0] with y hy
    exact (coe_arg_mul_cexp_div_two_pi hy σ).symm
  exact ((AddCircle.contMDiff_coe.of_le (by exact_mod_cast le_top)).contMDiffAt.comp x
    hlift).congr_of_eventuallyEq hev

end Gluing

section Descent

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

theorem contMDiff_addCircle_of_comp_coe {n : ℕ∞} {f : AddCircle (1 : ℝ) → N}
    (hf : ContMDiff 𝓘(ℝ, ℝ) J n (fun t : ℝ => f (t : AddCircle (1 : ℝ)))) :
    ContMDiff 𝓘(ℝ, ℝ) J n f := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hlocal := AddCircle.isLocalDiffeomorph_coe x
  have hsmooth : ContMDiffAt 𝓘(ℝ, ℝ) J n
      ((fun t : ℝ => f (t : AddCircle (1 : ℝ))) ∘ hlocal.localInverse)
      (x : AddCircle (1 : ℝ)) :=
    hf.contMDiffAt.comp _ (hlocal.contMDiffAt_localInverse.of_le (by exact_mod_cast le_top))
  apply hsmooth.congr_of_eventuallyEq
  have h := hlocal.localInverse_eventuallyEq_right.fun_comp f
  simpa only [Function.comp_def, id_eq] using h.symm

end Descent

section BaseCircle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem soulCarrier_one_le_sub_one {k : ℕ∞} (hk : 2 ≤ k) : 1 ≤ k - 1 := by
  induction k using ENat.recTopCoe with
  | top => simp
  | coe m =>
    have hm : 2 ≤ m := by exact_mod_cast hk
    rw [← ENat.natCast_one, ← ENat.natCast_sub]
    exact_mod_cast (by omega : 1 ≤ m - 1)

theorem soulBase_closedGeodesic
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : TangentBundle I M) {ℓ : ℝ} (hℓ : 0 < ℓ) (hunit : g.inner p.proj p.snd p.snd = 1)
    (hper : g.geodesicFlow p ℓ = p) (hinj : InjOn (fun t => (g.geodesicFlow p t).proj) (Ico 0 ℓ)) :
    ∃ b : AddCircle (1 : ℝ) → M,
      (∀ t : ℝ, b (t : AddCircle (1 : ℝ)) = (g.geodesicFlow p (ℓ * t)).proj) ∧
      ContMDiff 𝓘(ℝ, ℝ) I ((r - 1 : ℕ∞) : ℕ∞ω) b ∧ Injective b ∧
      range b = range (fun t => (g.geodesicFlow p t).proj) ∧
      ∃ R : M → AddCircle (1 : ℝ), (∀ s, R (b s) = s) ∧
        ∀ x ∈ range (fun t => (g.geodesicFlow p t).proj),
          ContMDiffAt I 𝓘(ℝ, ℝ) ((r - 1 : ℕ∞) : ℕ∞ω) R x := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ :=
    Bundle.ContMDiffRiemannianMetric.geodesicFlowDomain_eq_univ g hr hnorm
  have hP := periodic_geodesicFlow_of_closed g hr1 hD hper
  set γ : ℝ → M := fun t => (g.geodesicFlow p (ℓ * t)).proj with hγdef
  have hγper : Function.Periodic γ 1 := fun t => by
    change (g.geodesicFlow p (ℓ * (t + 1))).proj = (g.geodesicFlow p (ℓ * t)).proj
    rw [mul_add, mul_one]
    exact congrArg Bundle.TotalSpace.proj (hP (ℓ * t))
  set b : AddCircle (1 : ℝ) → M := hγper.lift with hbdef
  have hbcoe : ∀ t : ℝ, b (t : AddCircle (1 : ℝ)) = γ t := fun t => rfl
  set n : ℕ∞ := r - 1 with hn
  have hn1 : 1 ≤ n := soulCarrier_one_le_sub_one hr
  have hγs : ContMDiff 𝓘(ℝ, ℝ) I n γ := by
    have h1 := (contMDiff_proj_geodesicFlow_of_complete g hr hnorm p).of_le
      (show ((n : ℕ∞) : ℕ∞ω) ≤ (r : ℕ∞ω) by exact_mod_cast tsub_le_self)
    exact h1.comp (contDiff_const.mul contDiff_id).contMDiff
  have hbs : ContMDiff 𝓘(ℝ, ℝ) I n b := contMDiff_addCircle_of_comp_coe hγs
  have hbinj : Injective b := by
    intro z₁ z₂ h
    induction z₁ using QuotientAddGroup.induction_on with
    | H s =>
    induction z₂ using QuotientAddGroup.induction_on with
    | H t =>
    change γ s = γ t at h
    obtain ⟨k, hk⟩ := (proj_geodesicFlow_eq_iff_of_closed g hr hnorm hℓ hper hinj).1 h
    have hst : s = t + k := by
      have : ℓ * (s - t) = ℓ * k := by linarith
      have := mul_left_cancel₀ hℓ.ne' this
      linarith
    change ((s : ℝ) : AddCircle (1 : ℝ)) = ((t : ℝ) : AddCircle (1 : ℝ))
    rw [hst, VectorField.coe_add_intCast_period]
  have hrange : range b = range (fun t => (g.geodesicFlow p t).proj) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      induction z using QuotientAddGroup.induction_on with
      | H t => exact ⟨ℓ * t, rfl⟩
    · rintro ⟨τ, rfl⟩
      refine ⟨((τ / ℓ : ℝ) : AddCircle (1 : ℝ)), ?_⟩
      change (g.geodesicFlow p (ℓ * (τ / ℓ))).proj = _
      rw [mul_div_cancel₀ τ hℓ.ne']
  have hbcont : Continuous b := hbs.continuous
  have hemb := hbcont.isClosedEmbedding hbinj
  have hloc : ∀ z : AddCircle (1 : ℝ), ∃ U : Set M, IsOpen U ∧ b z ∈ U ∧ ∃ ρ : M → ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ) n ρ U ∧
        ∀ z' : AddCircle (1 : ℝ), b z' ∈ U → ((ρ (b z') : ℝ) : AddCircle (1 : ℝ)) = z' := by
    intro z
    obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective z
    set V : E := (g.geodesicFlow p (ℓ * t₀)).snd with hV
    have hVd := hasMFDerivAt_proj_geodesicFlow_of_complete g hr hnorm p (ℓ * t₀)
    have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => ℓ * t) t₀
        ((1 : ℝ →L[ℝ] ℝ).smulRight ℓ) := by
      have := ((hasDerivAt_id t₀).const_mul ℓ)
      simp only [mul_one] at this
      exact (hasDerivAt_iff_hasFDerivAt.mp this).hasMFDerivAt
    have hvel : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t₀ ((1 : ℝ →L[ℝ] ℝ).smulRight (ℓ • V)) := by
      have hc := hVd.comp t₀ hlin
      have hderiv_eq : ((((1 : ℝ →L[ℝ] ℝ).smulRight V).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight ℓ)) : ℝ →L[ℝ] E) = (1 : ℝ →L[ℝ] ℝ).smulRight (ℓ • V) := by
        ext; simp
      exact hc.congr_mfderiv hderiv_eq
    have hV0 : ℓ • V ≠ 0 := by
      refine smul_ne_zero hℓ.ne' ?_
      intro h0
      have h1 := inner_snd_geodesicFlow_eq_one g hr hnorm hunit (ℓ * t₀)
      rw [← hV, h0] at h1
      exact zero_ne_one ((ContinuousLinearMap.map_zero₂ _ _).symm.trans h1)
    obtain ⟨η, hη, U₁, hU₁, hxU₁, ρ, hρ, hρinv⟩ :=
      exists_local_leftInverse_curve hn1 hγs hvel hV0
    have hOopen : IsOpen ((fun t : ℝ => (t : AddCircle (1 : ℝ))) '' Ioo (t₀ - η) (t₀ + η)) :=
      QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
    obtain ⟨V', hV'o, hV'pre⟩ := hemb.isInducing.isOpen_iff.mp hOopen
    refine ⟨U₁ ∩ V', hU₁.inter hV'o, ⟨hxU₁, ?_⟩, ρ, hρ.mono inter_subset_left, ?_⟩
    · change (t₀ : AddCircle (1 : ℝ)) ∈ b ⁻¹' V'
      rw [hV'pre]
      exact mem_image_of_mem _ ⟨by linarith, by linarith⟩
    · intro z' hz'
      have hz'O : z' ∈ b ⁻¹' V' := hz'.2
      rw [hV'pre] at hz'O
      obtain ⟨t', ht', rfl⟩ := hz'O
      rw [hbcoe t', hρinv t' ht']
  obtain ⟨R, hRb, hRs⟩ := exists_leftInverse_addCircle_of_local hbcont hloc
  refine ⟨b, hbcoe, hbs, hbinj, hrange, R, hRb, ?_⟩
  rintro x hx
  rw [← hrange] at hx
  obtain ⟨z, rfl⟩ := hx
  exact hRs z

end BaseCircle

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

section SoulCarrierBaseApplications

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem soulBase_of_slice_dim_one
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (hSc : IsCompact S) (hconn : IsConnected S)
    (hS : IsEmbeddedSliceOfOrder I (r : ℕ∞ω) 1 S) (htg : IsTotallyGeodesicFinite g S) :
    ∃ b : AddCircle (1 : ℝ) → M, ContMDiff 𝓘(ℝ, ℝ) I ((r - 1 : ℕ∞) : ℕ∞ω) b ∧ Injective b ∧
      range b = S ∧ ∃ R : M → AddCircle (1 : ℝ), (∀ s, R (b s) = s) ∧
        ∀ x ∈ S, ContMDiffAt I 𝓘(ℝ, ℝ) ((r - 1 : ℕ∞) : ℕ∞ω) R x := by
  obtain ⟨p, ℓ, hℓ, hunit, hper, hinj, hSeq⟩ :=
    exists_closedGeodesic_of_slice_dim_one g hr hnorm hSc hconn hS htg
  obtain ⟨b, -, hb, hbinj, hbr, R, hRb, hR⟩ :=
    soulBase_closedGeodesic g hr hnorm p hℓ hunit hper hinj
  refine ⟨b, hb, hbinj, hbr.trans hSeq.symm, R, hRb, fun x hx => hR x ?_⟩
  rwa [← hSeq]

theorem soulBase_closedGeodesic_mfderiv_injective
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : TangentBundle I M) {ℓ : ℝ} (hℓ : 0 < ℓ) (hunit : g.inner p.proj p.snd p.snd = 1)
    (hper : g.geodesicFlow p ℓ = p) (hinj : InjOn (fun t => (g.geodesicFlow p t).proj) (Ico 0 ℓ)) :
    ∃ b : AddCircle (1 : ℝ) → M, range b = range (fun t => (g.geodesicFlow p t).proj) ∧
      ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ) I b s) := by
  obtain ⟨b, -, hb, -, hbr, R, hRb, hR⟩ :=
    soulBase_closedGeodesic g hr hnorm p hℓ hunit hper hinj
  refine ⟨b, hbr, fun s => ?_⟩
  have hn : ((r - 1 : ℕ∞) : ℕ∞ω) ≠ 0 := by
    have h1 : (1 : ℕ∞) ≤ r - 1 := soulCarrier_one_le_sub_one hr
    have h1' : (1 : ℕ∞ω) ≤ ((r - 1 : ℕ∞) : ℕ∞ω) := by exact_mod_cast h1
    exact (zero_lt_one.trans_le h1').ne'
  have hbd : MDifferentiableAt 𝓘(ℝ, ℝ) I b s := (hb s).mdifferentiableAt hn
  have hRd : MDifferentiableAt I 𝓘(ℝ, ℝ) R (b s) :=
    (hR (b s) (hbr ▸ mem_range_self s)).mdifferentiableAt hn
  have hcomp := mfderiv_comp s hRd hbd
  have hid : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (R ∘ b) s = ContinuousLinearMap.id ℝ _ := by
    have heq : R ∘ b = id := funext hRb
    rw [heq, mfderiv_id]
  have key : ∀ u, mfderiv I 𝓘(ℝ, ℝ) R (b s) (mfderiv 𝓘(ℝ, ℝ) I b s u) = u := fun u => by
    have h := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) ((R ∘ b) s) =>
      L u) hcomp
    rw [hid] at h
    exact h.symm
  intro v w hvw
  rw [← key v, ← key w, hvw]

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

end

end SoulCarrierBaseApplications
