module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import DifferentialGeometry.Analysis.Integration.IntervalGreenIdentity
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Evolution
public import DifferentialGeometry.Analysis.Calculus.Derivative.Bounds
public import DifferentialGeometry.Analysis.Calculus.DiniComparison
public import DifferentialGeometry.Analysis.Calculus.LocalExtrema
public import DifferentialGeometry.Analysis.Integration.Periodic
public import DifferentialGeometry.Analysis.Integration.WeightedComparison

public section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]
variable [hBoundary : I.Boundaryless] {D : RealTimeInterval} {a b s u : ℝ}
include hBoundary

section MaxPrincipleHelpers

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] hBoundary in
private theorem mp_velocity_contMDiff (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (γ x) (mfderiv 𝓘(ℝ, ℝ) I γ x (1 : ℝ))) := by
  have hunit : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun x : ℝ => TotalSpace.mk' ℝ
        (E := (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) x (1 : ℝ)) := by
    intro x
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_id, ?_⟩
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const (c := (1 : ℝ)))
  change ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
    (tangentMap 𝓘(ℝ, ℝ) I γ ∘ fun x : ℝ =>
      TotalSpace.mk' ℝ (E := (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) x (1 : ℝ))
  exact (hγ.contMDiff_tangentMap (le_refl _)).comp hunit

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] hBoundary in
private theorem mp_inner_contDiff (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V W : ∀ x, TangentSpace I (γ x))
    (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (γ x) (V x)))
    (hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (γ x) (W x))) :
    ContDiff ℝ ∞ (fun x => g.inner (γ x) (V x) (W x)) := by
  have htotal : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun x => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
        (γ x) (g.inner (γ x) (V x) (W x))) := by
    apply ContMDiff.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
    · exact g.contMDiff.comp hg
    · exact hV
    · exact hW
  apply contMDiff_iff_contDiff.mp
  intro x
  have hx := htotal x
  simp only [contMDiffAt_totalSpace_iff] at hx
  exact hx.2

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] hBoundary in
private theorem mp_speed_contDiff (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (hi : c.ImmersedOn (I := I) (Icc s u)) (hc : c.SmoothOn (I := I) (Icc s u))
    (t : ℝ) (ht : t ∈ Icc s u) :
    ContDiff ℝ ∞ (fun x => c.speed g x t) := by
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x => c.lift x t) :=
    contMDiffOn_univ.mp (CurveMap.space_slice_contMDiffOn c (Icc s u) hc t ht)
  have hX : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (c.lift x t) (c.X (I := I) x t)) := by
    have h := mp_velocity_contMDiff (I := I) (fun x => c.lift x t) hγ
    simpa only [CurveMap.X] using h
  have hinner := mp_inner_contDiff (I := I) (g t) (fun x => c.lift x t)
    (fun x => c.X x t) (fun x => c.X x t) hγ hX hX
  exact hinner.sqrt (fun x => ne_of_gt ((g t).pos (c.lift x t) (c.X x t) (hi x t ht)))

end MaxPrincipleHelpers

omit hBoundary in
theorem rfs_csf_maximum_principle (g : ℝ → SmoothRiemannianMetric I M)
    (hsu : s < u) (c : CurveMap M) (hc : c.SmoothOn (I := I) (Icc s u))
    (hi : c.ImmersedOn (I := I) (Icc s u))
    (f d : CurveMap ℝ)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f.lift p.1 p.2) (univ ×ˢ Icc s u))
    (A : ℝ) (F y : ℝ → ℝ)
    (hy : ∀ t ∈ Icc s u, HasDerivWithinAt y (A * y t + F t) (Icc s u) t)
    (hpde : ∀ x t, t ∈ Icc s u →
      derivWithin (f.lift x) (Icc s u) t ≤
        c.ds g (c.ds g f.lift) x t + d.lift x t * c.ds g f.lift x t +
          A * f.lift x t + F t)
    (hinit : ∀ x, f.lift x s ≤ y s) :
    ∀ x t, t ∈ Icc s u → f.lift x t ≤ y t := by
  classical
  have _ : FiniteDimensional ℝ E := inferInstance
  have _ : CompleteSpace E := inferInstance
  have _ : SigmaCompactSpace M := inferInstance
  have _ : T2Space M := inferInstance
  have hyc : ContinuousOn y (Icc s u) := fun t ht => (hy t ht).continuousWithinAt
  have hliftper : ∀ (x t : ℝ), f.lift (x + 1) t = f.lift x t := by
    intro x t
    simp only [CurveMap.lift, AddCircle.coe_add_period]
  suffices hkey : ∀ η : ℝ, 0 < η → ∀ x ∈ Icc 0 1, ∀ t ∈ Icc s u,
      Real.exp (-A * (t - s)) * (f.lift x t - y t) ≤ η * (1 + (t - s)) by
    intro x t ht
    have hx : f.lift x t = f.lift (Int.fract x) t := by
      have hp : Function.Periodic (fun z => f.lift z t) 1 := fun z => hliftper z t
      have h1 := hp.int_mul ⌊x⌋ (Int.fract x)
      simp only [mul_one] at h1
      rw [Int.fract_add_floor x] at h1
      exact h1
    have hxI : Int.fract x ∈ Icc 0 1 :=
      ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hmain : Real.exp (-A * (t - s)) * (f.lift x t - y t) ≤ 0 := by
      rw [hx]
      have hpos1 : 0 < 1 + (t - s) := by linarith only [ht.1]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hη : 0 < ε / (1 + (t - s)) := div_pos hε hpos1
      have h1 := hkey (ε / (1 + (t - s))) hη (Int.fract x) hxI t ht
      have h2 : ε / (1 + (t - s)) * (1 + (t - s)) = ε := by field_simp
      simpa only [h2, zero_add] using h1
    have hmul : Real.exp (-A * (t - s)) * (f.lift x t - y t) ≤
        Real.exp (-A * (t - s)) * 0 := by simpa only [mul_zero] using hmain
    exact sub_nonpos.mp (le_of_mul_le_mul_left hmul (Real.exp_pos _))
  intro η hη x₁ hx₁ t₁ ht₁
  by_contra hcon
  rw [not_le] at hcon
  set W : ℝ → ℝ → ℝ := fun x t =>
    Real.exp (-A * (t - s)) * (f.lift x t - y t) - η * (1 + (t - s)) with hW
  have hWper : ∀ x t, W (x + 1) t = W x t := by
    intro x t
    simp only [hW, hliftper x t]
  have hcontW : ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2) (Icc 0 1 ×ˢ Icc s u) := by
    have hexp : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-A * (p.2 - s))) univ :=
      Real.continuous_exp.comp_continuousOn (by fun_prop)
    have hy2 : ContinuousOn (fun p : ℝ × ℝ => y p.2) (univ ×ˢ Icc s u) :=
      hyc.comp (f := fun p : ℝ × ℝ => p.2) continuous_snd.continuousOn
        (fun p hp => hp.2)
    have h1 : ContinuousOn (fun p : ℝ × ℝ =>
        Real.exp (-A * (p.2 - s)) * (f.lift p.1 p.2 - y p.2)) (univ ×ˢ Icc s u) :=
      (hexp.mono (Set.subset_univ _)).mul (hf.continuousOn.sub hy2)
    have h2 : ContinuousOn (fun p : ℝ × ℝ => η * (1 + (p.2 - s))) univ :=
      (continuous_const.mul (continuous_const.add
        (continuous_snd.sub continuous_const))).continuousOn
    refine (h1.sub (h2.mono (Set.subset_univ _))).mono ?_
    exact Set.prod_mono (Set.subset_univ _) Subset.rfl
  obtain ⟨p₀, hp₀K, hp₀max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, s), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hsu.le⟩⟩⟩ hcontW
  have hp₀max' : ∀ p ∈ (Icc 0 1 ×ˢ Icc s u),
      W p.1 p.2 ≤ W p₀.1 p₀.2 := fun _ hp => hp₀max hp
  have ht₀ : p₀.2 ∈ Icc s u := hp₀K.2
  have hx₀ : p₀.1 ∈ Icc 0 1 := hp₀K.1
  have hmaxT : IsMaxOn (fun t => W p₀.1 t) (Icc s u) p₀.2 :=
    fun t ht => hp₀max' (p₀.1, t) ⟨hx₀, ht⟩
  have hMpos : 0 < W p₀.1 p₀.2 := by
    have hle : W x₁ t₁ ≤ W p₀.1 p₀.2 := hp₀max' (x₁, t₁) ⟨hx₁, ht₁⟩
    have h1 : 0 < W x₁ t₁ := by
      simp only [hW]
      exact sub_pos.mpr hcon
    exact lt_of_lt_of_le h1 hle
  have hWs : W p₀.1 s < 0 := by
    have h1 : W p₀.1 s = (f.lift p₀.1 s - y s) - η := by
      simp only [hW, sub_self, mul_zero, Real.exp_zero, one_mul, add_zero, mul_one]
    rw [h1]
    linarith only [hinit p₀.1, hη]
  have ht₀pos : s < p₀.2 := by
    rcases lt_or_eq_of_le ht₀.1 with h | h
    · exact h
    · exfalso
      rw [← h] at hMpos
      exact (not_lt_of_ge hMpos.le) hWs
  have huniq : UniqueDiffWithinAt ℝ (Icc s u) p₀.2 := (uniqueDiffOn_Icc hsu) p₀.2 ht₀
  have hfdiff : HasDerivWithinAt (fun t => f.lift p₀.1 t)
      (derivWithin (f.lift p₀.1) (Icc s u) p₀.2) (Icc s u) p₀.2 := by
    have hcomp : ContDiffWithinAt ℝ ∞ (fun t : ℝ => f.lift p₀.1 t) (Icc s u) p₀.2 :=
      (hf (p₀.1, p₀.2) ⟨trivial, ht₀⟩).comp p₀.2
        (contDiffWithinAt_const.prodMk contDiffWithinAt_id)
        (fun t ht => ⟨trivial, ht⟩)
    exact (hcomp.differentiableWithinAt (by norm_num)).hasDerivWithinAt
  have hderivW : HasDerivWithinAt (fun t => W p₀.1 t)
      (Real.exp (-A * (p₀.2 - s)) * (-A * (f.lift p₀.1 p₀.2 - y p₀.2) +
        (derivWithin (f.lift p₀.1) (Icc s u) p₀.2 - (A * y p₀.2 + F p₀.2))) - η)
      (Icc s u) p₀.2 := by
    have h1 : HasDerivWithinAt (fun t : ℝ => Real.exp (-A * (t - s)))
        (Real.exp (-A * (p₀.2 - s)) * (-A)) (Icc s u) p₀.2 := by
      have h2 : HasDerivAt (fun t : ℝ => -A * (t - s)) (-A) p₀.2 := by
        simpa using ((hasDerivAt_id p₀.2).sub_const s).const_mul (-A)
      exact h2.exp.hasDerivWithinAt
    have h3 : HasDerivWithinAt (fun t => f.lift p₀.1 t - y t)
        (derivWithin (f.lift p₀.1) (Icc s u) p₀.2 - (A * y p₀.2 + F p₀.2))
        (Icc s u) p₀.2 :=
      hfdiff.sub (hy p₀.2 ht₀)
    have h4 : HasDerivWithinAt (fun t : ℝ => η * (1 + (t - s))) η (Icc s u) p₀.2 := by
      have h5 : HasDerivAt (fun t : ℝ => η * (1 + (t - s))) η p₀.2 := by
        simpa using (((hasDerivAt_id p₀.2).sub_const s).const_add 1).const_mul η
      exact h5.hasDerivWithinAt
    have h6 := (h1.mul h3).sub h4
    refine h6.congr_deriv ?_
    ring
  have hnonneg : 0 ≤ derivWithin (fun t => W p₀.1 t) (Icc s u) p₀.2 := by
    have htend := hasDerivWithinAt_iff_tendsto_slope.mp hderivW
    have hsub : (Icc s u \ {p₀.2}) ∩ Iio p₀.2 ⊆ Icc s u \ {p₀.2} :=
      Set.inter_subset_left
    have htend2 := htend.mono_left (nhdsWithin_mono p₀.2 hsub)
    have hcl : p₀.2 ∈ closure ((Icc s u \ {p₀.2}) ∩ Iio p₀.2) := by
      have hsub' : Ioo s p₀.2 ⊆ (Icc s u \ {p₀.2}) ∩ Iio p₀.2 := by
        intro t ht
        exact ⟨⟨⟨ht.1.le, ht.2.le.trans ht₀.2⟩, ne_of_lt ht.2⟩, ht.2⟩
      have h2 : p₀.2 ∈ closure (Ioo s p₀.2) := by
        rw [closure_Ioo (ne_of_lt ht₀pos)]
        exact right_mem_Icc.mpr ht₀pos.le
      exact closure_mono hsub' h2
    rw [hderivW.derivWithin huniq]
    refine ge_of_tendsto (hx := mem_closure_iff_nhdsWithin_neBot.mp hcl) htend2 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨⟨htJ, htne⟩, htlt⟩ := ht
    have hlt : t < p₀.2 := htlt
    have hle : W p₀.1 t ≤ W p₀.1 p₀.2 := hmaxT htJ
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hlt.le)
  have hlocalW : ∀ᶠ x in 𝓝 p₀.1, W x p₀.2 ≤ W p₀.1 p₀.2 := by
    rw [Metric.eventually_nhds_iff]
    refine ⟨1 / 2, by norm_num, fun y hy => ?_⟩
    rw [Real.dist_eq, abs_lt] at hy
    by_cases hy01 : y ∈ Icc 0 1
    · exact hp₀max' (y, p₀.2) ⟨hy01, ht₀⟩
    · rw [mem_Icc] at hy01
      have hy01' : 0 ≤ y → 1 < y := by
        intro h
        by_contra h1
        exact hy01 ⟨h, not_lt.mp h1⟩
      rcases lt_or_ge y 0 with hlt | hge
      · have hy1 : y + 1 ∈ Icc 0 1 :=
          ⟨by linarith only [hy.1, hx₀.1], by linarith only [hlt]⟩
        rw [← hWper y p₀.2]
        exact hp₀max' (y + 1, p₀.2) ⟨hy1, ht₀⟩
      · have hgt : 1 < y := hy01' hge
        have hy1 : y - 1 ∈ Icc 0 1 :=
          ⟨by linarith only [hgt], by linarith only [hy.2, hx₀.2]⟩
        have hshift : y - 1 + 1 = y := by ring
        rw [← hshift, hWper (y - 1) p₀.2]
        exact hp₀max' (y - 1, p₀.2) ⟨hy1, ht₀⟩
  have hlocmaxW : IsLocalMax (fun x => W x p₀.2) p₀.1 := hlocalW
  have hlocmaxf : IsLocalMax (fun x => f.lift x p₀.2) p₀.1 := by
    filter_upwards [hlocalW] with z hz
    simp only [hW] at hz
    have hexp : 0 < Real.exp (-A * (p₀.2 - s)) := Real.exp_pos _
    have h2 : Real.exp (-A * (p₀.2 - s)) * (f.lift z p₀.2 - y p₀.2) ≤
        Real.exp (-A * (p₀.2 - s)) * (f.lift p₀.1 p₀.2 - y p₀.2) := by linarith only [hz]
    have h3 := le_of_mul_le_mul_left h2 hexp
    linarith only [h3]
  have hslice2 : ContDiffAt ℝ 2 (fun x => f.lift x p₀.2) p₀.1 := by
    have hjoint : ContDiffWithinAt ℝ ∞ (fun p : ℝ × ℝ => f.lift p.1 p.2)
        (univ ×ˢ Icc s u) (p₀.1, p₀.2) := hf (p₀.1, p₀.2) ⟨trivial, ht₀⟩
    have hsnd : ContDiffWithinAt ℝ ∞ (fun x : ℝ => (x, p₀.2)) univ p₀.1 := by
      fun_prop
    have hmaps : MapsTo (fun x : ℝ => (x, p₀.2)) univ (univ ×ˢ Icc s u) :=
      fun _ _ => ⟨trivial, ht₀⟩
    have hcomp := hjoint.comp p₀.1 hsnd hmaps
    exact ((contDiffWithinAt_univ.mp hcomp).of_le (m := 2)
      (WithTop.coe_le_coe.mpr le_top))
  have hderiv0 : deriv (fun x => f.lift x p₀.2) p₀.1 = 0 := hlocmaxf.deriv_eq_zero
  have hsecond : deriv (deriv (fun x => f.lift x p₀.2)) p₀.1 ≤ 0 :=
    hlocmaxf.deriv_deriv_nonpos hslice2.continuousAt
  have hds0 : c.ds g f.lift p₀.1 p₀.2 = 0 := by
    simp only [CurveMap.ds, hderiv0, mul_zero]
  have hdsds : c.ds g (c.ds g f.lift) p₀.1 p₀.2 ≤ 0 := by
    have hσcont : ContinuousAt (fun y => c.speed g y p₀.2) p₀.1 :=
      (mp_speed_contDiff c g hi hc p₀.2 ht₀).continuous.continuousAt
    have hσpos : 0 < c.speed g p₀.1 p₀.2 := c.speed_pos g hi p₀.1 p₀.2 ht₀
    have hφderiv : HasDerivAt (fun y => deriv (fun z => f.lift z p₀.2) y)
        (deriv (deriv (fun z => f.lift z p₀.2)) p₀.1) p₀.1 :=
      ((hslice2.derivWithin (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasDerivAt
    have hkey := DifferentialGeometry.Analysis.deriv_inv_mul_nonpos_of_eq_zero hσcont hσpos hderiv0 hφderiv hsecond
    have hfund : c.ds g (c.ds g f.lift) p₀.1 p₀.2 =
        (c.speed g p₀.1 p₀.2)⁻¹ *
          deriv (fun y => (c.speed g y p₀.2)⁻¹ * deriv (fun z => f.lift z p₀.2) y) p₀.1 :=
      rfl
    rw [hfund]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hσpos.le) hkey
  have hbound : derivWithin (fun t => W p₀.1 t) (Icc s u) p₀.2 < 0 := by
    rw [hderivW.derivWithin huniq]
    have hexp : 0 < Real.exp (-A * (p₀.2 - s)) := Real.exp_pos _
    have hpde' := hpde p₀.1 p₀.2 ht₀
    have hA : -A * (f.lift p₀.1 p₀.2 - y p₀.2) +
          (derivWithin (f.lift p₀.1) (Icc s u) p₀.2 - (A * y p₀.2 + F p₀.2)) ≤
        -A * (f.lift p₀.1 p₀.2 - y p₀.2) +
          (c.ds g (c.ds g f.lift) p₀.1 p₀.2 +
            d.lift p₀.1 p₀.2 * c.ds g f.lift p₀.1 p₀.2 +
            A * f.lift p₀.1 p₀.2 + F p₀.2 - (A * y p₀.2 + F p₀.2)) :=
      by linarith only [hpde']
    have hB : -A * (f.lift p₀.1 p₀.2 - y p₀.2) +
          (c.ds g (c.ds g f.lift) p₀.1 p₀.2 +
            d.lift p₀.1 p₀.2 * c.ds g f.lift p₀.1 p₀.2 +
            A * f.lift p₀.1 p₀.2 + F p₀.2 - (A * y p₀.2 + F p₀.2)) =
        c.ds g (c.ds g f.lift) p₀.1 p₀.2 +
          d.lift p₀.1 p₀.2 * c.ds g f.lift p₀.1 p₀.2 := by ring
    have hC : Real.exp (-A * (p₀.2 - s)) * (c.ds g (c.ds g f.lift) p₀.1 p₀.2 +
          d.lift p₀.1 p₀.2 * c.ds g f.lift p₀.1 p₀.2) ≤ 0 := by
      rw [hds0, mul_zero, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hexp.le hdsds
    have hD := mul_le_mul_of_nonneg_left (hA.trans_eq hB) hexp.le
    linarith only [hD, hC, hη]
  exact (not_lt_of_ge hnonneg) hbound

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] hBoundary in
private theorem ds_neg (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (f : ℝ → ℝ → ℝ) :
    c.ds g (fun x t => -f x t) = fun x t => -c.ds g f x t := by
  funext x t
  simp only [CurveMap.ds, deriv.fun_neg, mul_neg]

omit hBoundary in
theorem scalar_lower_comparison (g : ℝ → SmoothRiemannianMetric I M)
    (hsu : s < u) (c : CurveMap M) (hc : c.SmoothOn (I := I) (Icc s u))
    (hi : c.ImmersedOn (I := I) (Icc s u))
    (f d : CurveMap ℝ)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f.lift p.1 p.2) (univ ×ˢ Icc s u))
    (A : ℝ) (F y : ℝ → ℝ)
    (hy : ∀ t ∈ Icc s u, HasDerivWithinAt y (A * y t + F t) (Icc s u) t)
    (hpde : ∀ x t, t ∈ Icc s u →
      c.ds g (c.ds g f.lift) x t + d.lift x t * c.ds g f.lift x t +
        A * f.lift x t + F t ≤ derivWithin (f.lift x) (Icc s u) t)
    (hinit : ∀ x, y s ≤ f.lift x s) :
    ∀ x t, t ∈ Icc s u → y t ≤ f.lift x t := by
  let fn : CurveMap ℝ := fun z t => -f z t
  have hfn : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => fn.lift p.1 p.2) (univ ×ˢ Icc s u) := hf.neg
  have hyn : ∀ t ∈ Icc s u,
      HasDerivWithinAt (fun r => -y r) (A * (-y t) + (-F t)) (Icc s u) t := by
    intro t ht
    convert! (hy t ht).neg using 1
    simp only [neg_add, mul_neg]
  have hpden : ∀ x t, t ∈ Icc s u →
      derivWithin (fn.lift x) (Icc s u) t ≤
        c.ds g (c.ds g fn.lift) x t + d.lift x t * c.ds g fn.lift x t +
          A * fn.lift x t + (-F t) := by
    intro x t ht
    have h := hpde x t ht
    change derivWithin (fun r => -f.lift x r) (Icc s u) t ≤
      c.ds g (c.ds g (fun z r => -f.lift z r)) x t +
        d.lift x t * c.ds g (fun z r => -f.lift z r) x t + A * (-f.lift x t) + (-F t)
    rw [derivWithin.fun_neg, ds_neg g c f.lift, ds_neg g c (c.ds g f.lift)]
    nlinarith
  have hn := rfs_csf_maximum_principle g hsu c hc hi fn d hfn A
    (fun r => -F r) (fun r => -y r) hyn hpden (fun x => neg_le_neg (hinit x))
  intro x t ht
  exact neg_le_neg_iff.mp (hn x t ht)

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
