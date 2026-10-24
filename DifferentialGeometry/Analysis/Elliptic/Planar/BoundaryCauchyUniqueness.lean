import Mathlib.Analysis.Analytic.Uniqueness
import DifferentialGeometry.Analysis.Complex.FirstOrderSystems.BoundedCoefficient
import DifferentialGeometry.Analysis.Complex.FirstOrderSystems.BoundedGauge
import DifferentialGeometry.Analysis.Complex.FirstOrderSystems.WeakGaugeApproximation
import DifferentialGeometry.Analysis.Complex.WeakHolomorphic.Continuous
import DifferentialGeometry.Analysis.Elliptic.Planar.BoundaryCauchyTransport
import DifferentialGeometry.Analysis.Elliptic.Planar.BoundaryCauchy.Uniqueness

set_option autoImplicit false
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

private theorem isothermal_pullback_zero
    {w : ℂ → ℝ} {e : OpenPartialHomeomorph ℂ ℂ} {s : Set ℂ} {a : ℂ} {r : ℝ}
    (hw : ContDiffOn ℝ ∞ w e.source)
    (he : ContDiffOn ℝ ∞ e e.source)
    (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (hball : ∀ y ∈ ball (e a) r ∩ s,
      (fun y : ℂ => w (e.symm y)) y = 0 ∧
        fderiv ℝ (fun y : ℂ => w (e.symm y)) y = 0)
    {x : ℂ} (hx : x ∈ e.source) (hxe : e x ∈ ball (e a) r ∩ s) :
    w x = 0 ∧ fderiv ℝ w x = 0 := by
  let v : ℂ → ℝ := fun y => w (e.symm y)
  have hv : ContDiffOn ℝ ∞ v e.target := hw.comp hei (fun y hy => e.map_target hy)
  have hmap : ∀ z ∈ e.source, v (e z) = w z := fun z hz => congrArg w (e.left_inv hz)
  obtain ⟨hv0, hdv0⟩ := hball (e x) hxe
  refine ⟨(hmap x hx).symm.trans hv0, ?_⟩
  have hnearMap : (fun z => v (e z)) =ᶠ[𝓝 x] w := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    exact hmap z hz
  rw [← hnearMap.fderiv_eq, fderiv_fun_comp x
    ((hv.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp))
    ((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)), hdv0]
  rfl

private theorem map_mem_closure_interior_compl
    (e : OpenPartialHomeomorph ℂ ℂ) {S s : Set ℂ} {a : ℂ}
    (hs : s = e '' (e.source ∩ S)) (ha : a ∈ e.source)
    (haOther : a ∈ closure (interior Sᶜ)) :
    e a ∈ closure (interior sᶜ) := by
  apply _root_.mem_closure_iff.mpr
  intro N hN heaN
  let M : Set ℂ := e.source ∩ e ⁻¹' N
  have hM : IsOpen M := e.isOpen_inter_preimage hN
  have haM : a ∈ M := ⟨ha, heaN⟩
  obtain ⟨b, hbM, hbInt⟩ := mem_closure_iff.mp haOther M hM haM
  have hMopen : IsOpen (e '' (e.source ∩ interior Sᶜ)) :=
    e.isOpen_image_source_inter isOpen_interior
  have heb : e b ∈ e '' (e.source ∩ interior Sᶜ) := ⟨b, ⟨hbM.1, hbInt⟩, rfl⟩
  have hsub : e '' (e.source ∩ interior Sᶜ) ⊆ sᶜ := by
    rintro y ⟨x, ⟨hx, hxS⟩, rfl⟩ hys
    rw [hs] at hys
    obtain ⟨x', ⟨hx', hx'S⟩, hx'eq⟩ := hys
    have hxx' : x = x' := e.injOn hx hx' hx'eq.symm
    subst hxx'
    exact interior_subset hxS hx'S
  exact ⟨e b, hbM.2, interior_maximal hsub hMopen heb⟩

theorem planar_boundary_cauchy_zero_germ
    {U : Set ℂ} (hU : IsOpen U) {v : ℂ → ℝ} {B : ℂ → ℂ} {q : ℂ → ℝ}
    (hv : ContDiffOn ℝ ∞ v U) (hB : ContDiffOn ℝ ∞ B U)
    (hq : ContDiffOn ℝ ∞ q U)
    (hpde : ∀ z ∈ U, 0 < z.im →
      Laplacian.laplacian v z + fderiv ℝ v z (B z) + q z * v z = 0)
    (hzero : ∀ z ∈ U, z.im = 0 → v z = 0 ∧ fderiv ℝ v z = 0)
    {a : ℂ} (ha : a ∈ U) (haim : a.im = 0) :
    ∃ r : ℝ, 0 < r ∧ ball a r ⊆ U ∧
      ∀ z ∈ ball a r, 0 ≤ z.im → v z = 0 ∧ fderiv ℝ v z = 0 :=
  local_eq_zero_of_elliptic_of_boundary_cauchy hU hv hB hq hpde hzero ha haim

theorem planar_boundary_cauchy_zero_germ_on_regular_side_in_same_isothermal_coordinates
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (beta : ℂ → Fin 2 → ℝ) (c w : ℂ → ℝ)
    (e : OpenPartialHomeomorph ℂ ℂ) (lam : ℂ → ℝ)
    (S : Set ℂ) (hS : IsOpen S) (hSU : S ⊆ e.source)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) e.source)
    (hbeta : ∀ i, ContDiffOn ℝ ∞ (fun x => beta x i) e.source)
    (hc : ContDiffOn ℝ ∞ c e.source) (hw : ContDiffOn ℝ ∞ w e.source)
    (hpos : ∀ x ∈ e.source, (A x).PosDef)
    (hpde : ∀ x ∈ S, planarScalarOperator A beta c w x = 0)
    (hzero : ∀ x ∈ e.source ∩ frontier S, w x = 0 ∧ fderiv ℝ w x = 0)
    (hcurve : ∀ x ∈ e.source ∩ frontier S, ∃ (γ : ℝ → ℂ) (τ : ℂ),
      γ 0 = x ∧ HasDerivAt γ τ 0 ∧ τ ≠ 0 ∧
        ∀ᶠ t in 𝓝 0, γ t ∈ e.source ∩ frontier S)
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (hlam : ContDiffOn ℝ ∞ lam e.source) (hlampos : ∀ x ∈ e.source, 0 < lam x)
    (hprincipal : ∀ x ∈ e.source, ∀ H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
      (∑ i : Fin 2, ∑ j : Fin 2, A x i j *
        H (fderiv ℝ e x ((![1, Complex.I] : Fin 2 → ℂ) i))
          (fderiv ℝ e x ((![1, Complex.I] : Fin 2 → ℂ) j))) =
        lam x * (H 1 1 + H Complex.I Complex.I))
    {a : ℂ} (ha : a ∈ e.source) (haOther : a ∈ closure (interior Sᶜ)) :
    let v : ℂ → ℝ := fun y => w (e.symm y)
    let s := e '' (e.source ∩ S)
    ∃ r : ℝ, 0 < r ∧ ball (e a) r ⊆ e.target ∧
      (∀ y ∈ ball (e a) r ∩ s, v y = 0 ∧ fderiv ℝ v y = 0) ∧
      ∃ T : Set ℂ, IsOpen T ∧ a ∈ T ∧ T ⊆ e.source ∧
        ∀ x ∈ T ∩ closure S, w x = 0 ∧ fderiv ℝ w x = 0 := by
  classical
  intro v s
  let B : ℂ → ℂ := fun y => (lam (e.symm y))⁻¹ •
    planarCoordinateDrift A beta e (e.symm y)
  let q : ℂ → ℝ := fun y => c (e.symm y) / lam (e.symm y)
  obtain ⟨hs, hst, hv, hB, hq, hPDE, hjets, hmap, hmem⟩ :=
    planarScalarOperator_isothermal_cauchy_data_on_regular_side A beta c w e lam S hS hSU
      hA hbeta hc hw hpos hpde hzero hcurve he hei hlam hlampos hprincipal
  have hea := e.map_source ha
  have hsdef : s = e '' (e.source ∩ S) := rfl
  have haOther' : e a ∈ closure (interior sᶜ) :=
    map_mem_closure_interior_compl e hsdef ha haOther
  obtain ⟨r, hr, hrV, hball⟩ :=
    eq_zero_on_ball_of_elliptic_of_boundary_cauchy_on_open_set
      e.open_target hs hv hB hq hPDE hjets hea haOther'
  let T : Set ℂ := e.source ∩ e ⁻¹' ball (e a) (r / 2)
  refine ⟨r, hr, hrV, hball, T, e.isOpen_inter_preimage isOpen_ball,
    ⟨ha, mem_ball_self (half_pos hr)⟩, inter_subset_left, ?_⟩
  intro x hx
  by_cases hxS : x ∈ S
  · have hxball : e x ∈ ball (e a) r :=
      ball_subset_ball (by linarith : r / 2 ≤ r) hx.1.2
    have hxs : e x ∈ s := by
      rw [hmem (e x) (e.map_source hx.1.1), e.left_inv hx.1.1]
      exact hxS
    exact isothermal_pullback_zero hw he hei hball hx.1.1 ⟨hxball, hxs⟩
  · have hxfront : x ∈ frontier S := by
      rw [frontier, hS.interior_eq]
      exact ⟨hx.2, hxS⟩
    exact hzero x ⟨hx.1.1, hxfront⟩

theorem planar_boundary_cauchy_zero_germ_in_same_isothermal_coordinates
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (beta : ℂ → Fin 2 → ℝ) (c w : ℂ → ℝ)
    (e : OpenPartialHomeomorph ℂ ℂ) (lam : ℂ → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) e.source)
    (hbeta : ∀ i, ContDiffOn ℝ ∞ (fun x => beta x i) e.source)
    (hc : ContDiffOn ℝ ∞ c e.source) (hw : ContDiffOn ℝ ∞ w e.source)
    (hpos : ∀ x ∈ e.source, (A x).PosDef)
    (hpde : ∀ x ∈ e.source, 0 < x.im → planarScalarOperator A beta c w x = 0)
    (hzero : ∀ x ∈ e.source, x.im = 0 → w x = 0 ∧ fderiv ℝ w x = 0)
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (hlam : ContDiffOn ℝ ∞ lam e.source) (hlampos : ∀ x ∈ e.source, 0 < lam x)
    (hprincipal : ∀ x ∈ e.source, ∀ H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
      (∑ i : Fin 2, ∑ j : Fin 2, A x i j *
        H (fderiv ℝ e x ((![1, Complex.I] : Fin 2 → ℂ) i))
          (fderiv ℝ e x ((![1, Complex.I] : Fin 2 → ℂ) j))) =
        lam x * (H 1 1 + H Complex.I Complex.I))
    {a : ℂ} (ha : a ∈ e.source) (haim : a.im = 0) :
    let v : ℂ → ℝ := fun y => w (e.symm y)
    let s := e '' (e.source ∩ {x : ℂ | 0 < x.im})
    ∃ r : ℝ, 0 < r ∧ ball (e a) r ⊆ e.target ∧
      (∀ y ∈ ball (e a) r ∩ s, v y = 0 ∧ fderiv ℝ v y = 0) ∧
      ∃ T : Set ℂ, IsOpen T ∧ a ∈ T ∧ T ⊆ e.source ∧
        ∀ x ∈ T, 0 ≤ x.im → w x = 0 ∧ fderiv ℝ w x = 0 := by
  classical
  intro v s
  let H : Set ℂ := {x : ℂ | 0 < x.im}
  let S : Set ℂ := e.source ∩ H
  have hS : IsOpen S := e.open_source.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hSU : S ⊆ e.source := inter_subset_left
  have hfront : e.source ∩ frontier S = e.source ∩ {x : ℂ | x.im = 0} := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ frontier (H ∩ e.source) := by
        have hS_eq : S = H ∩ e.source := inter_comm _ _
        simpa only [hS_eq] using hx.2
      have hmem : x ∈ frontier (H ∩ e.source) ∩ e.source := ⟨hx', hx.1⟩
      rw [frontier_inter_open_inter (s := H) (t := e.source) e.open_source] at hmem
      exact ⟨hx.1, by
        simpa only [H, Complex.frontier_setOfPred_lt_im, mem_ofPred_eq] using hmem.1⟩
    · intro hx
      have hxH : x ∈ frontier H := by
        simpa only [H, Complex.frontier_setOfPred_lt_im, mem_ofPred_eq] using hx.2
      have hmem : x ∈ frontier (H ∩ e.source) ∩ e.source := by
        rw [frontier_inter_open_inter (s := H) (t := e.source) e.open_source]
        exact ⟨hxH, hx.1⟩
      have hS_eq : S = H ∩ e.source := inter_comm _ _
      exact ⟨hx.1, by simpa only [hS_eq] using hmem.1⟩
  have hzero' : ∀ x ∈ e.source ∩ frontier S, w x = 0 ∧ fderiv ℝ w x = 0 := by
    intro x hx
    have hx' := hx
    rw [hfront] at hx'
    exact hzero x hx.1 hx'.2
  have hcurve : ∀ x ∈ e.source ∩ frontier S, ∃ (γ : ℝ → ℂ) (τ : ℂ),
      γ 0 = x ∧ HasDerivAt γ τ 0 ∧ τ ≠ 0 ∧
        ∀ᶠ t in 𝓝 0, γ t ∈ e.source ∩ frontier S := by
    intro x hx
    have him : x.im = 0 := by
      have hx' := hx
      rw [hfront] at hx'
      exact hx'.2
    refine ⟨fun t : ℝ => x + (t : ℂ), 1, by simp, ?_, one_ne_zero, ?_⟩
    · have hd : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
        have h := Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
        change HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 at h
        exact h
      simpa only [zero_add] using hd.const_add x
    · have hc : ContinuousAt (fun t : ℝ => x + (t : ℂ)) 0 := by
        have h := (continuous_const (y := x)).add Complex.continuous_ofReal
        have hh := h.continuousAt (x := (0 : ℝ))
        change ContinuousAt (fun t : ℝ => x + (t : ℂ)) 0 at hh
        exact hh
      have hx0 : (fun t : ℝ => x + (t : ℂ)) 0 ∈ e.source := by simpa using hx.1
      have htend := hc.eventually (e.open_source.mem_nhds hx0)
      change ∀ᶠ t : ℝ in 𝓝 0, x + (t : ℂ) ∈ e.source at htend
      filter_upwards [htend] with t ht
      refine ⟨ht, ?_⟩
      have hmem : x + (t : ℂ) ∈ e.source ∩ {x : ℂ | x.im = 0} := by
        refine ⟨ht, ?_⟩
        simp [him]
      have hmem' : x + (t : ℂ) ∈ e.source ∩ frontier S := by
        rwa [hfront]
      exact hmem'.2
  have haOther : a ∈ closure (interior Sᶜ) := by
    have h1 : a ∈ closure {x : ℂ | x.im < 0} := by
      rw [Complex.closure_setOfPred_im_lt]
      exact haim.le
    have hsub : {x : ℂ | x.im < 0} ⊆ interior Sᶜ := by
      intro z hz
      refine interior_maximal ?_ (isOpen_lt Complex.continuous_im continuous_const) hz
      intro y hy hys
      change y.im < 0 at hy
      change y ∈ e.source ∩ {x : ℂ | 0 < x.im} at hys
      exact not_lt_of_ge hys.2.le hy
    exact closure_mono hsub h1
  have hmain := planar_boundary_cauchy_zero_germ_on_regular_side_in_same_isothermal_coordinates
    A beta c w e lam S hS hSU hA hbeta hc hw hpos
    (fun x hx => hpde x hx.1 hx.2) hzero' hcurve he hei hlam hlampos hprincipal ha haOther
  dsimp only at hmain
  obtain ⟨r, hr, hrV, hball, T, hT, haT, hTsub, hval⟩ := hmain
  refine ⟨r, hr, hrV, ?_, T, hT, haT, hTsub, ?_⟩
  · simpa only [S, H, ← Set.inter_assoc, Set.inter_self] using hball
  · intro x hx him
    have hxcl : x ∈ closure S := by
      rcases him.eq_or_lt with him | him
      · have hxfront : x ∈ frontier S := by
          have hmem : x ∈ e.source ∩ frontier S := by
            rw [hfront]
            exact ⟨hTsub hx, him.symm⟩
          exact hmem.2
        exact frontier_subset_closure hxfront
      · exact subset_closure ⟨hTsub hx, him⟩
    exact hval x ⟨hx, hxcl⟩

end DifferentialGeometry.Analysis
