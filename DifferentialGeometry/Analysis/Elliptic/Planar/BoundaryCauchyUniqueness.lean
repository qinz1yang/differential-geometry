module

public import Mathlib.Analysis.Analytic.Uniqueness
public import DifferentialGeometry.Analysis.Elliptic.Planar.BoundaryCauchyJets
public import DifferentialGeometry.Analysis.Elliptic.Planar.BoundaryCauchy.Uniqueness

@[expose] public section

section

set_option autoImplicit false
noncomputable section

open Set Filter InnerProductSpace
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

private theorem secondJet_comp_zero
    {w : ℂ → ℝ} {f : ℂ → ℂ} {y : ℂ}
    (hw : ContDiffAt ℝ 2 w (f y)) (hf : ContDiffAt ℝ 2 f y)
    (hd0 : fderiv ℝ w (f y) = 0) (hdd0 : fderiv ℝ (fderiv ℝ w) (f y) = 0) :
    fderiv ℝ (fun z => w (f z)) y = 0 ∧
      fderiv ℝ (fderiv ℝ (fun z => w (f z))) y = 0 := by
  have hwd := (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfd := hf.differentiableAt (by norm_num)
  have hfdd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hnear : fderiv ℝ (fun z => w (f z)) =ᶠ[𝓝 y]
      fun z => (fderiv ℝ w (f z)).comp (fderiv ℝ f z) := by
    filter_upwards [hf.eventually (by norm_num),
      hf.continuousAt (hw.eventually (by norm_num))] with z hfz hwz
    change ContDiffAt ℝ 2 w (f z) at hwz
    exact fderiv_fun_comp z (hwz.differentiableAt (by norm_num))
      (hfz.differentiableAt (by norm_num))
  constructor
  · rw [fderiv_fun_comp y (hw.differentiableAt (by norm_num)) hfd, hd0]
    rfl
  · have hsecond := ((hwd.hasFDerivAt.comp y hfd.hasFDerivAt).clm_comp
      hfdd.hasFDerivAt).fderiv
    simp only [Function.comp_def] at hsecond
    rw [hnear.fderiv_eq, hsecond]
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply, hd0, hdd0, zero_apply, add_zero]

theorem planarScalarOperator_isothermal_cauchy_data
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
        lam x * (H 1 1 + H Complex.I Complex.I)) :
    let v : ℂ → ℝ := fun y => w (e.symm y)
    let B : ℂ → ℂ := fun y => (lam (e.symm y))⁻¹ •
      planarCoordinateDrift A beta e (e.symm y)
    let q : ℂ → ℝ := fun y => c (e.symm y) / lam (e.symm y)
    let s := e '' (e.source ∩ {x : ℂ | 0 < x.im})
    IsOpen s ∧ s ⊆ e.target ∧
      ContDiffOn ℝ ∞ v e.target ∧ ContDiffOn ℝ ∞ B e.target ∧
      ContDiffOn ℝ ∞ q e.target ∧
      (∀ y ∈ s, Laplacian.laplacian v y + fderiv ℝ v y (B y) + q y * v y = 0) ∧
      (∀ y ∈ e.target ∩ frontier s,
        planarGradientSection v y = 0 ∧ fderiv ℝ (planarGradientSection v) y = 0) ∧
      (∀ x ∈ e.source, v (e x) = w x) ∧
      (∀ y ∈ e.target, y ∈ s ↔ 0 < (e.symm y).im) := by
  intro v B q s
  have hsdef : s = e.target ∩ e.symm ⁻¹' {x : ℂ | 0 < x.im} :=
    e.image_source_inter_eq' _
  have hs : IsOpen s := e.isOpen_image_source_inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hst : s ⊆ e.target := by rw [hsdef]; exact inter_subset_left
  have hmem (y : ℂ) (hy : y ∈ e.target) : y ∈ s ↔ 0 < (e.symm y).im := by
    rw [hsdef]
    exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
  have hv : ContDiffOn ℝ ∞ v e.target := hw.comp hei (fun y hy => e.map_target hy)
  have hB : ContDiffOn ℝ ∞ B e.target :=
    ((hlam.inv (fun x hx => (hlampos x hx).ne')).smul
      (contDiffOn_planarCoordinateDrift e.open_source hA hbeta he)).comp hei
        (fun y hy => e.map_target hy)
  have hq : ContDiffOn ℝ ∞ q e.target :=
    (hc.div hlam (fun x hx => (hlampos x hx).ne')).comp hei (fun y hy => e.map_target hy)
  have hPDE : ∀ y ∈ s,
      Laplacian.laplacian v y + fderiv ℝ v y (B y) + q y * v y = 0 := by
    intro y hys
    have hy := hst hys
    have hx := e.map_target hy
    have hpush := planarScalarOperator_pushforward A beta c e
      (hw.of_le (by simp)) (he.of_le (by simp)) (hei.of_le (by simp)) hy
    change planarScalarOperator A beta c w (e.symm y) = _ at hpush
    rw [hpde _ hx ((hmem y hy).mp hys), hprincipal _ hx] at hpush
    have hlap : Laplacian.laplacian v y =
        fderiv ℝ (fderiv ℝ v) y 1 1 + fderiv ℝ (fderiv ℝ v) y Complex.I Complex.I := by
      rw [laplacian_eq_iteratedFDeriv_complexPlane]
      simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hlap]
    change _ + fderiv ℝ v y ((lam (e.symm y))⁻¹ •
      planarCoordinateDrift A beta e (e.symm y)) +
        (c (e.symm y) / lam (e.symm y)) * v y = 0
    rw [map_smul, smul_eq_mul]
    have hn := (hlampos _ hx).ne'
    apply mul_left_cancel₀ hn
    rw [mul_zero]
    calc
      _ = lam (e.symm y) *
          (fderiv ℝ (fderiv ℝ v) y 1 1 + fderiv ℝ (fderiv ℝ v) y Complex.I Complex.I) +
          fderiv ℝ v y (planarCoordinateDrift A beta e (e.symm y)) + c (e.symm y) * v y := by
            field_simp [hn]
      _ = 0 := hpush.symm
  have hwjet := fderiv_fderiv_eq_zero_on_flat_seam_of_planarScalarOperator
    e.open_source hA hbeta hc hw hpos hpde hzero
  refine ⟨hs, hst, hv, hB, hq, hPDE, ?_,
    fun x hx => congrArg w (e.left_inv hx), hmem⟩
  intro y hy
  have hyfront := hy.2
  rw [frontier, hs.interior_eq] at hyfront
  have hnpos : ¬ 0 < (e.symm y).im := fun hh => hyfront.2 ((hmem y hy.1).mpr hh)
  have hnneg : ¬ (e.symm y).im < 0 := by
    intro hh
    let N := e.target ∩ e.symm ⁻¹' {x : ℂ | x.im < 0}
    have hN : IsOpen N := e.isOpen_inter_preimage_symm
      (isOpen_lt Complex.continuous_im continuous_const)
    obtain ⟨z, hzN, hzs⟩ := mem_closure_iff.mp hyfront.1 N hN ⟨hy.1, hh⟩
    exact (not_lt_of_ge ((hmem z (hst hzs)).mp hzs).le) hzN.2
  have him : (e.symm y).im = 0 := le_antisymm (le_of_not_gt hnpos) (le_of_not_gt hnneg)
  have hx := e.map_target hy.1
  obtain ⟨hw0, hd0⟩ := hzero _ hx him
  have hww : ContDiffAt ℝ 2 w (e.symm y) :=
    (hw.contDiffAt (e.open_source.mem_nhds hx)).of_le (by simp)
  have hee : ContDiffAt ℝ 2 e.symm y :=
    (hei.contDiffAt (e.open_target.mem_nhds hy.1)).of_le (by simp)
  obtain ⟨hv0, hvv0⟩ := secondJet_comp_zero hww hee hd0 (hwjet _ hx him)
  exact planarGradientSection_firstJet_zero_of_secondJet_zero
    ((hv.contDiffAt (e.open_target.mem_nhds hy.1)).of_le (by simp)) hw0 hv0 hvv0

theorem planarScalarOperator_isothermal_cauchy_data_on_regular_side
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
        lam x * (H 1 1 + H Complex.I Complex.I)) :
    let v : ℂ → ℝ := fun y => w (e.symm y)
    let B : ℂ → ℂ := fun y => (lam (e.symm y))⁻¹ •
      planarCoordinateDrift A beta e (e.symm y)
    let q : ℂ → ℝ := fun y => c (e.symm y) / lam (e.symm y)
    let s := e '' (e.source ∩ S)
    IsOpen s ∧ s ⊆ e.target ∧
      ContDiffOn ℝ ∞ v e.target ∧ ContDiffOn ℝ ∞ B e.target ∧
      ContDiffOn ℝ ∞ q e.target ∧
      (∀ y ∈ s, Laplacian.laplacian v y + fderiv ℝ v y (B y) + q y * v y = 0) ∧
      (∀ y ∈ e.target ∩ frontier s,
        planarGradientSection v y = 0 ∧ fderiv ℝ (planarGradientSection v) y = 0) ∧
      (∀ x ∈ e.source, v (e x) = w x) ∧
      (∀ y ∈ e.target, y ∈ s ↔ e.symm y ∈ S) := by
  intro v B q s
  have hsdef : s = e.target ∩ e.symm ⁻¹' S :=
    e.image_source_inter_eq' _
  have hs : IsOpen s := e.isOpen_image_source_inter hS
  have hst : s ⊆ e.target := by rw [hsdef]; exact inter_subset_left
  have hmem (y : ℂ) (hy : y ∈ e.target) : y ∈ s ↔ e.symm y ∈ S := by
    rw [hsdef]
    exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
  have hv : ContDiffOn ℝ ∞ v e.target := hw.comp hei (fun y hy => e.map_target hy)
  have hB : ContDiffOn ℝ ∞ B e.target :=
    ((hlam.inv (fun x hx => (hlampos x hx).ne')).smul
      (contDiffOn_planarCoordinateDrift e.open_source hA hbeta he)).comp hei
        (fun y hy => e.map_target hy)
  have hq : ContDiffOn ℝ ∞ q e.target :=
    (hc.div hlam (fun x hx => (hlampos x hx).ne')).comp hei (fun y hy => e.map_target hy)
  have hPDE : ∀ y ∈ s,
      Laplacian.laplacian v y + fderiv ℝ v y (B y) + q y * v y = 0 := by
    intro y hys
    have hy := hst hys
    have hx := e.map_target hy
    have hpush := planarScalarOperator_pushforward A beta c e
      (hw.of_le (by simp)) (he.of_le (by simp)) (hei.of_le (by simp)) hy
    change planarScalarOperator A beta c w (e.symm y) = _ at hpush
    rw [hpde _ ((hmem y hy).mp hys), hprincipal _ hx] at hpush
    have hlap : Laplacian.laplacian v y =
        fderiv ℝ (fderiv ℝ v) y 1 1 + fderiv ℝ (fderiv ℝ v) y Complex.I Complex.I := by
      rw [laplacian_eq_iteratedFDeriv_complexPlane]
      simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hlap]
    change _ + fderiv ℝ v y ((lam (e.symm y))⁻¹ •
      planarCoordinateDrift A beta e (e.symm y)) +
        (c (e.symm y) / lam (e.symm y)) * v y = 0
    rw [map_smul, smul_eq_mul]
    have hn := (hlampos _ hx).ne'
    apply mul_left_cancel₀ hn
    rw [mul_zero]
    calc
      _ = lam (e.symm y) *
          (fderiv ℝ (fderiv ℝ v) y 1 1 + fderiv ℝ (fderiv ℝ v) y Complex.I Complex.I) +
          fderiv ℝ v y (planarCoordinateDrift A beta e (e.symm y)) + c (e.symm y) * v y := by
            field_simp [hn]
      _ = 0 := hpush.symm
  have hwjet := fderiv_fderiv_eq_zero_on_regular_frontier_of_planarScalarOperator
    e.open_source hSU hA hbeta hc hw hpos hpde hzero hcurve
  refine ⟨hs, hst, hv, hB, hq, hPDE, ?_,
    fun x hx => congrArg w (e.left_inv hx), hmem⟩
  intro y hy
  have hyfront := hy.2
  rw [frontier, hs.interior_eq] at hyfront
  have hx := e.map_target hy.1
  have hxcl : e.symm y ∈ closure S := by
    apply mem_closure_iff.mpr
    intro N hN hxN
    have hM : IsOpen (e '' (e.source ∩ N)) := e.isOpen_image_source_inter hN
    have hyM : y ∈ e '' (e.source ∩ N) :=
      ⟨e.symm y, ⟨hx, hxN⟩, e.right_inv hy.1⟩
    obtain ⟨z, hzM, hzs⟩ := mem_closure_iff.mp hyfront.1 _ hM hyM
    obtain ⟨x, hxN', hxeq⟩ := hzM
    have hzN : e.symm z ∈ N := by
      rw [← hxeq, e.left_inv hxN'.1]
      exact hxN'.2
    exact ⟨e.symm z, hzN, (hmem z (hst hzs)).mp hzs⟩
  have hxnS : e.symm y ∉ S := fun hh => hyfront.2 ((hmem y hy.1).mpr hh)
  have hxfront : e.symm y ∈ frontier S := by
    rw [frontier, hS.interior_eq]
    exact ⟨hxcl, hxnS⟩
  obtain ⟨hw0, hd0⟩ := hzero _ ⟨hx, hxfront⟩
  have hww : ContDiffAt ℝ 2 w (e.symm y) :=
    (hw.contDiffAt (e.open_source.mem_nhds hx)).of_le (by simp)
  have hee : ContDiffAt ℝ 2 e.symm y :=
    (hei.contDiffAt (e.open_target.mem_nhds hy.1)).of_le (by simp)
  obtain ⟨hv0, hvv0⟩ := secondJet_comp_zero hww hee hd0 (hwjet _ ⟨hx, hxfront⟩)
  exact planarGradientSection_firstJet_zero_of_secondJet_zero
    ((hv.contDiffAt (e.open_target.mem_nhds hy.1)).of_le (by simp)) hw0 hv0 hvv0

end DifferentialGeometry.Analysis
end
end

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
