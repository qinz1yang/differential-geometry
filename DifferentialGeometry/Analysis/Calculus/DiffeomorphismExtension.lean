import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Calculus.FDeriv.Basic
import DifferentialGeometry.Analysis.Calculus.CompactDerivativeBound
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density
import DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.TransitionDiffeo

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff Topology

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

open DifferentialGeometry.Analysis.Sobolev.Euclidean


private lemma isCompact_univ_euclid_zero :
    IsCompact (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) := by
  have h : (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = {0} := by
    ext x
    simp [Subsingleton.elim x 0]
  rw [h]
  exact isCompact_singleton

private lemma exists_smooth_cutoff_all {d : ℕ} {K U : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (δ : ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ),
      0 < δ ∧
      Metric.cthickening δ K ⊆ U ∧
      ContDiff ℝ ∞ η ∧
      HasCompactSupport η ∧
      Set.range η ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ Metric.cthickening δ K, η x = 1) ∧
      tsupport η ⊆ U := by
  by_cases hd : d = 0
  · subst hd
    by_cases hKne : K.Nonempty
    · have hUuniv : U = univ := by
        rcases hKne with ⟨x, hx⟩
        refine Set.eq_univ_of_forall fun y => ?_
        simpa [Subsingleton.elim y x] using hKU hx
      have hts_one : tsupport (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : ℝ)) = univ := by
        rw [tsupport, Function.support_const one_ne_zero, closure_univ]
      refine ⟨1, fun _ => 1, one_pos, ?_, contDiff_const, ?_, ?_, ?_, ?_⟩
      · rw [hUuniv]
        exact subset_univ _
      · rw [HasCompactSupport, hts_one]
        exact isCompact_univ_euclid_zero
      · rintro x ⟨y, rfl⟩
        norm_num
      · intro x _
        rfl
      · rw [hUuniv]
        exact subset_univ _
    · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
      have hts_zero : tsupport (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ)) = ∅ := by
        simp [tsupport, Function.support]
      refine ⟨1, fun _ => 0, one_pos, ?_, contDiff_const, ?_, ?_, ?_, ?_⟩
      · rw [hKempty]
        simp
      · rw [HasCompactSupport, hts_zero]
        exact isCompact_empty
      · rintro x ⟨y, rfl⟩
        norm_num
      · intro x hx
        rw [hKempty] at hx
        simp at hx
      · rw [hts_zero]
        exact Set.empty_subset U
  · have : NeZero d := ⟨hd⟩
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      hK hU hKU

theorem exists_bounded_diffeomorph_eqOn_of_contDiffOn {d kmax : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hV : IsOpen V)
    {φ ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ V)
    (hφU : MapsTo φ U V)
    (hleft : Set.LeftInvOn ψ φ U) (hright : Set.RightInvOn ψ φ V)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (Ω Ω' : Set (EuclideanSpace ℝ (Fin d))) (_ : IsOpen Ω) (_ : IsOpen Ω')
      (Φ : DifferentialGeometry.Analysis.Sobolev.Euclidean.SmoothDiffeoBoundedAtOrder
        d Ω Ω' kmax),
      K ⊆ Ω ∧ closure Ω ⊆ U ∧ Set.EqOn Φ.toFun φ Ω := by
  classical
  obtain ⟨δ, η, hδ_pos, hδ_sub, hη_smooth, hη_compact, hη_range, hη_one, hη_supp⟩ :=
    exists_smooth_cutoff_all hK hU hKU
  have hδ_half_pos : 0 < δ / 2 := by linarith
  set Ω : Set (EuclideanSpace ℝ (Fin d)) := Metric.thickening (δ / 2) K with hΩ_def
  have hΩ_open : IsOpen Ω := Metric.isOpen_thickening
  have hK_sub_Ω : K ⊆ Ω := Metric.self_subset_thickening hδ_half_pos K
  have hΩ_sub_cthick_half : Ω ⊆ Metric.cthickening (δ / 2) K :=
    Metric.thickening_subset_cthickening (δ / 2) K
  have hclosure_Ω_half : closure Ω ⊆ Metric.cthickening (δ / 2) K :=
    (Metric.closure_thickening_subset_cthickening (δ / 2) K).trans
      (Metric.cthickening_mono (by linarith : δ / 2 ≤ δ / 2) K)
  have hclosure_Ω_cthick : closure Ω ⊆ Metric.cthickening δ K :=
    hclosure_Ω_half.trans (Metric.cthickening_mono (by linarith : δ / 2 ≤ δ) K)
  have hΩ_closure_sub_U : closure Ω ⊆ U := hclosure_Ω_cthick.trans hδ_sub
  have hΩ_sub_cthick : Ω ⊆ Metric.cthickening δ K :=
    hΩ_sub_cthick_half.trans (Metric.cthickening_mono (by linarith : δ / 2 ≤ δ) K)
  have hΩ_sub_thick : Ω ⊆ Metric.thickening δ K :=
    Metric.thickening_mono (by linarith : δ / 2 ≤ δ) K
  have hΩ_sub_U : Ω ⊆ U := fun x hx => hΩ_closure_sub_U (subset_closure hx)
  have hη_one_Ω : ∀ x ∈ Ω, η x = 1 := fun x hx => hη_one x (hΩ_sub_cthick hx)
  have hη_one_thick : ∀ x ∈ Metric.thickening δ K, η x = 1 := fun x hx =>
    hη_one x (Metric.thickening_subset_cthickening δ K hx)
  set Ω' : Set (EuclideanSpace ℝ (Fin d)) := φ '' Ω with hΩ'_def
  have hΩ'_sub_V : Ω' ⊆ V := by
    rintro y ⟨x, hx, rfl⟩
    exact hφU (hΩ_sub_U hx)
  have hΩ'_open : IsOpen Ω' := by
    rw [Metric.isOpen_iff]
    intro y hy
    rcases hy with ⟨x, hxΩ, rfl⟩
    have hxU : x ∈ U := hΩ_sub_U hxΩ
    have hyV : φ x ∈ V := hφU hxU
    have hψx : ψ (φ x) = x := hleft hxU
    have hψ_cont : ContinuousAt ψ (φ x) :=
      hψ.continuousOn.continuousAt (hV.mem_nhds hyV)
    have hpre : ψ ⁻¹' Ω ∈ 𝓝 (φ x) := by
      have hxΩ' : x ∈ Ω := hxΩ
      have := hψ_cont.preimage_mem_nhds (hΩ_open.mem_nhds (by rwa [hψx]))
      exact this
    have hnhds : ψ ⁻¹' Ω ∩ V ∈ 𝓝 (φ x) := Filter.inter_mem hpre (hV.mem_nhds hyV)
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨ε, hε, hball⟩ := hnhds
    exact ⟨ε, hε, fun y' hy' => by
      have hy'mem : y' ∈ ψ ⁻¹' Ω ∩ V := hball hy'
      exact ⟨ψ y', hy'mem.1, hright hy'mem.2⟩⟩
  have hclosure_Ω_compact : IsCompact (closure Ω) :=
    (hK.cthickening).of_isClosed_subset isClosed_closure hclosure_Ω_half
  have hφ_image_compact : IsCompact (φ '' closure Ω) :=
    hclosure_Ω_compact.image_of_continuousOn (hφ.continuousOn.mono hΩ_closure_sub_U)
  have hclosure_Ω'_sub_image : closure Ω' ⊆ φ '' closure Ω :=
    closure_minimal (Set.image_mono subset_closure) hφ_image_compact.isClosed
  have hclosure_Ω'_compact : IsCompact (closure Ω') :=
    hφ_image_compact.of_isClosed_subset isClosed_closure hclosure_Ω'_sub_image
  have hclosure_Ω'_sub_V : closure Ω' ⊆ V := by
    refine hclosure_Ω'_sub_image.trans ?_
    rintro y ⟨x, hx, rfl⟩
    exact hφU (hΩ_closure_sub_U hx)
  obtain ⟨δ', η', hδ'_pos, hδ'_sub, hη'_smooth, hη'_compact, hη'_range, hη'_one, hη'_supp⟩ :=
    exists_smooth_cutoff_all hclosure_Ω'_compact hV hclosure_Ω'_sub_V
  have hη'_one_Ω' : ∀ y ∈ Ω', η' y = 1 := fun y hy =>
    hη'_one y (Metric.self_subset_cthickening (δ := δ') (closure Ω') (subset_closure hy))
  set Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => η x • φ x
    with hΦ_def
  set Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y => η' y • ψ y
    with hΨ_def
  have hΦ_smooth : ContDiff ℝ ∞ Φ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxU : x ∈ U
    · have h1 : ContDiffAt ℝ ∞ η x := hη_smooth.contDiffAt
      have h2 : ContDiffAt ℝ ∞ φ x := hφ.contDiffAt (hU.mem_nhds hxU)
      exact h1.smul h2
    · have hx_off : x ∉ tsupport η := fun h => hxU (hη_supp h)
      have hopen : IsOpen (tsupport η)ᶜ := (isClosed_tsupport η).isOpen_compl
      refine ContDiffAt.congr_of_eventuallyEq (f := fun _ => (0 : EuclideanSpace ℝ (Fin d)))
        contDiffAt_const ?_
      filter_upwards [hopen.mem_nhds hx_off] with y hy
      have hyη : η y = 0 := by
        by_contra hne
        exact hy (subset_tsupport η (by simpa [Function.mem_support] using hne))
      simp [hΦ_def, hyη]
  have hΨ_smooth : ContDiff ℝ ∞ Ψ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyV : y ∈ V
    · have h1 : ContDiffAt ℝ ∞ η' y := hη'_smooth.contDiffAt
      have h2 : ContDiffAt ℝ ∞ ψ y := hψ.contDiffAt (hV.mem_nhds hyV)
      exact h1.smul h2
    · have hy_off : y ∉ tsupport η' := fun h => hyV (hη'_supp h)
      have hopen : IsOpen (tsupport η')ᶜ := (isClosed_tsupport η').isOpen_compl
      refine ContDiffAt.congr_of_eventuallyEq (f := fun _ => (0 : EuclideanSpace ℝ (Fin d)))
        contDiffAt_const ?_
      filter_upwards [hopen.mem_nhds hy_off] with z hz
      have hzη : η' z = 0 := by
        by_contra hne
        exact hz (subset_tsupport η' (by simpa [Function.mem_support] using hne))
      simp [hΨ_def, hzη]
  have hΦ_compact : HasCompactSupport Φ :=
    hη_compact.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left η φ)
  have hΨ_compact : HasCompactSupport Ψ :=
    hη'_compact.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left η' ψ)
  obtain ⟨BΦ, hBΦ0, hBΦ⟩ := exists_iteratedFDeriv_bound_of_hasCompactSupport hΦ_smooth hΦ_compact kmax
  obtain ⟨BΨ, hBΨ0, hBΨ⟩ := exists_iteratedFDeriv_bound_of_hasCompactSupport hΨ_smooth hΨ_compact kmax
  have hB_pos : 0 < max BΦ BΨ + 1 := by
    have h1 : (0 : ℝ) ≤ max BΦ BΨ := le_trans hBΦ0 (le_max_left _ _)
    linarith
  have hdet_ne : ∀ x ∈ U, (fderiv ℝ φ x).det ≠ 0 := by
    intro x hx
    have hxV : φ x ∈ V := hφU hx
    have hφ_diff : DifferentiableAt ℝ φ x :=
      (hφ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hψ_diff : DifferentiableAt ℝ ψ (φ x) :=
      (hψ.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)
    have h_eventually : (fun y => ψ (φ y)) =ᶠ[𝓝 x] (fun y => y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hleft hy
    have h_deriv : fderiv ℝ (fun y => ψ (φ y)) x =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [h_eventually.fderiv_eq]
      exact fderiv_fun_id
    have h_comp : fderiv ℝ (fun y => ψ (φ y)) x =
        (fderiv ℝ ψ (φ x)).comp (fderiv ℝ φ x) :=
      fderiv_comp x hψ_diff hφ_diff
    have hcomp_eq : (fderiv ℝ ψ (φ x)).comp (fderiv ℝ φ x) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [← h_comp]
      exact h_deriv
    intro hzero
    have h_lin : (((fderiv ℝ ψ (φ x)).comp (fderiv ℝ φ x) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        ((fderiv ℝ ψ (φ x) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))).comp
          ((fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) := rfl
    have h_det_id : ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det = 1 := by
      change LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin d)) = 1
      exact LinearMap.det_id
    have hcomp_det : LinearMap.det (((fderiv ℝ ψ (φ x)).comp (fderiv ℝ φ x) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        LinearMap.det ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
      rw [hcomp_eq]
    rw [h_lin, LinearMap.det_comp, h_det_id] at hcomp_det
    have hdet_mul : (fderiv ℝ ψ (φ x)).det * (fderiv ℝ φ x).det = 1 := hcomp_det
    rw [hzero, mul_zero] at hdet_mul
    exact zero_ne_one hdet_mul
  have hdet_pos : ∀ x ∈ U, 0 < |(fderiv ℝ φ x).det| := fun x hx =>
    abs_pos.mpr (hdet_ne x hx)
  have hdet_cont : ContinuousOn (fun x => |(fderiv ℝ φ x).det|) U := by
    have h_cont_fderiv : ContinuousOn (fderiv ℝ φ) U :=
      hφ.continuousOn_fderiv_of_isOpen hU (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    exact (continuous_abs.comp ContinuousLinearMap.continuous_det).continuousOn.comp h_cont_fderiv
      (fun x _ => mem_univ _)
  obtain ⟨J, hJ_pos, hJ_lower⟩ : ∃ J : ℝ, 0 < J ∧ ∀ x ∈ Ω, J ≤ |(fderiv ℝ φ x).det| := by
    by_cases hΩne : Ω.Nonempty
    · have hclne : (closure Ω).Nonempty := hΩne.mono subset_closure
      obtain ⟨x₀, hx₀, hmin⟩ :=
        hclosure_Ω_compact.exists_isMinOn hclne (hdet_cont.mono hΩ_closure_sub_U)
      exact ⟨_, hdet_pos x₀ (hΩ_closure_sub_U hx₀), fun x hx => hmin (subset_closure hx)⟩
    · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hΩne⟩
  have hΦ_fderiv : ∀ x ∈ Ω, fderiv ℝ Φ x = fderiv ℝ φ x := by
    intro x hx
    have hx_thick : x ∈ Metric.thickening δ K := hΩ_sub_thick hx
    have hev : Φ =ᶠ[𝓝 x] φ := by
      have hopen : IsOpen (Metric.thickening δ K) := Metric.isOpen_thickening
      filter_upwards [hopen.mem_nhds hx_thick] with y hy
      simp [hΦ_def, hη_one_thick y hy]
    exact hev.fderiv_eq
  have hΦ_eq : ∀ x ∈ Ω, Φ x = φ x := fun x hx => by
    simp [hΦ_def, hη_one_Ω x hx]
  have hΨ_eq : ∀ y ∈ Ω', Ψ y = ψ y := fun y hy => by
    simp [hΨ_def, hη'_one_Ω' y hy]
  have hφ_inj : Set.InjOn φ U := by
    intro x hx y hy hxy
    calc x = ψ (φ x) := (hleft hx).symm
      _ = ψ (φ y) := by rw [hxy]
      _ = y := hleft hy
  have hψ_inj : Set.InjOn ψ V := by
    intro y hy y' hy' h
    calc y = φ (ψ y) := (hright hy).symm
      _ = φ (ψ y') := by rw [h]
      _ = y' := hright hy'
  have hBijOn_Φ : Set.BijOn Φ Ω Ω' := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      change Φ x ∈ φ '' Ω
      exact ⟨x, hx, (hΦ_eq x hx).symm⟩
    · intro x hx y hy hxy
      rw [hΦ_eq x hx, hΦ_eq y hy] at hxy
      exact hφ_inj (hΩ_sub_U hx) (hΩ_sub_U hy) hxy
    · rintro y ⟨x, hx, rfl⟩
      change ∃ a ∈ Ω, Φ a = φ x
      exact ⟨x, hx, hΦ_eq x hx⟩
  have hBijOn_Ψ : Set.BijOn Ψ Ω' Ω := by
    refine ⟨?_, ?_, ?_⟩
    · rintro y ⟨x, hx, rfl⟩
      rw [hΨ_eq (φ x) ⟨x, hx, rfl⟩, hleft (hΩ_sub_U hx)]
      exact hx
    · intro y hy y' hy' h
      rw [hΨ_eq y hy, hΨ_eq y' hy'] at h
      exact hψ_inj (hΩ'_sub_V hy) (hΩ'_sub_V hy') h
    · intro x hx
      exact ⟨φ x, ⟨x, hx, rfl⟩, by rw [hΨ_eq (φ x) ⟨x, hx, rfl⟩, hleft (hΩ_sub_U hx)]⟩
  have hLeft : Set.LeftInvOn Ψ Φ Ω := by
    intro x hx
    rw [hΦ_eq x hx, hΨ_eq (φ x) ⟨x, hx, rfl⟩, hleft (hΩ_sub_U hx)]
  have hRight : Set.RightInvOn Ψ Φ Ω' := by
    rintro y ⟨x, hx, rfl⟩
    rw [hΨ_eq (φ x) ⟨x, hx, rfl⟩, hleft (hΩ_sub_U hx), hΦ_eq x hx]
  refine ⟨Ω, Ω', hΩ_open, hΩ'_open, ?_⟩
  refine ⟨{
    toFun := Φ
    invFun := Ψ
    toFun_smooth := hΦ_smooth
    invFun_smooth := hΨ_smooth
    bijOn := hBijOn_Φ
    invFun_bijOn := hBijOn_Ψ
    left_inv := hLeft
    right_inv := hRight
    derivBound := max BΦ BΨ + 1
    deriv_bound_pos := hB_pos
    iter_deriv_bounded_at := ?_
    iter_deriv_invFun_bounded_at := ?_
    jacobianLowerBound := J
    jacobian_lower_bound_pos := hJ_pos
    jacobian_lower := ?_
  }, hK_sub_Ω, hΩ_closure_sub_U, fun x hx => hΦ_eq x hx⟩
  · intro i hi x
    exact (hBΦ i hi x).trans (by linarith [le_max_left BΦ BΨ])
  · intro i hi x
    exact (hBΨ i hi x).trans (by linarith [le_max_right BΦ BΨ])
  · intro x hx
    rw [hΦ_fderiv x hx]
    exact hJ_lower x hx

end Calculus
end Analysis
end DifferentialGeometry
