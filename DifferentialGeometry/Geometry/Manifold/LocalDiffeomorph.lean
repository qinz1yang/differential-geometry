module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.Normed.LinearMap
public import DifferentialGeometry.Topology.Manifold.AddCircle
public import DifferentialGeometry.Topology.Manifold.AddCircle.CircleDiffeomorphism
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Product
public import DifferentialGeometry.Analysis.LinearAlgebra.PlanarLinearMap
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Injective
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
public import Mathlib.Data.Bundle
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import all Mathlib.Data.Bundle
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry

theorem contMDiffOn_of_contMDiffOn_comp_isLocalDiffeomorph
    {EX HX X EZ HZ Z EY HY Y : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [TopologicalSpace HX] [TopologicalSpace HZ] [TopologicalSpace HY]
    {IX : ModelWithCorners ℝ EX HX} {IZ : ModelWithCorners ℝ EZ HZ}
    {IY : ModelWithCorners ℝ EY HY}
    [TopologicalSpace X] [ChartedSpace HX X]
    [TopologicalSpace Z] [ChartedSpace HZ Z]
    [TopologicalSpace Y] [ChartedSpace HY Y]
    {p : Z → Y} (hp : IsLocalDiffeomorph IZ IY ∞ p)
    {s : X → Z} {U : Set X} (hs : ContinuousOn s U)
    (h : ContMDiffOn IX IY ∞ (fun x => p (s x)) U) :
    ContMDiffOn IX IZ ∞ s U := by
  intro x hx
  let hq := hp (s x)
  have hcomp : ContMDiffWithinAt IX IY ∞ (fun y => p (s y)) U x := h x hx
  have hloc : ContMDiffWithinAt IX IZ ∞
      (hq.localInverse ∘ (fun y => p (s y))) U x :=
    hq.contMDiffAt_localInverse.comp_contMDiffWithinAt x hcomp
  have heq : s =ᶠ[𝓝[U] x] hq.localInverse ∘ (fun y => p (s y)) := by
    filter_upwards [(hs x hx).preimage_mem_nhdsWithin
      (hq.localInverse.open_target.mem_nhds hq.localInverse_mem_target)] with y hy
    exact (hq.localInverse_left_inv hy).symm
  exact hloc.congr_of_eventuallyEq heq (hq.localInverse_left_inv hq.localInverse_mem_target).symm

theorem isLocalDiffeomorphAt_addCircle_coe (t : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun s : ℝ => (s : AddCircle (1 : ℝ))) t := by
  have hinv : ∀ y ∈ (univ : Set ℝ),
      (fderiv ℝ
        (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) y
          (fun s : ℝ => (s : AddCircle (1 : ℝ))))
        (extChartAt 𝓘(ℝ, ℝ) y y)).IsInvertible := by
    intro y _
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun s : ℝ => (s : AddCircle (1 : ℝ))) y :=
      AddCircle.contMDiff_coe.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0)
    have hderiv : fderiv ℝ
          (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) y
            (fun s : ℝ => (s : AddCircle (1 : ℝ))))
          (extChartAt 𝓘(ℝ, ℝ) y y) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ))) y := by
      rw [hmd.mfderiv_abuse, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
    rw [hderiv]
    exact ContinuousLinearMap.isInvertible_of_injective
      (AddCircle.bijective_mfderiv_coe y).1
  obtain ⟨Φ, htΦ, -, hEq⟩ :=
    DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.exists_partialDiffeomorph_of_contMDiffOn_infty
      (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) (M := ℝ) (N := AddCircle (1 : ℝ))
      (x := t) isOpen_univ (mem_univ t) AddCircle.contMDiff_coe.contMDiffOn hinv
  exact ⟨Φ, htΦ, hEq⟩

theorem isLocalDiffeomorphAt_of_comp_left {E F G H H' H'' M N P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace H''] [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [ChartedSpace H M] [ChartedSpace H' N] [ChartedSpace H'' P]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {K : ModelWithCorners ℝ G H''}
    {f : M → N} {g : N → P} {x : M} (hf : IsLocalDiffeomorphAt I J ∞ f x)
    (hgf : IsLocalDiffeomorphAt I K ∞ (g ∘ f) x) : IsLocalDiffeomorphAt J K ∞ g (f x) := by
  have h := hf.localInverse_isLocalDiffeomorphAt.comp (P := P) (K := K) (n := ∞)
    (hf.localInverse_left_inv hf.localInverse_mem_target ▸ hgf)
  refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq ?_ h
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source] with y hy
  simp only [Function.comp_apply, hf.localInverse_right_inv hy]

theorem injective_mfderiv_of_comp_isLocalDiffeomorphAt {E F G : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {H H' H'' : Type} [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace H''] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {K : ModelWithCorners ℝ G H''} {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]
    {φ : M → N} {g : N → P} {x : M} (hφ : IsLocalDiffeomorphAt I J ∞ φ x)
    (hg : MDifferentiableAt J K g (φ x)) (h : Function.Injective (mfderiv I K (g ∘ φ) x)) :
    Function.Injective (mfderiv J K g (φ x)) := by
  rw [mfderiv_comp x hg (hφ.mdifferentiableAt (by simp))] at h
  set L := hφ.mfderivToContinuousLinearEquiv (by simp)
  have hL : mfderiv I J φ x = (L : TangentSpace I x →L[ℝ] TangentSpace J (φ x)) := rfl
  rw [hL] at h
  intro u u' huu
  have h1 : L.symm u = L.symm u' := by
    apply h
    change mfderiv J K g (φ x) (L (L.symm u)) = mfderiv J K g (φ x) (L (L.symm u'))
    rw [L.apply_symm_apply, L.apply_symm_apply, huu]
  simpa using congrArg L h1

theorem injective_mfderiv_comp_of_isLocalDiffeomorphAt {E F G : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {H H' H'' : Type} [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace H''] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {K : ModelWithCorners ℝ G H''} {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]
    {φ : M → N} {g : N → P} {x : M} (hφ : IsLocalDiffeomorphAt I J ∞ φ x)
    (hg : MDifferentiableAt J K g (φ x)) (h : Function.Injective (mfderiv J K g (φ x))) :
    Function.Injective (mfderiv I K (g ∘ φ) x) := by
  rw [mfderiv_comp x hg (hφ.mdifferentiableAt (by simp))]
  set L := hφ.mfderivToContinuousLinearEquiv (by simp)
  have hL : mfderiv I J φ x = (L : TangentSpace I x →L[ℝ] TangentSpace J (φ x)) := rfl
  rw [hL]
  exact h.comp L.injective

theorem continuousAt_tangentMap_of_isLocalDiffeomorphAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {Q : ℝ × ℝ → M} {p : ℝ × ℝ}
    (hQ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) I ∞ Q p) (v : ℝ × ℝ) :
    ContinuousAt (tangentMap 𝓘(ℝ, ℝ × ℝ) I Q)
      (TotalSpace.mk' (ℝ × ℝ) (E := TangentSpace 𝓘(ℝ, ℝ × ℝ)) p v) := by
  obtain ⟨Φ, hp, heq⟩ := hQ
  have hV : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ Q Φ.source :=
    Φ.contMDiffOn.congr fun y hy => heq hy
  have hT := hV.continuousOn_tangentMapWithin (by norm_cast)
    Φ.open_source.uniqueMDiffOn
  have hopen : IsOpen (TotalSpace.proj ⁻¹' Φ.source :
      Set (TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
    Φ.open_source.preimage (FiberBundle.continuous_proj (ℝ × ℝ) _)
  have hmem : TotalSpace.mk' (ℝ × ℝ) (E := TangentSpace 𝓘(ℝ, ℝ × ℝ)) p v ∈
      (TotalSpace.proj ⁻¹' Φ.source : Set (TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) := hp
  refine ((hT.continuousAt (hopen.mem_nhds hmem)).congr ?_)
  filter_upwards [hopen.mem_nhds hmem] with w hw
  exact tangentMapWithin_eq_tangentMap (Φ.open_source.uniqueMDiffOn _ hw)
    ((hV.contMDiffAt (Φ.open_source.mem_nhds hw)).mdifferentiableAt (by simp))

namespace Geometry.Manifold

theorem range_mem_nhds_of_isLocalDiffeomorphAt
    {E F H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → N} {x : M} (h : IsLocalDiffeomorphAt I J ∞ f x) :
    Set.range f ∈ 𝓝 (f x) := by
  have hloc : IsLocalDiffeomorphOn I J ∞ f {x} := by
    intro y
    simpa [Set.mem_singleton_iff.mp y.2] using h
  have hnhds := (IsLocalDiffeomorphOn.isLocalHomeomorphOn hloc).map_nhds_eq (Set.mem_singleton x)
  rw [← hnhds]
  exact Filter.range_mem_map

end Geometry.Manifold

private def cexp (t : ℝ) : Circle := AddCircle.diffeomorphCircle (t : AddCircle (1 : ℝ))

private theorem cexp_eq (t : ℝ) : cexp t = Circle.exp (2 * Real.pi * t) := by
  change AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (t : AddCircle (1 : ℝ)) = _
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  congr 1
  ring

private theorem cexp_surjective : Function.Surjective cexp := by
  intro z
  obtain ⟨a, ha⟩ := AddCircle.diffeomorphCircle.surjective z
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective a
  exact ⟨t, ha⟩

private theorem isLocalDiffeomorph_cexp : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ cexp :=
  DifferentialGeometry.isLocalDiffeomorph_comp AddCircle.diffeomorphCircle.isLocalDiffeomorph
    AddCircle.isLocalDiffeomorph_coe

private theorem hasDerivAt_coe_cexp (t : ℝ) :
    HasDerivAt (fun s : ℝ => (cexp s : ℂ)) (2 * Real.pi * Complex.I * (cexp t : ℂ)) t := by
  have he : (fun s : ℝ => (cexp s : ℂ)) =
      fun s : ℝ => Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
    funext s
    rw [cexp_eq, Circle.coe_exp]
  rw [he]
  have h1 : HasDerivAt (fun s : ℝ => ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) t := by
    have := ((hasDerivAt_id t).const_mul (2 * Real.pi)).ofReal_comp.mul_const Complex.I
    simpa using this
  have h2 := h1.cexp
  convert h2 using 1
  rw [cexp_eq, Circle.coe_exp]
  push_cast
  ring

private theorem im_conj_mul_aux (R : ℝ) (w c' : ℂ) (r' : ℝ) (hw : starRingEnd ℂ w * w = 1) :
    (starRingEnd ℂ ((R : ℂ) * (2 * Real.pi * Complex.I * w)) * (c' + (r' : ℂ) * w)).im =
      -(2 * Real.pi * R) * ((starRingEnd ℂ w * c').re + r') := by
  have e : starRingEnd ℂ ((R : ℂ) * (2 * Real.pi * Complex.I * w)) * (c' + (r' : ℂ) * w) =
      ((-(2 * Real.pi * R) : ℝ) : ℂ) * Complex.I * (starRingEnd ℂ w * c' + (r' : ℂ)) := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    linear_combination (-(2 * (Real.pi : ℂ) * R) * Complex.I * r') * hw
  rw [e]
  simp [Complex.mul_im, Complex.mul_re]

theorem isLocalDiffeomorphAt_circle_family {c : ℝ → ℂ} {r : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O)
    (hc : ContDiffOn ℝ ∞ c O) (hr : ContDiffOn ℝ ∞ r O) {v : Circle} {ρ : ℝ} (hρ : ρ ∈ O)
    {c' : ℂ} {r' : ℝ} (hc' : HasDerivAt c c' ρ) (hr' : HasDerivAt r r' ρ) (hr0 : 0 < r ρ)
    (hd : ‖c'‖ < -r') :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun q : Circle × ℝ => c q.2 + (r q.2 : ℂ) * (q.1 : ℂ)) (v, ρ) := by
  obtain ⟨t, rfl⟩ := cexp_surjective v
  set F : ℝ × ℝ → ℂ := fun p => c p.2 + (r p.2 : ℂ) * (cexp p.1 : ℂ) with hF
  have hE : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map cexp id) (t, ρ) :=
    (isLocalDiffeomorph_cexp t).prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph ρ)
  set A : ℂ := (r ρ : ℂ) * (2 * Real.pi * Complex.I * (cexp t : ℂ)) with hA
  set B : ℂ := c' + (r' : ℂ) * (cexp t : ℂ) with hB
  have hderiv : HasFDerivAt F ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight A +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight B) (t, ρ) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => c p.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight c') (t, ρ) := by
      exact (hc'.hasFDerivAt.comp (f := (Prod.snd : ℝ × ℝ → ℝ)) (t, ρ)
        hasFDerivAt_snd).congr_fderiv (ContinuousLinearMap.ext fun p => rfl)
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => (r p.2 : ℂ))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (r' : ℂ)) (t, ρ) := by
      exact ((hr'.ofReal_comp).hasFDerivAt.comp (f := (Prod.snd : ℝ × ℝ → ℝ)) (t, ρ)
        hasFDerivAt_snd).congr_fderiv (ContinuousLinearMap.ext fun p => rfl)
    have h3 : HasFDerivAt (fun p : ℝ × ℝ => (cexp p.1 : ℂ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (2 * Real.pi * Complex.I * (cexp t : ℂ)))
        (t, ρ) := by
      exact ((hasDerivAt_coe_cexp t).hasFDerivAt.comp (f := (Prod.fst : ℝ × ℝ → ℝ)) (t, ρ)
        hasFDerivAt_fst).congr_fderiv (ContinuousLinearMap.ext fun p => rfl)
    have h4 := h1.add (h2.mul h3)
    refine h4.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Complex.real_smul, hA, hB, mul_add]
    ac_rfl
  have hsmooth : ContDiffOn ℝ ∞ F (univ ×ˢ O) := by
    have hcexp : ContDiff ℝ ∞ (fun s : ℝ => (cexp s : ℂ)) := by
      have he : (fun s : ℝ => (cexp s : ℂ)) =
          fun s : ℝ => Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
        funext s
        rw [cexp_eq, Circle.coe_exp]
      rw [he]
      exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
    refine (hc.comp contDiffOn_snd Set.mapsTo_snd_prod).add
      (((Complex.ofRealCLM.contDiff.comp_contDiffOn (hr.comp contDiffOn_snd
        Set.mapsTo_snd_prod))).mul (hcexp.comp contDiff_fst).contDiffOn)
  have hFl : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ F (t, ρ) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_injective_mfderiv hsmooth.contMDiffOn
      (isOpen_univ.prod hO) ⟨mem_univ _, hρ⟩ (by simp) ?_
    rw [mfderiv_eq_fderiv, hderiv.fderiv]
    refine DifferentialGeometry.Analysis.injective_of_im_conj_mul_ne_zero ?_ ?_
    · rw [hA]
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (mul_ne_zero (mul_ne_zero
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Circle.coe_ne_zero _))
    · have hu : starRingEnd ℂ (cexp t : ℂ) * (cexp t : ℂ) = 1 := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Circle.norm_coe]
        simp
      have hval := im_conj_mul_aux (r ρ) (cexp t : ℂ) c' r' hu
      rw [← hA, ← hB] at hval
      rw [hval]
      have hre : (starRingEnd ℂ (cexp t : ℂ) * c').re ≤ ‖c'‖ := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul]
      have : (starRingEnd ℂ (cexp t : ℂ) * c').re + r' < 0 := by
        calc
          _ = r' + (starRingEnd ℂ (cexp t : ℂ) * c').re := add_comm _ _
          _ < r' + -r' := add_lt_add_right (hre.trans_lt hd) r'
          _ = 0 := add_neg_cancel r'
      have h2 : 0 < 2 * Real.pi * r ρ := mul_pos (mul_pos zero_lt_two Real.pi_pos) hr0
      exact mul_ne_zero (neg_ne_zero.mpr h2.ne') this.ne
  have hcomp : (fun q : Circle × ℝ => c q.2 + (r q.2 : ℂ) * (q.1 : ℂ)) ∘ Prod.map cexp id = F := by
    funext p
    rfl
  have := DifferentialGeometry.isLocalDiffeomorphAt_of_comp_left hE (hcomp ▸ hFl)
  exact this

end DifferentialGeometry
