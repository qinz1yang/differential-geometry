module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import DifferentialGeometry.Geometry.Comparison.Variation.Coordinates.FixedChartIdentities

public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivWithinAt_fderiv_slice_fst_comm
    (F : ℝ × ℝ → E) (x t : ℝ) {J : Set ℝ}
    (huniqJ : UniqueDiffOn ℝ J) (htJ : t ∈ J) (hcl : t ∈ closure (interior J))
    (hF : ∀ᶠ z in 𝓝[univ ×ˢ J] (x, t), ContDiffWithinAt ℝ 2 F (univ ×ˢ J) z) :
    HasDerivWithinAt (fun s => fderiv ℝ (fun u => F (u, s)) x 1)
      (fderiv ℝ (fun u => fderivWithin ℝ (fun s => F (u, s)) J t 1) x 1) J t := by
  classical
  set S : Set (ℝ × ℝ) := univ ×ˢ J with hS
  have hSuniq : UniqueDiffOn ℝ S := by
    rw [hS]; exact UniqueDiffOn.prod uniqueDiffOn_univ huniqJ
  have hxS : (x, t) ∈ S := by rw [hS]; exact ⟨mem_univ x, htJ⟩
  have hmem : ∀ u v : ℝ, v ∈ J → (u, v) ∈ S := fun u v hv => by
    rw [hS]; exact ⟨mem_univ u, hv⟩
  have hSdef : S = univ ×ˢ J := hS
  have htendR : Filter.Tendsto (fun v : ℝ => ((x, v) : ℝ × ℝ)) (𝓝[J] t)
      (𝓝[univ ×ˢ J] ((x, t) : ℝ × ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact ((hasFDerivAt_prodMk_right (𝕜 := ℝ) x t).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact hmem x v hv
  have hFt : ContDiffWithinAt ℝ 2 F S (x, t) := by
    rw [hSdef]; exact hF.self_of_nhdsWithin hxS
  have hDd : DifferentiableWithinAt ℝ (fderivWithin ℝ F S) S (x, t) :=
    (hFt.fderivWithin_right hSuniq (m := 1) (by norm_num) hxS).differentiableWithinAt
      (by norm_num)
  set D : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] E) :=
    fderivWithin ℝ (fderivWithin ℝ F S) S (x, t) with hD
  set ev₁ : ((ℝ × ℝ) →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ)) with hev₁
  have hev₁_apply : ∀ L : (ℝ × ℝ) →L[ℝ] E, ev₁ L = L (1, 0) := by
    intro L; simp [hev₁]
  have hP : HasFDerivWithinAt (fun z : ℝ × ℝ => fderivWithin ℝ F S z (1, 0))
      (ev₁.comp D) S (x, t) :=
    HasFDerivAt.comp_hasFDerivWithinAt (x := (x, t))
      (ContinuousLinearMap.hasFDerivAt ev₁) hDd.hasFDerivWithinAt
  have hι : HasFDerivWithinAt (fun v : ℝ => (x, v)) (ContinuousLinearMap.inr ℝ ℝ ℝ) J t :=
    (hasFDerivAt_prodMk_right x t).hasFDerivWithinAt
  have hmap : MapsTo (fun v : ℝ => (x, v)) J S := fun v hv => hmem x v hv
  have hcomp := HasFDerivWithinAt.comp (x := t) hP hι hmap
  have hmain : HasDerivWithinAt (fun v : ℝ => fderivWithin ℝ F S (x, v) (1, 0))
      (D (0, 1) (1, 0)) J t := by
    have h2 := congrArg (fun L : ℝ →L[ℝ] E => L 1) (hcomp.fderivWithin (huniqJ t htJ))
    have h3 : ((ev₁ ∘SL D) ∘SL ContinuousLinearMap.inr ℝ ℝ ℝ) 1 = D (0, 1) (1, 0) := by
      simp only [hev₁_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    exact hcomp.hasDerivWithinAt.congr_deriv h3
  have hPid : (fun v : ℝ => fderiv ℝ (fun u => F (u, v)) x 1)
      =ᶠ[𝓝[J] t] (fun v : ℝ => fderivWithin ℝ F S (x, v) (1, 0)) := by
    filter_upwards [self_mem_nhdsWithin, htendR.eventually hF] with v hv hcv
    have hd : DifferentiableWithinAt ℝ F S (x, v) := hcv.differentiableWithinAt (by norm_num)
    have hι' : HasFDerivWithinAt (fun u : ℝ => (u, v)) (ContinuousLinearMap.inl ℝ ℝ ℝ) univ x :=
      (hasFDerivAt_prodMk_left x v).hasFDerivWithinAt
    have hmap' : MapsTo (fun u : ℝ => (u, v)) univ S := fun u _ => hmem u v hv
    have hcomp' := HasFDerivWithinAt.comp (x := x) hd.hasFDerivWithinAt hι' hmap'
    have h1 : fderivWithin ℝ (fun u : ℝ => F (u, v)) univ x
        = (fderivWithin ℝ F S (x, v)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
      hcomp'.fderivWithin uniqueDiffWithinAt_univ
    rw [fderivWithin_univ] at h1
    have h2 := congrArg (fun L : ℝ →L[ℝ] E => L 1) h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h2
    simpa using h2
  have hx_eq : fderiv ℝ (fun u => F (u, t)) x 1 = fderivWithin ℝ F S (x, t) (1, 0) :=
    hPid.self_of_nhdsWithin htJ
  have hfin : HasDerivWithinAt (fun s => fderiv ℝ (fun u => F (u, s)) x 1)
      (D (0, 1) (1, 0)) J t := hmain.congr_of_eventuallyEq hPid hx_eq
  refine hfin.congr_deriv ?_
  rw [← hfin.derivWithin (huniqJ t htJ),
    DifferentialGeometry.Geometry.Comparison.Variation.Coordinates.mixed_partialFderivWithin_comm
      F x t huniqJ htJ hcl hF, fderiv_apply_one_eq_deriv]

theorem hasDerivAt_derivWithin_slice
    (F : ℝ × ℝ → E) (x t : ℝ) {J : Set ℝ}
    (huniqJ : UniqueDiffOn ℝ J) (htJ : t ∈ J) (hcl : t ∈ closure (interior J))
    (hF : ∀ᶠ z in 𝓝[univ ×ˢ J] (x, t), ContDiffWithinAt ℝ 2 F (univ ×ˢ J) z) :
    HasDerivAt (fun u : ℝ => derivWithin (fun v : ℝ => F (u, v)) J t)
      (derivWithin (fun v : ℝ => deriv (fun u : ℝ => F (u, v)) x) J t) x := by
  set S : Set (ℝ × ℝ) := univ ×ˢ J with hS
  have hSuniq : UniqueDiffOn ℝ S := by
    rw [hS]; exact UniqueDiffOn.prod uniqueDiffOn_univ huniqJ
  have hxS : (x, t) ∈ S := by rw [hS]; exact ⟨mem_univ x, htJ⟩
  have hclS : (x, t) ∈ closure (interior S) := by
    rw [hS, interior_prod_eq, closure_prod_eq]
    exact ⟨by simp, hcl⟩
  have hmem : ∀ u v : ℝ, v ∈ J → (u, v) ∈ S := fun u v hv => by
    rw [hS]; exact ⟨mem_univ u, hv⟩
  have hFt : ContDiffWithinAt ℝ 2 F S (x, t) := by
    rw [hS] at hF ⊢
    exact hF.self_of_nhdsWithin hxS
  have hsymm : IsSymmSndFDerivWithinAt ℝ F S (x, t) :=
    ContDiffWithinAt.isSymmSndFDerivWithinAt hFt
      (by rw [minSmoothness_of_isRCLikeNormedField]) hSuniq hclS hxS
  have hDd : DifferentiableWithinAt ℝ (fderivWithin ℝ F S) S (x, t) :=
    (hFt.fderivWithin_right hSuniq (m := 1) (by norm_num) hxS).differentiableWithinAt
      (by norm_num)
  set D : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] E) :=
    fderivWithin ℝ (fderivWithin ℝ F S) S (x, t) with hD
  have hsym : D (1, 0) (0, 1) = D (0, 1) (1, 0) := by
    rw [hD]; exact hsymm (1, 0) (0, 1)
  set ev₂ : ((ℝ × ℝ) →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ)) with hev₂
  have hev₂_apply : ∀ L : (ℝ × ℝ) →L[ℝ] E, ev₂ L = L (0, 1) := by
    intro L; simp [hev₂]
  have hQ : HasFDerivWithinAt (fun z : ℝ × ℝ => fderivWithin ℝ F S z (0, 1))
      (ev₂.comp D) S (x, t) :=
    HasFDerivAt.comp_hasFDerivWithinAt (x := (x, t))
      (ContinuousLinearMap.hasFDerivAt ev₂) hDd.hasFDerivWithinAt
  have hι : HasFDerivWithinAt (fun u : ℝ => (u, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) univ x :=
    (hasFDerivAt_prodMk_left x t).hasFDerivWithinAt
  have hmap : MapsTo (fun u : ℝ => (u, t)) univ S := fun u _ => hmem u t htJ
  have hcomp := HasFDerivWithinAt.comp (x := x) hQ hι hmap
  have h1 : fderivWithin ℝ (fun u : ℝ => fderivWithin ℝ F S (u, t) (0, 1)) univ x
      = (ev₂.comp D).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
    hcomp.fderivWithin uniqueDiffWithinAt_univ
  have hQderiv : HasDerivAt (fun u : ℝ => fderivWithin ℝ F S (u, t) (0, 1)) (D (1, 0) (0, 1)) x := by
    have h := hcomp.hasDerivWithinAt
    have hval : ((ev₂.comp D).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) (1 : ℝ) = D (1, 0) (0, 1) := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      exact hev₂_apply (D (1, 0))
    rw [hval] at h
    exact h.hasDerivAt Filter.univ_mem
  have htendL : Filter.Tendsto (fun u : ℝ => ((u, t) : ℝ × ℝ)) (𝓝 x)
      (𝓝[univ ×ˢ J] ((x, t) : ℝ × ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t).continuousAt.tendsto
    · filter_upwards with u
      exact ⟨mem_univ u, htJ⟩
  have hQid : ∀ᶠ u in 𝓝 x, fderivWithin ℝ F S (u, t) (0, 1)
      = fderivWithin ℝ (fun v => F (u, v)) J t 1 := by
    filter_upwards [htendL.eventually hF] with u hcu
    have hdu : DifferentiableWithinAt ℝ F (univ ×ˢ J) (u, t) :=
      hcu.differentiableWithinAt (by norm_num)
    have hd : DifferentiableWithinAt ℝ F S (u, t) := by rwa [hS]
    have hι2 : HasFDerivWithinAt (fun v : ℝ => (u, v)) (ContinuousLinearMap.inr ℝ ℝ ℝ) J t :=
      (hasFDerivAt_prodMk_right u t).hasFDerivWithinAt
    have hmap2 : MapsTo (fun v : ℝ => (u, v)) J S := fun v hv => by
      rw [hS]; exact ⟨mem_univ u, hv⟩
    have hcomp2 := HasFDerivWithinAt.comp (x := t) hd.hasFDerivWithinAt hι2 hmap2
    have h1' : fderivWithin ℝ (fun v : ℝ => F (u, v)) J t
        = (fderivWithin ℝ F S (u, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
      hcomp2.fderivWithin (huniqJ t htJ)
    have h2' := congrArg (fun L : ℝ →L[ℝ] E => L 1) h1'
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h2'
    exact h2'.symm
  have hQid2 : (fun u : ℝ => derivWithin (fun v : ℝ => F (u, v)) J t)
      =ᶠ[𝓝 x] (fun u : ℝ => fderivWithin ℝ F S (u, t) (0, 1)) := by
    filter_upwards [hQid] with u hu
    rw [derivWithin, hu]
  have hmain := hQderiv.congr_of_eventuallyEq (hQid2)
  have hcl := DifferentialGeometry.Geometry.Comparison.Variation.Coordinates.mixed_partialFderivWithin_comm
    F x t huniqJ htJ hcl (by rw [← hS]; exact hF)
  have hderiv_eq : deriv (fun u : ℝ => fderivWithin ℝ (fun v : ℝ => F (u, v)) J t 1) x
      = D (1, 0) (0, 1) := (Filter.EventuallyEq.deriv_eq hQid).symm.trans hQderiv.deriv
  have hval2 : derivWithin (fun v : ℝ => deriv (fun u : ℝ => F (u, v)) x) J t = D (1, 0) (0, 1) :=
    hcl.trans hderiv_eq
  rwa [hval2]

end DifferentialGeometry.Analysis
