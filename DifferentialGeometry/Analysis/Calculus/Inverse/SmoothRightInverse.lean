module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_smoothLocalInverse_of_rightInverse
    {f : E → F} {r : F → E} {s : Set E} {O : Set F}
    (hs : IsOpen s) (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f s)
    (hr : ContDiffOn ℝ ∞ r O) (hmaps : MapsTo r O s)
    (hright : ∀ y ∈ O, f (r y) = y)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {y : F} (hy : y ∈ O) :
    ∃ e : OpenPartialHomeomorph E F, r y ∈ e.source ∧ e.source ⊆ s ∧
      (e : E → F) = f ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ y ∈ e.target ∧
      e.symm =ᶠ[𝓝 y] r := by
  let x := r y
  have hfx : ContDiffAt ℝ ∞ f x := (hf.contDiffAt (hs.mem_nhds (hmaps hy)))
  have hfd : DifferentiableAt ℝ f x := hfx.differentiableAt (by simp)
  have hrd : DifferentiableAt ℝ r y :=
    (hr.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
  have hnear : f ∘ r =ᶠ[𝓝 y] id := by
    filter_upwards [hO.mem_nhds hy] with q hq using hright q hq
  have hder : (fderiv ℝ f x).comp (fderiv ℝ r y) =
      ContinuousLinearMap.id ℝ F := by
    rw [← fderiv_comp y hfd hrd, hnear.fderiv_eq, fderiv_id]
  have hsurj : Function.Surjective (fderiv ℝ f x) := by
    intro v
    exact ⟨fderiv ℝ r y v, congrArg (fun A : F →L[ℝ] F => A v) hder⟩
  have hbij : Function.Bijective (fderiv ℝ f x) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩
  let L : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hbij).toContinuousLinearEquiv
  have hL : (L : E →L[ℝ] F) = fderiv ℝ f x := by ext v; rfl
  have hA : HasFDerivAt f (L : E →L[ℝ] F) x := by
    rw [hL]
    exact hfd.hasFDerivAt
  have hdf : ContinuousAt (fderiv ℝ f) x :=
    (hf.continuousOn_fderiv_of_isOpen hs (by simp) x (hmaps hy)).continuousAt
      (hs.mem_nhds (hmaps hy))
  have hinv : ∀ᶠ z in 𝓝 x, ∃ B : E ≃L[ℝ] F, (B : E →L[ℝ] F) = fderiv ℝ f z := by
    have hLn : {D : E →L[ℝ] F | ∃ B : E ≃L[ℝ] F, (B : E →L[ℝ] F) = D} ∈
        𝓝 (fderiv ℝ f x) := by
      rw [hA.fderiv]
      exact L.nhds
    exact hdf hLn
  obtain ⟨V, hVsub, hVo, hxV⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hs.mem_nhds (hmaps hy)) hinv)
  let φ := hfx.toOpenPartialHomeomorph f hA (by simp)
  let e := φ.restrOpen V hVo
  have hre : x ∈ e.source := ⟨hfx.mem_toOpenPartialHomeomorph_source hA (by simp), hxV⟩
  have hes : e.source ⊆ s := fun _ hz => (hVsub hz.2).1
  have he : (e : E → F) = f := rfl
  have hei : ContDiffOn ℝ ∞ e.symm e.target := by
    intro z hz
    have hzs : e.symm z ∈ e.source := e.map_target hz
    have hzsV : e.symm z ∈ V := hzs.2
    obtain ⟨B, hB⟩ := (hVsub hzsV).2
    have hfz : ContDiffAt ℝ ∞ f (e.symm z) :=
      (hf _ (hes hzs)).contDiffAt (hs.mem_nhds (hes hzs))
    apply ContDiffAt.contDiffWithinAt
    apply e.contDiffAt_symm hz (f₀' := B)
    · change HasFDerivAt f (B : E →L[ℝ] F) (e.symm z)
      rw [hB]
      exact (hfz.differentiableAt (by simp)).hasFDerivAt
    · exact hfz
  have hyTarget : y ∈ e.target := by
    rw [← hright y hy, ← he]
    exact e.map_source hre
  have hnearSource : ∀ᶠ q in 𝓝 y, r q ∈ e.source :=
    hrd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hre)
  refine ⟨e, hre, hes, he, hei, hyTarget, ?_⟩
  filter_upwards [hO.mem_nhds hy, hnearSource] with q hq hqs
  have h := e.left_inv hqs
  rw [he, hright q hq] at h
  exact h

end DifferentialGeometry.Analysis
