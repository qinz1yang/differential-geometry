module

public import DifferentialGeometry.Topology.Manifold.OpenPartialHomeomorph.InverseRegularity
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

omit [CompleteSpace E] in
theorem isInvertible_fderivWithin_extChartAt_comp_of_mdifferentiableAt {f : M → N} {x₀ : M}
    {y₀ : N} {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (hfz : f ((extChartAt I x₀).symm z) ∈ (extChartAt J y₀).source)
    (h2 : MDifferentiableAt I J f ((extChartAt I x₀).symm z))
    (hinv : (mfderiv I J f ((extChartAt I x₀).symm z)).IsInvertible) :
    (fderivWithin ℝ (extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm) (range I) z).IsInvertible := by
  set x := (extChartAt I x₀).symm z with hx
  have h1 : MDifferentiableWithinAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z :=
    mdifferentiableWithinAt_extChartAt_symm hz
  have h3 : MDifferentiableAt J 𝓘(ℝ, E') (extChartAt J y₀) (f x) :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hfz)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, E) (range I) z :=
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt).mpr
      (I.uniqueDiffOn z (extChartAt_target_subset_range x₀ hz))
  have hc : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E') (extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm)
      (range I) z = (mfderiv J 𝓘(ℝ, E') (extChartAt J y₀) (f x)).comp
        ((mfderiv I J f x).comp (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z)) := by
    have h23 : MDifferentiableAt I 𝓘(ℝ, E') (extChartAt J y₀ ∘ f) x := h3.comp x h2
    rw [show extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm =
      (extChartAt J y₀ ∘ f) ∘ (extChartAt I x₀).symm from rfl,
      mfderiv_comp_mfderivWithin z h23 h1 hu, mfderiv_comp x h3 h2]
    rfl
  have hmi : (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E') (extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm)
      (range I) z).IsInvertible := by
    rw [hc]
    exact (isInvertible_mfderiv_extChartAt (by simpa only [extChartAt_source] using hfz)).comp
      (hinv.comp (isInvertible_mfderivWithin_extChartAt_symm hz))
  obtain ⟨e, he⟩ := hmi
  have hm := mfderivWithin_eq_fderivWithin (𝕜 := ℝ)
    (f := extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm) (s := range I) (x := z)
  refine ⟨((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.trans e).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm) z)), ?_⟩
  ext v
  have h := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) (he.trans hm)
  simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at h
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply, h]
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).apply_symm_apply _

theorem continuousOn_invFunOn_of_isOpenMap_restrict [Nonempty M] {f : M → N} {U : Set M}
    (hinj : InjOn f U) (hopen : ∀ V ⊆ U, IsOpen V → IsOpen (f '' V)) (hU : IsOpen U) :
    ContinuousOn (invFunOn f U) (f '' U) := by
  rw [continuousOn_open_iff (hopen U subset_rfl hU)]
  intro t ht
  have heq : f '' U ∩ invFunOn f U ⁻¹' t = f '' (U ∩ t) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxt⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      rwa [mem_preimage, hinj.leftInvOn_invFunOn hx] at hxt
    · rintro ⟨x, ⟨hx, hxt⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rwa [mem_preimage, hinj.leftInvOn_invFunOn hx]
  rw [heq]
  exact hopen _ inter_subset_left (hU.inter ht)

theorem contMDiffOn_invFunOn_of_isInvertible_mfderiv [Nonempty M] {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I J 1 f U) (hinj : InjOn f U)
    (hopen : ∀ V ⊆ U, IsOpen V → IsOpen (f '' V))
    (hinv : ∀ x ∈ U, (mfderiv I J f x).IsInvertible) :
    ContMDiffOn J I 1 (invFunOn f U) (f '' U) := by
  let d : OpenPartialHomeomorph M N :=
    { toFun := f
      invFun := invFunOn f U
      source := U
      target := f '' U
      map_source' := fun x hx => ⟨x, hx, rfl⟩
      map_target' := fun y hy => invFunOn_mem hy
      left_inv' := fun x hx => hinj.leftInvOn_invFunOn hx
      right_inv' := fun y hy => invFunOn_eq hy
      continuousOn_toFun := hf.continuousOn
      continuousOn_invFun := continuousOn_invFunOn_of_isOpenMap_restrict hinj hopen hU
      open_source := hU
      open_target := hopen U subset_rfl hU }
  let : IsManifold I ((1 : ℕ) : ℕ∞ω) M := ‹IsManifold I 1 M›
  let : IsManifold J ((1 : ℕ) : ℕ∞ω) N := ‹IsManifold J 1 N›
  have hd : ContMDiffOn I J 1 d d.source := by
    simpa [d] using hf
  have hinvd : ∀ x ∈ d.source, (mfderiv I J d x).IsInvertible := by
    intro x hx
    change (mfderiv I J (f : M → N) x).IsInvertible
    exact hinv x hx
  have hsymm :=
    _root_.DifferentialGeometry.Topology.OpenPartialHomeomorph.contMDiffOn_symm_of_isInvertible_mfderiv
      1 le_rfl d hd hinvd
  simpa [d, OpenPartialHomeomorph.symm, PartialHomeomorph.symm, PartialEquiv.symm] using hsymm

end DifferentialGeometry.Topology.Manifold
