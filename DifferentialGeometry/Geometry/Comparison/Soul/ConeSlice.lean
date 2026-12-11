module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Module.Complemented
public import DifferentialGeometry.Geometry.Comparison.Soul.EmbeddedSlice
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic

@[expose] public section

section

set_option autoImplicit false
noncomputable section

open Set Filter Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_slice_image [CompleteSpace E] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {f : F → E} {U : Set F} {a : F}
    (hU : IsOpen U) (ha : a ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ V : Set F, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ InjOn f V ∧
      IsEmbeddedSlice 𝓘(ℝ, E) (Module.finrank ℝ F) (f '' V) := by
  let D := fderiv ℝ f a
  let R : Submodule ℝ E := D.range
  obtain ⟨Q, hRQ⟩ := R.exists_isCompl
  let eD : F ≃L[ℝ] R := D.equivRange hinj R.isClosed_of_finiteDimensional
  let e : (F × Q) ≃L[ℝ] E :=
    (eD.prodCongr (ContinuousLinearEquiv.refl ℝ Q)).trans
      (R.prodEquivOfIsTopCompl Q (Submodule.IsCompl.isTopCompl_of_isClosed hRQ
        R.isClosed_of_finiteDimensional Q.isClosed_of_finiteDimensional))
  have he (z : F × Q) : e z = D z.1 + (z.2 : E) := by
    simp only [e, eD, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply,
      Submodule.coe_prodEquivOfIsTopCompl, Submodule.coe_prodEquivOfIsCompl']
    rfl
  let j : F →L[ℝ] E := e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ F Q)
  have hj (x : F) : j x = D x := by
    change e (x, 0) = D x
    simpa only [Submodule.coe_zero, add_zero] using he (x, 0)
  have hej (x : F) : e.symm (j x) = (x, 0) := e.symm_apply_apply (x, 0)
  let aug : F × Q → E := fun z => f z.1 + (z.2 : E)
  have hfa : DifferentiableAt ℝ f a := (hf.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)
  have hdaug : HasFDerivAt aug e.toContinuousLinearMap (a, 0) := by
    have hleft := hfa.hasFDerivAt.comp (a, (0 : Q)) (ContinuousLinearMap.fst ℝ F Q).hasFDerivAt
    have hright := (Q.subtypeL.comp (ContinuousLinearMap.snd ℝ F Q)).hasFDerivAt (x := (a, 0))
    convert! hleft.add hright using 1
  let H : E → E := fun y => aug (e.symm y)
  let W : Set E := e.symm ⁻¹' (U ×ˢ (univ : Set Q))
  have hW : IsOpen W := (hU.prod isOpen_univ).preimage e.symm.continuous
  have haW : j a ∈ W := by change e.symm (j a) ∈ U ×ˢ univ; rw [hej]; exact ⟨ha, mem_univ _⟩
  have haug : ContDiffOn ℝ ∞ aug (U ×ˢ (univ : Set Q)) :=
    (hf.comp contDiffOn_fst fun _ hz => by exact hz.1).add
      (Q.subtypeL.contDiff.comp contDiff_snd).contDiffOn
  have hH : ContDiffOn ℝ ∞ H W :=
    haug.comp e.symm.contDiff.contDiffOn (fun _ hy => hy)
  have hdH : HasFDerivAt H (ContinuousLinearMap.id ℝ E) (j a) := by
    have hdaug' : HasFDerivAt aug e.toContinuousLinearMap (e.symm (j a)) := by rwa [hej]
    convert! hdaug'.comp (j a) e.symm.hasFDerivAt using 1
    ext y
    exact (e.apply_symm_apply y).symm
  have hop : IsOpen {L : E →L[ℝ] E | L.IsInvertible} := by
    convert! ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E) (F := E) using 1
  have hId : (fderiv ℝ H (j a)).IsInvertible := by
    rw [hdH.fderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  have hInv := ((hH.contDiffAt (hW.mem_nhds haW)).continuousAt_fderiv (by simp)).preimage_mem_nhds
    (hop.mem_nhds hId)
  obtain ⟨W', hW'sub, hW'open, haW'⟩ := mem_nhds_iff.1 (inter_mem (hW.mem_nhds haW) hInv)
  have hinv : ∀ y ∈ W',
      (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) y H)
        (extChartAt 𝓘(ℝ, E) y y)).IsInvertible := by
    intro y hy
    have hyInv : (fderiv ℝ H y).IsInvertible := (hW'sub hy).2
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.id_comp, Function.comp_id, id_eq] using hyInv
  obtain ⟨c, hac, hcW', hHc⟩ := DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.exists_partialDiffeomorph_of_contMDiffOn_infty
    (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) hW'open haW'
      (hH.mono (hW'sub.trans inter_subset_left)).contMDiffOn hinv
  let V : Set F := j ⁻¹' c.source
  have hVU : V ⊆ U := by
    intro x hx
    have hh : e.symm (j x) ∈ U ×ˢ (univ : Set Q) := (hW'sub (hcW' hx)).1
    rw [hej] at hh
    exact hh.1
  have hcj (x : F) (hx : x ∈ V) : c (j x) = f x := by
    rw [← hHc hx]
    change aug (e.symm (j x)) = f x
    rw [hej]
    exact add_zero _
  have hfinj : InjOn f V := by
    intro x hx y hy hxy
    apply hinj
    rw [← hj x, ← hj y]
    apply c.toPartialEquiv.injOn hx hy
    rw [hcj x hx, hcj y hy, hxy]
  have himage : c.toPartialEquiv.IsImage (R : Set E) (f '' V) := by
    intro y hy
    constructor
    · rintro ⟨x, hx, hxy⟩
      have heq : y = j x := c.toPartialEquiv.injOn hy hx (by rw [hcj x hx, hxy])
      rw [heq, hj]
      exact D.mem_range_self x
    · rintro ⟨x, hx⟩
      have hjx : j x = y := (hj x).trans hx
      have hxV : x ∈ V := by change j x ∈ c.source; rwa [hjx]
      exact ⟨x, hxV, by rw [← hcj x hxV, hjx]⟩
  refine ⟨V, c.open_source.preimage j.continuous, hac, hVU, hfinj, ?_⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hx
  refine ⟨c.symm, R.toAffineSubspace, inferInstance, ?_, ?_, himage.symm⟩
  · rw [← hcj z hz]
    exact c.toPartialEquiv.map_source hz
  · rw [Submodule.toAffineSubspace_direction]
    exact eD.finrank_eq.symm

end DifferentialGeometry.Geometry
end
end

set_option autoImplicit false
noncomputable section

open Set Filter Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def coneDeriv (L : F →L[ℝ] E) (v : E) (t : ℝ) : F × ℝ →L[ℝ] E :=
  t • (L.comp (ContinuousLinearMap.fst ℝ F ℝ)) +
    (ContinuousLinearMap.snd ℝ F ℝ).smulRight v

theorem hasFDerivAt_cone {f : F → E} {L : F →L[ℝ] E} {a : F} {t : ℝ}
    (hf : HasFDerivAt f L a) :
    HasFDerivAt (fun z : F × ℝ => z.2 • f z.1) (coneDeriv L (f a) t) (a, t) := by
  convert! (ContinuousLinearMap.snd ℝ F ℝ).hasFDerivAt.smul
    (hf.comp (a, t) (ContinuousLinearMap.fst ℝ F ℝ).hasFDerivAt) using 1

theorem coneDeriv_injective {L : F →L[ℝ] E} {v : E} {t : ℝ}
    (hL : Function.Injective L) (ht : t ≠ 0) (htrans : v ∉ L.range) :
    Function.Injective (coneDeriv L v t) := by
  have hker (z : F × ℝ) (hz : coneDeriv L v t z = 0) : z = 0 := by
    have heq : t • L z.1 + z.2 • v = 0 := hz
    have hz2 : z.2 = 0 := by
      by_contra hn
      have hscaled : z.2 • v ∈ L.range := by
        have hh : z.2 • v = -(t • L z.1) := by
          apply eq_neg_of_add_eq_zero_left
          simpa only [add_comm] using heq
        rw [hh]
        exact L.range.neg_mem (L.range.smul_mem t (L.mem_range_self z.1))
      have hh := L.range.smul_mem z.2⁻¹ hscaled
      exact htrans (by simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using hh)
    have hz1 : z.1 = 0 := by
      rw [hz2, zero_smul, add_zero] at heq
      apply hL
      simpa only [map_zero] using (smul_eq_zero.mp heq).resolve_left ht
    exact Prod.ext hz1 hz2
  intro z w hzw
  exact sub_eq_zero.1 (hker (z - w) (by rw [map_sub, hzw, sub_self]))

theorem radial_not_mem_range_of_quad_min
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hpos : ∀ v : E, v ≠ 0 → 0 < B v v)
    {f : F → E} {a : F} (hf : DifferentiableAt ℝ f a)
    (hmin : IsLocalMin (fun x => B (f x) (f x)) a) (hfa : f a ≠ 0) :
    f a ∉ (fderiv ℝ f a).range := by
  rintro ⟨v, hv⟩
  change (fderiv ℝ f a) v = f a at hv
  have hd := (B.hasFDerivAt.comp a hf.hasFDerivAt).clm_apply hf.hasFDerivAt
  have hz := congrArg (fun L : F →L[ℝ] ℝ => L v) (hmin.hasFDerivAt_eq_zero hd)
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, Function.comp_apply, hv] at hz
  linarith [hpos (f a) hfa]

theorem exists_cone_slice [CompleteSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : F → E} {U : Set F} {a : F} {J : Set ℝ} {t : ℝ}
    (hU : IsOpen U) (ha : a ∈ U) (hJ : IsOpen J) (htJ : t ∈ J)
    (hf : ContDiffOn ℝ ∞ f U) (hinj : Function.Injective (fderiv ℝ f a))
    (ht : t ≠ 0) (htrans : f a ∉ (fderiv ℝ f a).range) :
    ∃ V : Set (F × ℝ), IsOpen V ∧ (a, t) ∈ V ∧ V ⊆ U ×ˢ J ∧
      InjOn (fun z : F × ℝ => z.2 • f z.1) V ∧
      IsEmbeddedSlice 𝓘(ℝ, E) (Module.finrank ℝ F + 1)
        ((fun z : F × ℝ => z.2 • f z.1) '' V) := by
  have hd := hasFDerivAt_cone
    ((hf.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt (t := t)
  obtain ⟨V, hV, haV, hVU, hVi, hVS⟩ := exists_slice_image (a := (a, t))
    (f := fun z : F × ℝ => z.2 • f z.1) (hU.prod hJ) ⟨ha, htJ⟩
    (contDiffOn_snd.smul (hf.comp contDiffOn_fst fun _ hz => hz.1))
    (by rw [hd.fderiv]; exact coneDeriv_injective hinj ht htrans)
  exact ⟨V, hV, haV, hVU, hVi, by simpa only [Module.finrank_prod, Module.finrank_self] using hVS⟩

theorem exists_cone_image [CompleteSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f : F → E} {U : Set F} {a : F} {J : Set ℝ} {t : ℝ}
    (B : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hU : IsOpen U) (ha : a ∈ U) (hJ : IsOpen J) (htJ : t ∈ J)
    (hf : ContDiffOn ℝ ∞ f U) (hinj : Function.Injective (fderiv ℝ f a))
    (ht : t ≠ 0) (htrans : f a ∉ (fderiv ℝ f a).range) (hbase : t • f a ∈ B.source) :
    ∃ V : Set (F × ℝ), IsOpen V ∧ (a, t) ∈ V ∧ V ⊆ U ×ˢ J ∧
      (fun z : F × ℝ => z.2 • f z.1) '' V ⊆ B.source ∧
      IsEmbeddedSlice I (Module.finrank ℝ F + 1)
        (B '' ((fun z : F × ℝ => z.2 • f z.1) '' V)) := by
  let cone : F × ℝ → E := fun z => z.2 • f z.1
  have hs : ContDiffOn ℝ ∞ cone (U ×ˢ J) :=
    contDiffOn_snd.smul (hf.comp contDiffOn_fst fun _ hz => hz.1)
  let W : Set (F × ℝ) := (U ×ˢ J) ∩ cone ⁻¹' B.source
  have hW : IsOpen W := hs.continuousOn.isOpen_inter_preimage (hU.prod hJ) B.open_source
  have hd := hasFDerivAt_cone
    ((hf.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt (t := t)
  obtain ⟨V, hV, haV, hVW, _, hVS⟩ := exists_slice_image hW ⟨⟨ha, htJ⟩, hbase⟩
    (hs.mono inter_subset_left) (by rw [hd.fderiv]; exact coneDeriv_injective hinj ht htrans)
  have hVB : cone '' V ⊆ B.source := by rintro _ ⟨z, hz, rfl⟩; exact (hVW hz).2
  refine ⟨V, hV, haV, hVW.trans inter_subset_left, hVB, ?_⟩
  simpa only [Module.finrank_prod, Module.finrank_self] using hVS.image B hVB

end DifferentialGeometry.Geometry
