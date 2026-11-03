module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import DifferentialGeometry.Geometry.Bundle.TangentSpace

@[expose] public section

namespace DifferentialGeometry.Analysis.ODE

open Set Filter
open scoped Manifold ContDiff _root_.Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

private def unitTangent (t : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)

theorem tangentTrivializationAt_apply [IsManifold I ∞ M] (x₀ x : M)
    (hx : x ∈ (extChartAt I x₀).source) (v : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) x₀ ⟨x, v⟩).2 =
      tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E))
        (extChartAt I x₀ x) ((mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x) v) := by
  have hxsrc : x ∈ (chartAt H x₀).source := by
    rwa [extChartAt_source (I := I) (x := x₀)] at hx
  have hmd : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x₀) x :=
    mdifferentiableAt_extChartAt hxsrc
  have htriv :
      (trivializationAt E (TangentSpace I) x₀ ⟨x, v⟩).2 =
        fderivWithin ℝ
          (writtenInExtChartAt I 𝓘(ℝ, E) x (extChartAt I x₀)) (range I)
          (extChartAt I x x) (tangentSpaceModelContinuousLinearEquiv (I := I) x v) := by
    rw [TangentBundle.trivializationAt_apply]
    rfl
  rw [htriv]
  have hmf :
      tangentLinearMapToModel (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x) =
        fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ, E) x (extChartAt I x₀))
          (range I) (extChartAt I x x) :=
    congrArg (fun A => tangentLinearMapToModel A) hmd.mfderiv
  have hmfv := DFunLike.congr_fun hmf
    (tangentSpaceModelContinuousLinearEquiv (I := I) x v)
  simpa only [tangentLinearMapToModel_apply,
    ContinuousLinearEquiv.symm_apply_apply] using hmfv.symm

theorem contMDiffOn_velocity [I.Boundaryless] [IsManifold I ∞ M] {G : ℝ × M → M}
    {U : Set (ℝ × M)} (hU : IsOpen U)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ G U)
    {S : Set M} (hS : IsOpen S) (hSU : ∀ x ∈ S, (0, x) ∈ U)
    (hG0 : ∀ x ∈ S, G (0, x) = x) {Z : (x : M) → TangentSpace I x}
    (hZ : ∀ x ∈ S, Z x = mfderiv 𝓘(ℝ, ℝ) I (fun r => G (r, x)) 0
      ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) S := by
  intro x₀ hx₀
  rw [Bundle.contMDiffWithinAt_section]
  set e := extChartAt I x₀ with he
  set Ĝ : ℝ × E → E := fun q => e (G (q.1, e.symm q.2)) with hĜdef
  set Û : Set (ℝ × E) :=
    {q | q.2 ∈ e.target ∧ (q.1, e.symm q.2) ∈ U ∧ G (q.1, e.symm q.2) ∈ e.source} with hÛdef
  set σ : ℝ × E → ℝ × M := fun q => (q.1, e.symm q.2) with hσdef
  have hT : IsOpen e.target := isOpen_extChartAt_target x₀
  have hσc : ContinuousOn σ {q | q.2 ∈ e.target} := by
    refine continuousOn_fst.prodMk ?_
    exact (continuousOn_extChartAt_symm x₀).comp continuousOn_snd fun q hq => hq
  have hU1 : IsOpen {q : ℝ × E | q.2 ∈ e.target ∧ σ q ∈ U} :=
    hσc.isOpen_inter_preimage (hT.preimage continuous_snd) hU
  have hÛo : IsOpen Û := by
    have hGc : ContinuousOn (fun q => G (σ q)) {q | q.2 ∈ e.target ∧ σ q ∈ U} :=
      hG.continuousOn.comp (hσc.mono fun q hq => hq.1) fun q hq => hq.2
    have hpre := hGc.isOpen_inter_preimage hU1 (isOpen_extChartAt_source (I := I) x₀)
    have hset : {q | q.2 ∈ e.target ∧ σ q ∈ U} ∩
        (fun q => G (σ q)) ⁻¹' e.source = Û := by
      ext q
      simp only [hÛdef, mem_ofPred_eq, mem_inter_iff, mem_preimage, hσdef]
      tauto
    rwa [hset] at hpre
  have hσs : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞ σ {q | q.2 ∈ e.target} := by
    refine ContMDiffOn.prodMk ?_ ?_
    · exact (ContinuousLinearMap.fst ℝ ℝ E).contMDiffOn
    · exact (contMDiffOn_extChartAt_symm x₀).comp
        (ContinuousLinearMap.snd ℝ ℝ E).contMDiffOn fun q hq => hq
  have hĜ : ContDiffOn ℝ ∞ Ĝ Û := by
    refine ContMDiffOn.contDiffOn ?_
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ (fun q => G (σ q)) Û :=
      hG.comp (hσs.mono fun q hq => hq.1) fun q hq => hq.2.1
    have h2 : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source := by
      rw [he, extChartAt_source]
      exact contMDiffOn_extChartAt
    exact h2.comp h1 fun q hq => hq.2.2
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ Ĝ) Û :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hÛo).1 hĜ).2
  have hx₀Û : (0, e x₀) ∈ Û := by
    refine ⟨mem_extChartAt_target x₀, ?_, ?_⟩
    · change (0, e.symm (e x₀)) ∈ U
      rw [he, extChartAt_to_inv]
      exact hSU x₀ hx₀
    · change G (0, e.symm (e x₀)) ∈ e.source
      rw [he, extChartAt_to_inv, hG0 x₀ hx₀]
      exact mem_extChartAt_source x₀
  have hcand : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun x => fderiv ℝ Ĝ (0, e x) (1, 0)) x₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun q => fderiv ℝ Ĝ q (1, 0)) (0, e x₀) :=
      (hfd.clm_apply contDiffOn_const).contDiffAt (hÛo.mem_nhds hx₀Û)
    have h2 : ContMDiffAt I 𝓘(ℝ, ℝ × E) ∞ (fun x => ((0 : ℝ), e x)) x₀ := by
      have : (fun x => ((0 : ℝ), e x)) = (ContinuousLinearMap.inr ℝ ℝ E) ∘ e := by
        funext x; rfl
      rw [this]
      exact (ContinuousLinearMap.inr ℝ ℝ E).contMDiffAt.comp x₀ contMDiffAt_extChartAt
    exact h1.contMDiffAt.comp x₀ h2
  refine (hcand.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hnhds : e.source ∩ S ∈ 𝓝 x₀ :=
    inter_mem (extChartAt_source_mem_nhds x₀) (hS.mem_nhds hx₀)
  filter_upwards [hnhds] with x hx
  have hxs : x ∈ (chartAt H x₀).source := by rw [← extChartAt_source I]; exact hx.1
  rw [tangentTrivializationAt_apply (I := I) x₀ x hx.1 (Z x),
    tangentSpaceModelContinuousLinearEquiv_apply]
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun r => G (r, x)) 0 := by
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ G (0, x) :=
      hG.contMDiffAt (hU.mem_nhds (hSU x hx.2))
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞ (fun r : ℝ => (r, x)) 0 :=
      contMDiffAt_id.prodMk contMDiffAt_const
    exact (h1.comp 0 h2).mdifferentiableAt (by simp)
  have hext : MDifferentiableAt I 𝓘(ℝ, E) e (G (0, x)) := by
    rw [hG0 x hx.2]; exact mdifferentiableAt_extChartAt hxs
  have hcomp := mfderiv_comp_of_eq hext hγ rfl
  rw [hG0 x hx.2] at hcomp
  have hfder : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e ∘ fun r => G (r, x)) 0 =
      fderiv ℝ (fun r => e (G (r, x))) 0 := mfderiv_eq_fderiv
  have hkey : (mfderiv I 𝓘(ℝ, E) e x)
      ((mfderiv 𝓘(ℝ, ℝ) I (fun r => G (r, x)) (0 : ℝ)) (unitTangent 0)) =
        fderiv ℝ (fun r => e (G (r, x))) 0 1 :=
    DFunLike.congr_fun (hcomp.symm.trans hfder) (unitTangent 0)
  have hcurve : (fun r => e (G (r, x))) = fun r => Ĝ (r, e x) := by
    funext r
    simp only [hĜdef]
    rw [e.left_inv hx.1]
  have hxÛ : (0, e x) ∈ Û := by
    refine ⟨(extChartAt I x₀).map_source hx.1, ?_, ?_⟩
    · change (0, e.symm (e x)) ∈ U
      rw [e.left_inv hx.1]
      exact hSU x hx.2
    · change G (0, e.symm (e x)) ∈ e.source
      rw [e.left_inv hx.1, hG0 x hx.2]
      exact hx.1
  have hĜd : DifferentiableAt ℝ Ĝ (0, e x) :=
    (hĜ.differentiableOn (by simp)).differentiableAt (hÛo.mem_nhds hxÛ)
  have hchain : HasFDerivAt (Ĝ ∘ fun r : ℝ => (r, e x))
      ((fderiv ℝ Ĝ (0, e x)).comp (ContinuousLinearMap.inl ℝ ℝ E)) 0 :=
    hĜd.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) (e x))
  have hfin : fderiv ℝ (fun r => e (G (r, x))) 0 1 = fderiv ℝ Ĝ (0, e x) (1, 0) := by
    rw [hcurve]
    change fderiv ℝ (Ĝ ∘ fun r : ℝ => (r, e x)) 0 1 = _
    rw [hchain.fderiv]
    rfl
  exact (congrArg (mfderiv I 𝓘(ℝ, E) e x) (hZ x hx.2)).trans (hkey.trans hfin)

end

end DifferentialGeometry.Analysis.ODE
