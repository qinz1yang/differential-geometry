module

public import DifferentialGeometry.Topology.Morse.Strip.Foundations.RelativePerturbation

@[expose] public section

set_option autoImplicit false

open Set Filter Function

namespace DifferentialGeometry.Topology.Morse

open scoped Manifold ContDiff _root_.Topology

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

theorem morseIndex_eq_sigNeg_chartHessian {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    (ψ : OpenPartialHomeomorph (Fin n → ℝ) M) (hψ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ ψ ψ.source)
    (hψs : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ ψ.symm ψ.target) {y₀ : Fin n → ℝ}
    (hy₀ : y₀ ∈ ψ.source) :
    (DifferentialGeometry.Topology.Morse.IsCriticalPointAt I g (ψ y₀) ↔ fderiv ℝ (g ∘ ψ) y₀ = 0) ∧
      (fderiv ℝ (g ∘ ψ) y₀ = 0 →
        (DifferentialGeometry.Topology.Morse.IsNondegenerateCriticalPointAt I g (ψ y₀) ↔
          (QuadraticMap.associated (R := ℝ) (DifferentialGeometry.Topology.Morse.chartHessianAt (g ∘ ψ) y₀)).SeparatingLeft) ∧
        morseIndex I g (ψ y₀) = sigNeg (DifferentialGeometry.Topology.Morse.chartHessianAt (g ∘ ψ) y₀)) := by
  classical
  have _hT2 : T2Space M := inferInstance
  set p : M := ψ y₀ with hpdef
  set e := extChartAt I p with hedef
  have hψt : p ∈ ψ.target := ψ.map_source hy₀
  have hψsp : ψ.symm p = y₀ := ψ.left_inv hy₀
  have hpe : p ∈ e.source := mem_extChartAt_source p
  have hp' : p ∈ (chartAt H p).source := mem_chart_source H p
  have hgψ : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ (g ∘ ψ) y₀ :=
    (hg _).comp y₀ (hψ.contMDiffAt (ψ.open_source.mem_nhds hy₀))
  have hψmd : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I ψ y₀ :=
    (hψ.contMDiffAt (ψ.open_source.mem_nhds hy₀)).mdifferentiableAt (by simp)
  have hψsmd : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) ψ.symm p :=
    (hψs.contMDiffAt (ψ.open_target.mem_nhds hψt)).mdifferentiableAt (by simp)
  have hcrit_iff : DifferentialGeometry.Topology.Morse.IsCriticalPointAt I g p ↔ fderiv ℝ (g ∘ ψ) y₀ = 0 := by
    have hleft : ((ψ : (Fin n → ℝ) → M) ∘ (ψ.symm : M → Fin n → ℝ)) =ᶠ[𝓝 p] id := by
      filter_upwards [ψ.open_target.mem_nhds hψt] with x hx
      exact ψ.right_inv hx
    have hright : ((ψ.symm : M → Fin n → ℝ) ∘ (ψ : (Fin n → ℝ) → M)) =ᶠ[𝓝 (ψ.symm p)] id := by
      rw [hψsp]
      filter_upwards [ψ.open_source.mem_nhds hy₀] with y hy
      exact ψ.left_inv hy
    have hh : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ (g ∘ ψ) (ψ.symm p) := by
      rw [hψsp]; exact hgψ
    have hτmd : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I ψ (ψ.symm p) := by
      rw [hψsp]; exact hψmd
    have key := MorseExistence.isCriticalPointAt_iff_fderiv_of_localInverse I hleft hright hψsmd
      hτmd hh
    rw [hψsp] at key
    have heq : g =ᶠ[𝓝 p] ((g ∘ ψ) ∘ ψ.symm) := by
      filter_upwards [ψ.open_target.mem_nhds hψt] with x hx
      simp [Function.comp_apply, ψ.right_inv hx]
    unfold DifferentialGeometry.Topology.Morse.IsCriticalPointAt
    rw [heq.mfderiv_eq]
    exact key
  refine ⟨hcrit_iff, fun hcrit => ?_⟩
  set h : (Fin n → ℝ) → ℝ := MorseExistence.chartRep I g p with hhdef
  set σ : (Fin n → ℝ) → (Fin n → ℝ) := e ∘ ψ with hσdef
  set τ : (Fin n → ℝ) → (Fin n → ℝ) := ψ.symm ∘ e.symm with hτdef
  have hσx : σ y₀ = e p := rfl
  have hep : e p ∈ e.target := e.map_source hpe
  have hUσ : ψ.source ∩ ψ ⁻¹' e.source ∈ 𝓝 y₀ :=
    (ψ.continuousOn.isOpen_inter_preimage ψ.open_source (isOpen_extChartAt_source p)).mem_nhds
      ⟨hy₀, hpe⟩
  have hUτ : e.target ∩ e.symm ⁻¹' ψ.target ∈ 𝓝 (e p) :=
    ((continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p)
      ψ.open_target).mem_nhds ⟨hep, by
        change e.symm (e p) ∈ ψ.target
        rw [e.left_inv hpe]; exact hψt⟩
  have hσsm : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ σ y₀ :=
    (contMDiffAt_extChartAt' (n := ∞) hp').comp y₀
      (hψ.contMDiffAt (ψ.open_source.mem_nhds hy₀))
  have hτsm : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ τ (e p) := by
    have h1 : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) I ∞ e.symm (e p) :=
      (contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hep)
    have h2 : ContMDiffAt I 𝓘(ℝ, Fin n → ℝ) ∞ ψ.symm (e.symm (e p)) := by
      rw [e.left_inv hpe]
      exact hψs.contMDiffAt (ψ.open_target.mem_nhds hψt)
    exact h2.comp _ h1
  have hσ : ContDiffAt ℝ 2 σ y₀ :=
    (contMDiffAt_iff_contDiffAt.1 hσsm).of_le MorseExistence.two_le_infty
  have hτ : ContDiffAt ℝ 2 τ (σ y₀) :=
    (contMDiffAt_iff_contDiffAt.1 hτsm).of_le MorseExistence.two_le_infty
  have hh : ContDiffAt ℝ 2 h (σ y₀) :=
    (MorseExistence.contDiffAt_chartRep hg hep).of_le MorseExistence.two_le_infty
  have hτσ : τ ∘ σ =ᶠ[𝓝 y₀] id := by
    filter_upwards [hUσ] with y hy
    simp only [hτdef, hσdef, Function.comp_apply, id, e.left_inv hy.2, ψ.left_inv hy.1]
  have hστ : σ ∘ τ =ᶠ[𝓝 (σ y₀)] id := by
    filter_upwards [hUτ] with z hz
    simp only [hτdef, hσdef, Function.comp_apply, id, ψ.right_inv hz.2, e.right_inv hz.1]
  have hgeq : g ∘ ψ =ᶠ[𝓝 y₀] h ∘ σ := by
    filter_upwards [hUσ] with y hy
    change g (ψ y) = g (e.symm (e (ψ y)))
    rw [e.left_inv hy.2]
  have hcrit' : fderiv ℝ h (σ y₀) = 0 := by
    rw [← MorseExistence.fderiv_comp_eq_zero_iff hh hσ hτ hτσ hστ, ← hgeq.fderiv_eq]
    exact hcrit
  have hcritp : DifferentialGeometry.Topology.Morse.IsCriticalPointAt I g p := hcrit_iff.2 hcrit
  have hHess : DifferentialGeometry.Topology.Morse.chartHessianAt (g ∘ ψ) y₀ = DifferentialGeometry.Topology.Morse.chartHessianAt (h ∘ σ) y₀ :=
    MorseExistence.chartHessianAt_congr hgeq
  have hHessp : hessianAt I g p = DifferentialGeometry.Topology.Morse.chartHessianAt h (σ y₀) := rfl
  refine ⟨?_, ?_⟩
  · change (Morse.IsCriticalPointAt I g p ∧
      (QuadraticMap.associated (R := ℝ) (hessianAt I g p)).SeparatingLeft) ↔ _
    rw [hHessp, hHess, MorseExistence.separatingLeft_chartHessianAt_comp_iff hh hσ hτ hτσ hστ
      hcrit']
    exact ⟨fun hx => hx.2, fun hx => ⟨hcritp, hx⟩⟩
  · unfold morseIndex
    rw [hHessp, hHess]
    set S := fderiv ℝ σ y₀ with hS
    set T := fderiv ℝ τ (σ y₀) with hT
    have hτσx : τ (σ y₀) = y₀ := hτσ.eq_of_nhds
    have hTS : ∀ u, T (S u) = u := by
      intro u
      have h1 : fderiv ℝ (τ ∘ σ) y₀ = T.comp S :=
        fderiv_comp y₀ (hτ.differentiableAt (by norm_num)) (hσ.differentiableAt (by norm_num))
      have h2 : fderiv ℝ (τ ∘ σ) y₀ = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
        rw [hτσ.fderiv_eq]; exact fderiv_id
      have := congrArg (fun A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => A u) (h1.symm.trans h2)
      simpa using this
    have hST : ∀ w, S (T w) = w := by
      intro w
      have hσ' : DifferentiableAt ℝ σ (τ (σ y₀)) := by
        rw [hτσx]; exact hσ.differentiableAt (by norm_num)
      have h1 : fderiv ℝ (σ ∘ τ) (σ y₀) = (fderiv ℝ σ (τ (σ y₀))).comp T :=
        fderiv_comp (σ y₀) hσ' (hτ.differentiableAt (by norm_num))
      rw [hτσx] at h1
      have h2 : fderiv ℝ (σ ∘ τ) (σ y₀) = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
        rw [hστ.fderiv_eq]; exact fderiv_id
      have := congrArg (fun A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => A w) (h1.symm.trans h2)
      simpa using this
    have hequiv : QuadraticMap.Equivalent (DifferentialGeometry.Topology.Morse.chartHessianAt (h ∘ σ) y₀)
        (DifferentialGeometry.Topology.Morse.chartHessianAt h (σ y₀)) := by
      let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
        { toFun := fun u => S u
          map_add' := fun u v => map_add S u v
          map_smul' := fun c u => map_smul S c u
          invFun := fun w => T w
          left_inv := fun u => hTS u
          right_inv := fun w => hST w }
      refine ⟨⟨L, fun u => ?_⟩⟩
      change fderiv ℝ (fderiv ℝ h) (σ y₀) (S u) (S u) =
        fderiv ℝ (fderiv ℝ (h ∘ σ)) y₀ u u
      rw [MorseExistence.fderiv_fderiv_comp_of_fderiv_eq_zero hh hσ hcrit']
    exact hequiv.sigNeg_eq.symm

end

end DifferentialGeometry.Topology.Morse
