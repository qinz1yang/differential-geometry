import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.Deriv.Add
import DifferentialGeometry.Analysis.ODE.Flow.GlobalSliceSmoothness
import DifferentialGeometry.Analysis.ODE.IntegralCurveNaturality
import DifferentialGeometry.Analysis.ODE.Flow.Complete

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem contDiff_globalIntegralCurveFamily
    {v : E → E} (hv : ContDiff ℝ ∞ v) {Γ : E → ℝ → E}
    (hzero : ∀ x, Γ x 0 = x)
    (hderiv : ∀ x t, HasDerivAt (Γ x) (v (Γ x t)) t) :
    ContDiff ℝ ∞ (Function.uncurry Γ) := by
  let V : (x : E) → TangentSpace 𝓘(ℝ, E) x := v
  have hV : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
      (fun x : E ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
    exact contMDiff_vectorSpace_iff_contDiff.mpr (by simpa [V] using hv)
  have hΓM (x : E) : IsMIntegralCurve (Γ x) V := by
    exact isMIntegralCurve_iff_isMIntegralCurveOn.mpr
      (isMIntegralCurveOn_iff_isIntegralCurveOn.mpr (fun t _ ↦ (hderiv x t).hasDerivWithinAt))
  let hcompleteM : ∀ x : E, ∃ γ : ℝ → E, γ 0 = x ∧ IsMIntegralCurve γ V :=
    fun x ↦ ⟨Γ x, hzero x, hΓM x⟩
  have hflow := DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_complete
    V hV hcompleteM
  rw [← modelWithCornersSelf_prod] at hflow
  rw [chartedSpaceSelf_prod] at hflow
  have hEq (x : E) :
      DifferentialGeometry.Analysis.ODE.curveAt V hcompleteM x = Γ x := by
    apply DifferentialGeometry.Analysis.ODE.integralCurve_eq_of_agree_zero V
      (hV.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞))
      (DifferentialGeometry.Analysis.ODE.curveAt_integralCurve V hcompleteM x) (hΓM x)
    simp [DifferentialGeometry.Analysis.ODE.curveAt_zero, hzero]
  have hcomp : ContDiff ℝ ∞ (fun p : E × ℝ ↦
      DifferentialGeometry.Analysis.ODE.curveAt V hcompleteM p.1 p.2) :=
    hflow.contDiff.comp (contDiff_snd.prodMk contDiff_fst)
  have hcur : (fun p : E × ℝ ↦
      DifferentialGeometry.Analysis.ODE.curveAt V hcompleteM p.1 p.2) =
      Function.uncurry Γ := by
    funext p
    exact congrFun (hEq p.1) p.2
  rw [hcur] at hcomp
  exact hcomp

theorem exists_smoothFlow_of_globalIntegralCurves
    {v : E → E} (hv : ContDiff ℝ ∞ v)
    (hcomplete : ∀ x : E, ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, HasDerivAt γ (v (γ t)) t) :
    ∃ D : ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      ContDiff ℝ ∞ (fun p : ℝ × E ↦ D p.1 p.2) ∧
      (∀ x t, HasDerivAt (fun r ↦ D r x) (v (D t x)) t) ∧
      D 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧
      (∀ s t, D (s + t) = (D s).trans (D t)) ∧
      ∀ t, (D t).symm = D (-t) := by
  let V : (x : E) → TangentSpace 𝓘(ℝ, E) x := v
  have hV : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
      (fun x : E ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
    exact contMDiff_vectorSpace_iff_contDiff.mpr (by simpa [V] using hv)
  have hcompleteM : ∀ x : E, ∃ γ : ℝ → E, γ 0 = x ∧ IsMIntegralCurve γ V := by
    intro x
    obtain ⟨γ, h0, hd⟩ := hcomplete x
    exact ⟨γ, h0, isMIntegralCurve_iff_isMIntegralCurveOn.mpr
      (isMIntegralCurveOn_iff_isIntegralCurveOn.mpr (fun t _ ↦ (hd t).hasDerivWithinAt))⟩
  let D : ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    fun t ↦ DifferentialGeometry.Analysis.ODE.curveAtDiffeomorph V hV hcompleteM t
  have hflow := DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_complete
    V hV hcompleteM
  rw [← modelWithCornersSelf_prod] at hflow
  rw [chartedSpaceSelf_prod] at hflow
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [D] using hflow.contDiff
  · intro x t
    have h := DifferentialGeometry.Analysis.ODE.curveAt_integralCurve V hcompleteM x
    have hInt : IsIntegralCurve
        (fun r ↦ DifferentialGeometry.Analysis.ODE.curveAt V hcompleteM x r) (fun _ ↦ V) :=
      isIntegralCurveOn_univ.mp
        (isMIntegralCurveOn_iff_isIntegralCurveOn.mp (h.isMIntegralCurveOn univ))
    simpa [D] using hInt t
  · exact DifferentialGeometry.Analysis.ODE.curveAtDiffeomorph_zero V hV hcompleteM
  · intro s t
    exact DifferentialGeometry.Analysis.ODE.curveAtDiffeomorph_add V hV hcompleteM s t
  · intro t
    exact DifferentialGeometry.Analysis.ODE.curveAtDiffeomorph_symm V hV hcompleteM t

end DifferentialGeometry.Analysis
