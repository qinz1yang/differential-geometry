module

public import DifferentialGeometry.Analysis.Calculus.Hessian.Quadratic
public import DifferentialGeometry.Analysis.Calculus.Inverse.PartialDerivative
public import DifferentialGeometry.Analysis.Calculus.Inverse.MovingImplicit

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Filter
open scoped ContDiff

namespace DifferentialGeometry
namespace Analysis

theorem sectionCompD2
    {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace Real P]
    [NormedAddCommGroup X] [NormedSpace Real X]
    [NormedAddCommGroup Y] [NormedSpace Real Y]
    (F : P × X → Y) (v : P → X) (p a b : P)
    (hF : ContDiffAt Real 2 F (p, v p))
    (hv : ContDiffAt Real 2 v p) :
    fderiv Real (fderiv Real (fun z ↦ F (z, v z))) p a b =
      partialFDeriv₂ F p (v p)
          (fderiv Real (fderiv Real v) p a b) +
        fderiv Real (fderiv Real F) (p, v p)
          (a, fderiv Real v p a) (b, fderiv Real v p b) := by
  let G : P → P × X := fun z ↦ (id z, v z)
  let H : P → Y := fun z ↦ F (G z)
  let A : P → (P × X →L[Real] Y) := fun z ↦ fderiv Real F (G z)
  let U : P → P × X := fun z ↦ (b, fderiv Real v z b)
  have hG : ContDiffAt Real 2 G p := by
    simpa only [G] using (contDiffAt_id.prodMk hv)
  have hH : ContDiffAt Real 2 H p := by
    change ContDiffAt Real 2 (F ∘ G) p
    exact hF.comp p hG
  have hGdiff : DifferentiableAt Real G p :=
    hG.differentiableAt (by norm_num)
  have hvDiff : DifferentiableAt Real v p :=
    hv.differentiableAt (by norm_num)
  have hvDeriv : DifferentiableAt Real (fderiv Real v) p :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hFDeriv : DifferentiableAt Real (fderiv Real F) (G p) := by
    change DifferentiableAt Real (fderiv Real F) (p, v p)
    exact (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hHDeriv : DifferentiableAt Real (fderiv Real H) p :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hA : DifferentiableAt Real A p := by
    change DifferentiableAt Real ((fderiv Real F) ∘ G) p
    exact hFDeriv.comp p hGdiff
  have hvApply : DifferentiableAt Real (fun z ↦ fderiv Real v z b) p :=
    hvDeriv.clm_apply (differentiableAt_const b)
  have hU : DifferentiableAt Real U p := by
    simpa only [U] using (differentiableAt_const b).prodMk hvApply
  have hG_apply (c : P) :
      fderiv Real G p c = (c, fderiv Real v p c) := by
    dsimp only [G]
    rw [DifferentiableAt.fderiv_prodMk differentiableAt_id hvDiff]
    simp only [ContinuousLinearMap.prod_apply, fderiv_id,
      ContinuousLinearMap.id_apply]
  have hU_apply :
      fderiv Real U p a =
        (0, fderiv Real (fderiv Real v) p a b) := by
    dsimp only [U]
    rw [DifferentiableAt.fderiv_prodMk (differentiableAt_const b) hvApply]
    simp only [ContinuousLinearMap.prod_apply]
    rw [Calculus.fderiv_clm_apply_const hvDeriv b a]
    simp
  have hA_apply :
      fderiv Real A p a =
        fderiv Real (fderiv Real F) (G p)
          (a, fderiv Real v p a) := by
    change fderiv Real (fun z ↦ fderiv Real F (G z)) p a = _
    rw [fderiv_fun_comp p hFDeriv hGdiff, ContinuousLinearMap.comp_apply,
      hG_apply]
  have hvEventually : ∀ᶠ z in nhds p, ContDiffAt Real 2 v z :=
    hv.eventually (by norm_num)
  have hFEventually : ∀ᶠ z in nhds p, ContDiffAt Real 2 F (G z) :=
    hG.continuousAt (hF.eventually (by norm_num))
  have hfirst :
      (fun z ↦ fderiv Real H z b) =ᶠ[nhds p]
        (fun z ↦ A z (U z)) := by
    filter_upwards [hvEventually, hFEventually] with z hzv hzF
    have hzvDiff : DifferentiableAt Real v z :=
      hzv.differentiableAt (by norm_num)
    have hGzDiff : DifferentiableAt Real G z := by
      simpa only [G] using differentiableAt_id.prodMk hzvDiff
    have hcomp :
        fderiv Real H z =
          (fderiv Real F (G z)).comp (fderiv Real G z) := by
      simpa only [H] using
        fderiv_fun_comp z (hzF.differentiableAt (by norm_num)) hGzDiff
    have hGz_apply :
        fderiv Real G z b = (b, fderiv Real v z b) := by
      dsimp only [G]
      rw [DifferentiableAt.fderiv_prodMk differentiableAt_id hzvDiff]
      simp only [ContinuousLinearMap.prod_apply, fderiv_id,
        ContinuousLinearMap.id_apply]
    dsimp only [A, U]
    rw [hcomp, ContinuousLinearMap.comp_apply, hGz_apply]
  have hderivEq :
      fderiv Real (fun z ↦ fderiv Real H z b) p a =
        fderiv Real (fun z ↦ A z (U z)) p a :=
    congrArg (fun L : P →L[Real] Y ↦ L a) hfirst.fderiv_eq
  have hleft :
      fderiv Real (fun z ↦ fderiv Real H z b) p a =
        fderiv Real (fderiv Real H) p a b :=
    Calculus.fderiv_clm_apply_const hHDeriv b a
  have hright :
      fderiv Real (fun z ↦ A z (U z)) p a =
        partialFDeriv₂ F p (v p)
            (fderiv Real (fderiv Real v) p a b) +
          fderiv Real (fderiv Real F) (p, v p)
            (a, fderiv Real v p a) (b, fderiv Real v p b) := by
    rw [fderiv_clm_apply hA hU]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    rw [hU_apply, hA_apply]
    simp only [A, U, G, id_eq, partialFDeriv₂, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply]
  change fderiv Real (fderiv Real H) p a b = _
  calc
    _ = fderiv Real (fun z ↦ fderiv Real H z b) p a := hleft.symm
    _ = fderiv Real (fun z ↦ A z (U z)) p a := hderivEq
    _ = _ := hright

theorem sectionD2_cancel
    {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace Real P]
    [NormedAddCommGroup X] [NormedSpace Real X]
    [NormedAddCommGroup Y] [NormedSpace Real Y]
    (F : P × X → Y) (v : P → X) (p a b : P)
    (hF : ContDiffAt Real 2 F (p, v p))
    (hv : ContDiffAt Real 2 v p)
    (hJ : (partialFDeriv₂ F p (v p)).IsInvertible) :
    (partialFDeriv₂ F p (v p)).inverse
        (fderiv Real (fderiv Real (fun z ↦ F (z, v z))) p a b -
          fderiv Real (fderiv Real F) (p, v p)
            (a, fderiv Real v p a) (b, fderiv Real v p b)) =
      fderiv Real (fderiv Real v) p a b := by
  rw [sectionCompD2 F v p a b hF hv, add_sub_cancel_right]
  exact ContinuousLinearMap.IsInvertible.inverse_apply_self hJ _

theorem fderiv_fderiv_prod_apply
    {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace Real P]
    [NormedAddCommGroup X] [NormedSpace Real X]
    [NormedAddCommGroup Y] [NormedSpace Real Y]
    (F : P × X → Y) (p : P) (x : X) (a b : P) (u v : X) :
    fderiv Real (fderiv Real F) (p, x) (a, u) (b, v) =
      fderiv Real (fderiv Real F) (p, x) (a, 0) (b, 0) +
        fderiv Real (fderiv Real F) (p, x) (a, 0) (0, v) +
        fderiv Real (fderiv Real F) (p, x) (0, u) (b, 0) +
        fderiv Real (fderiv Real F) (p, x) (0, u) (0, v) := by
  have ha : (a, u) = (a, 0) + (0, u) := by
    ext <;> simp
  have hb : (b, v) = (b, 0) + (0, v) := by
    ext <;> simp
  rw [ha, hb]
  simp only [map_add, add_apply]
  abel

end Analysis
end DifferentialGeometry

end

end

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace DifferentialGeometry
namespace Analysis

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem exists_secondDerivative_recovery_on_ball
    [CompleteSpace X]
    {F : P × X → Y} {p : P} {x : X}
    (hF : ContDiffAt ℝ 2 F (p, x))
    (hJ : (partialFDeriv₂ F p x).IsInvertible) :
    ∃ r > 0,
      ∀ (v : P → X) (z a b : P),
        (z, v z) ∈ Metric.closedBall (p, x) r →
        ContDiffAt ℝ 2 F (z, v z) →
        ContDiffAt ℝ 2 v z →
        (partialFDeriv₂ F z (v z)).inverse
            (fderiv ℝ (fderiv ℝ (fun y => F (y, v y))) z a b -
              fderiv ℝ (fderiv ℝ F) (z, v z)
                (a, fderiv ℝ v z a) (b, fderiv ℝ v z b)) =
          fderiv ℝ (fderiv ℝ v) z a b := by
  obtain ⟨r, hr, hinv, -⟩ :=
    exists_isInvertible_partialFDeriv₂_on_closedBall hF hJ
  exact ⟨r, hr, fun v z a b hz hFz hvz =>
    sectionD2_cancel F v z a b hFz hvz (hinv (z, v z) hz)⟩

end Analysis
end DifferentialGeometry

end
