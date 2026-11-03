module

public import DifferentialGeometry.Analysis.Calculus.Inverse.MovingImplicit
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace DifferentialGeometry
namespace Analysis

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem continuousAt_partialFDeriv₂
    {F : P × X → Y} {p : P} {x : X}
    (hF : ContDiffAt ℝ 2 F (p, x)) :
    ContinuousAt (fun z : P × X => partialFDeriv₂ F z.1 z.2) (p, x) := by
  let restrictVert : ((P × X) →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Y) :=
    (ContinuousLinearMap.compL ℝ X (P × X) Y).flip
      (ContinuousLinearMap.inr ℝ P X)
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ F) (p, x) :=
    hF.fderiv_right (by norm_num)
  have hcomp : ContinuousAt
      (fun z : P × X => restrictVert (fderiv ℝ F z)) (p, x) :=
    restrictVert.continuous.continuousAt.comp hdf.continuousAt
  have hcomp' : ContinuousAt
      (fun z : P × X =>
        (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ P X)) (p, x) := by
    simpa only [restrictVert, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply] using hcomp
  simpa only [partialFDeriv₂, Prod.eta] using hcomp'

theorem exists_isInvertible_partialFDeriv₂_on_closedBall
    [CompleteSpace X]
    {F : P × X → Y} {p0 : P} {x0 : X}
    (hF : ContDiffAt ℝ 2 F (p0, x0))
    (hJ : (partialFDeriv₂ F p0 x0).IsInvertible) :
    ∃ r > 0,
      (∀ z ∈ Metric.closedBall (p0, x0) r,
        (partialFDeriv₂ F z.1 z.2).IsInvertible) ∧
      ContinuousOn
        (fun z : P × X => (partialFDeriv₂ F z.1 z.2).inverse)
        (Metric.closedBall (p0, x0) r) := by
  let A : P × X → X →L[ℝ] Y := fun z => partialFDeriv₂ F z.1 z.2
  let S : Set (X →L[ℝ] Y) :=
    Set.range ((↑) : (X ≃L[ℝ] Y) → X →L[ℝ] Y)
  have hS : IsOpen S := ContinuousLinearEquiv.isOpen
  have hA0 : A (p0, x0) ∈ S := by
    rcases hJ with ⟨e, he⟩
    exact ⟨e, he⟩
  have hAcont : ContinuousAt A (p0, x0) :=
    continuousAt_partialFDeriv₂ hF
  have hpre : A ⁻¹' S ∈ 𝓝 (p0, x0) :=
    hAcont.preimage_mem_nhds (hS.mem_nhds hA0)
  have hcontInv : ContinuousOn
      (fun L : X →L[ℝ] Y => L.inverse) S := by
    intro L hL
    rcases hL with ⟨e, rfl⟩
    exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 1) e).continuousAt.continuousWithinAt
  have hev : ∀ᶠ z in 𝓝 (p0, x0), ContDiffAt ℝ 2 F z :=
    hF.eventually (by norm_num)
  have hcontEv : ∀ᶠ z in 𝓝 (p0, x0), ContinuousAt A z :=
    hev.mono fun z hz => continuousAt_partialFDeriv₂ hz
  have hgood : ∀ᶠ z in 𝓝 (p0, x0), ContinuousAt A z ∧ A z ∈ S :=
    hcontEv.and hpre
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨ε / 2, by linarith, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ Metric.ball (p0, x0) ε :=
      Metric.closedBall_subset_ball (by linarith) hz
    rcases (hball hz').2 with ⟨e, he⟩
    exact ⟨e, he⟩
  · have hAcontOn : ContinuousOn A (Metric.closedBall (p0, x0) (ε / 2)) := by
      intro z hz
      have hz' : z ∈ Metric.ball (p0, x0) ε :=
        Metric.closedBall_subset_ball (by linarith) hz
      exact (hball hz').1.continuousWithinAt
    exact hcontInv.comp hAcontOn
      (fun z hz => (hball (Metric.closedBall_subset_ball (by linarith) hz)).2)


theorem contDiffAt_inverse_partialFDeriv₂
    [CompleteSpace X]
    {F : P × X → Y} {p0 : P} {x0 : X}
    (hF : ContDiffAt ℝ 2 F (p0, x0))
    (hJ : (partialFDeriv₂ F p0 x0).IsInvertible) :
    ContDiffAt ℝ 1
      (fun z : P × X => (partialFDeriv₂ F z.1 z.2).inverse) (p0, x0) := by
  let restrictVert : ((P × X) →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Y) :=
    (ContinuousLinearMap.compL ℝ X (P × X) Y).flip
      (ContinuousLinearMap.inr ℝ P X)
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ F) (p0, x0) :=
    hF.fderiv_right (by norm_num)
  have hA_cd : ContDiffAt ℝ 1
      (fun z : P × X => restrictVert (fderiv ℝ F z)) (p0, x0) :=
    restrictVert.contDiff.contDiffAt.comp (p0, x0) hdf
  have hA : ContDiffAt ℝ 1
      (fun z : P × X => partialFDeriv₂ F z.1 z.2) (p0, x0) := by
    simpa only [partialFDeriv₂, Prod.eta, restrictVert,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] using hA_cd
  have hinv : ContDiffAt ℝ 1 ContinuousLinearMap.inverse
      (partialFDeriv₂ F p0 x0) :=
    (hJ.contDiffAt_map_inverse (𝕜 := ℝ) (n := 1)).of_le (by simp)
  exact hinv.comp (p0, x0) hA

end Analysis
end DifferentialGeometry

end
