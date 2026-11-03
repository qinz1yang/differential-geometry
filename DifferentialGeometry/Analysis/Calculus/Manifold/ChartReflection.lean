module

public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Geometry.Manifold.Riemannian.Basic

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]

theorem mdifferentiableWithinAt_of_injective_mfderiv_comp
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : Q → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    {u : V → Q} {s : Set V} {z : V} (hz : z ∈ s)
    (hu : ContinuousWithinAt u s z)
    (hi : Function.Injective (mfderiv I 𝓘(ℝ, F) e (u z)))
    (hh : DifferentiableWithinAt ℝ (e ∘ u) s z) :
    MDifferentiableWithinAt 𝓘(ℝ, V) I u s z := by
  let D : E →L[ℝ] F := mfderiv I 𝓘(ℝ, F) e (u z)
  obtain ⟨p, hp⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let pC : F →L[ℝ] E := p.toContinuousLinearMap
  have hleft : Function.LeftInverse pC D := by
    intro v
    exact congrArg (fun A : E →ₗ[ℝ] E => A v) hp
  have hout : HasFDerivAt (e ∘ (extChartAt I (u z)).symm) D
      (extChartAt I (u z) (u z)) := by
    have h := (he.mdifferentiable one_ne_zero (u z)).hasMFDerivAt.2
    have h' : HasFDerivWithinAt (e ∘ (extChartAt I (u z)).symm) D Set.univ
        (extChartAt I (u z) (u z)) := by
      simp only [I.range_eq_univ, writtenInExtChartAt,
        extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
      convert! h using 1
    exact h'.hasFDerivAt Filter.univ_mem
  have hcont : ContinuousWithinAt (extChartAt I (u z) ∘ u) s z :=
    (continuousAt_extChartAt (I := I) (u z)).comp_continuousWithinAt hu
  have heq : (e ∘ (extChartAt I (u z)).symm) ∘ (extChartAt I (u z) ∘ u)
      =ᶠ[𝓝[s] z] e ∘ u := by
    filter_upwards [hu.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (I := I) (u z))]
      with w hw
    exact congrArg e ((extChartAt I (u z)).left_inv hw)
  have hcoord : HasFDerivWithinAt (extChartAt I (u z) ∘ u)
      (pC.comp (fderivWithin ℝ (e ∘ u) s z)) s z :=
    HasFDerivWithinAt.of_comp_of_leftInverse (t := Set.univ)
      (hcont.tendsto_nhdsWithin (fun _ _ => Set.mem_univ _))
      hout.hasFDerivWithinAt hh.hasFDerivWithinAt heq hleft hz
  apply mdifferentiableWithinAt_iff_target.mpr
  exact ⟨hu, hcoord.differentiableWithinAt.mdifferentiableWithinAt⟩

end DifferentialGeometry.Analysis
