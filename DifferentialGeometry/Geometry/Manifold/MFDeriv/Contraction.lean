module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

@[expose] public section

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold Topology

namespace DifferentialGeometry.Geometry.Manifold

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem abs_mvfderiv_sub_le_of_eventuallyEq {L : F →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1)
    {Efun Ffun : M → F} {η : M → ℝ} {x : M}
    (hE : MDifferentiableAt I 𝓘(ℝ, F) Efun x)
    (hF : MDifferentiableAt I 𝓘(ℝ, F) Ffun x)
    (hη : ∀ᶠ y in 𝓝 x, L (Ffun y) = η y) (v : TangentSpace I x) :
    |mvfderiv I (fun y => L (Efun y) - η y) x v| ≤
      ‖mvfderiv I Efun x v - mvfderiv I Ffun x v‖ := by
  let w : F := mvfderiv I Efun x v - mvfderiv I Ffun x v
  have hcongr : mvfderiv I (fun y => L (Efun y) - η y) x =
      mvfderiv I (fun y => L (Efun y - Ffun y)) x := by
    have heq : (fun y => L (Efun y) - η y) =ᶠ[𝓝 x]
        (fun y => L (Efun y - Ffun y)) := by
      filter_upwards [hη] with y hy
      rw [map_sub, hy]
    unfold mvfderiv
    rw [heq.mfderiv_eq]
    rfl
  have hsub : MDifferentiableAt I 𝓘(ℝ, F) (fun y => Efun y - Ffun y) x := hE.sub hF
  have hcomp : mvfderiv I (fun y => L (Efun y - Ffun y)) x v =
      L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (Efun x)) w) := by
    change mvfderiv I (L ∘ fun y => Efun y - Ffun y) x v =
      L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (Efun x)) w)
    rw [mvfderiv_comp_apply x L.differentiableAt.mdifferentiableAt hsub v]
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    have harg : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Efun x - Ffun x))
        (((mfderiv% (fun y => Efun y - Ffun y)) x) v) =
        (((mfderiv% (fun y => Efun y - Ffun y)) x) v) := rfl
    change L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (Efun x - Ffun x))
      (((mfderiv% (fun y => Efun y - Ffun y)) x) v)) =
      L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (Efun x)) w)
    rw [harg]
    change L (mvfderiv I (Efun - Ffun) x v) =
      L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (Efun x)) w)
    rw [mvfderiv_sub hE hF]
    rfl
  rw [hcongr, hcomp, ← Real.norm_eq_abs]
  have hnorm : ‖(NormedSpace.fromTangentSpace (𝕜 := ℝ) (Efun x)) w‖ = ‖w‖ := rfl
  calc
    ‖L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (Efun x)) w)‖ ≤
        ‖L‖ * ‖(NormedSpace.fromTangentSpace (𝕜 := ℝ) (Efun x)) w‖ := L.le_opNorm _
    _ = ‖L‖ * ‖w‖ := by rw [hnorm]
    _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = ‖w‖ := one_mul _

end DifferentialGeometry.Geometry.Manifold
