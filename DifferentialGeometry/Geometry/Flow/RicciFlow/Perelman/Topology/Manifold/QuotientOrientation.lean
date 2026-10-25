import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback
import DifferentialGeometry.Geometry.Exponential.Flat.DeckTranslation

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E H V M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem det_pos_of_orientation_of_quotient_eq
    {q : V → M} (hq : ContMDiff 𝓘(ℝ, V) I ∞ q)
    (hbij : ∀ z : V, Function.Bijective (mfderiv 𝓘(ℝ, V) I q z))
    (oM : SmoothOrientation I M)
    {T : V → V} (hT : MDifferentiable 𝓘(ℝ, V) 𝓘(ℝ, V) T)
    (hTq : ∀ z : V, q (T z) = q z) (z : V) :
    0 < LinearMap.det ((fderiv ℝ T z : V →L[ℝ] V) : V →ₗ[ℝ] V) := by
  classical
  set D : V →L[ℝ] V := fderiv ℝ T z with hD
  have hcomp : q ∘ T = q := funext hTq
  have hchain : ∀ v, mfderiv 𝓘(ℝ, V) I q (T z) (D v) = mfderiv 𝓘(ℝ, V) I q z v := by
    intro v
    have h := mfderiv_comp z ((hq (T z)).mdifferentiableAt (by simp)) (hT z)
    rw [hcomp] at h
    rw [h]
    exact congrArg (mfderiv 𝓘(ℝ, V) I q (T z))
      (congrArg (fun L : V →L[ℝ] V => L v) (mfderiv_eq_fderiv (f := T) (x := z))).symm
  have hinj : Function.Injective D := by
    intro a b hab
    apply (hbij z).1
    rw [← hchain a, ← hchain b, hab]
  have hsurj : Function.Surjective (D : V →ₗ[ℝ] V) := LinearMap.injective_iff_surjective.mp hinj
  let G : V ≃ₗ[ℝ] V := LinearEquiv.ofBijective (D : V →ₗ[ℝ] V) ⟨hinj, hsurj⟩
  let dF := differentialEquivOfBijective 𝓘(ℝ, V) I q hbij
  let O := pullbackSmoothOrientation 𝓘(ℝ, V) I q hq hbij oM
  have hO : ∀ w, O.val w = tangentOrientationEquiv (dF w).symm.toLinearEquiv (oM.val (q w)) :=
    fun w => pullbackSmoothOrientation_apply 𝓘(ℝ, V) I q hq hbij oM w
  have hdiff : (dF z).symm.toLinearEquiv = (dF (T z)).symm.toLinearEquiv.trans G.symm := by
    apply LinearEquiv.ext
    intro w
    apply (dF z).injective
    change dF z ((dF z).symm w) = dF z (G.symm ((dF (T z)).symm w))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change w = mfderiv 𝓘(ℝ, V) I q z (G.symm ((dF (T z)).symm w))
    rw [← hchain]
    have hG : D (G.symm ((dF (T z)).symm w)) = (dF (T z)).symm w :=
      G.apply_symm_apply ((dF (T z)).symm w)
    rw [hG]
    exact ((dF (T z)).apply_symm_apply w).symm
  have hkey : O.val z = Orientation.map _ G.symm (O.val (T z)) := by
    rw [hO z, hO (T z), hdiff, tangentOrientationEquiv_trans, tangentOrientationEquiv_self, hTq z]
  have hconst : O.val (T z) = O.val z := smoothOrientation_model_apply_eq O (T z) z
  rw [hconst] at hkey
  have hfix : Orientation.map (Fin (Module.finrank ℝ V)) G (O.val z) = O.val z := by
    conv_lhs => rw [hkey]
    rw [← Orientation.map_symm]
    exact Equiv.apply_symm_apply _ _
  have hpos := (Orientation.map_eq_iff_det_pos (O.val z) G (by simp)).mp hfix
  have hGD : (G : V →ₗ[ℝ] V) = (D : V →ₗ[ℝ] V) := rfl
  rwa [hGD] at hpos

end DifferentialGeometry.Topology.Manifold
