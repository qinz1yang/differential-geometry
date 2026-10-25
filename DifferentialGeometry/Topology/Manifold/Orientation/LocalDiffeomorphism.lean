import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback
import DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison
import DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

private theorem isLocallyConstant_orientation_agreement
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    {G : M → N} (hG : IsLocalDiffeomorph I I ∞ G)
    {n : ℕ} (OM : ManifoldOrientation I M n) (ON : ManifoldOrientation I N n) :
    IsLocallyConstant (fun x => Orientation.map (Fin n)
      ((hG x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv (OM.orientation x) =
        ON.orientation (G x)) := by
  have hd := OM.dimension_eq
  subst n
  let sM := smoothOrientationOfManifoldOrientation I OM
  let sN := smoothOrientationOfManifoldOrientation I ON
  let hb := fun x => ((hG x).mfderivToContinuousLinearEquiv (by simp)).bijective
  let sP := pullbackSmoothOrientation I I G hG.contMDiff hb sN
  have hc := smoothOrientation_agreement_locallyConstant I sP sM
  have heq : (fun x => sP.val x = sM.val x) =
      (fun x => Orientation.map (Fin (Module.finrank ℝ E))
        ((hG x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv (OM.orientation x) =
          ON.orientation (G x)) := by
    funext x
    apply propext
    have h := pullbackSmoothOrientation_eq_iff I I G hG.contMDiff hb sN sM x
    rw [tangentOrientationEquiv_self] at h
    have hlin : (differentialEquivOfBijective I I G hb x).toLinearEquiv =
        ((hG x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv := by
      apply LinearEquiv.ext
      intro w
      rfl
    rw [hlin] at h
    exact h
  exact heq ▸ hc

theorem orientation_map_eq_of_isPreconnected_source
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [PreconnectedSpace M] {G : M → N} (hG : IsLocalDiffeomorph I I ∞ G)
    {n : ℕ} (OM : ManifoldOrientation I M n) (ON : ManifoldOrientation I N n) {x₀ : M}
    (h₀ : Orientation.map (Fin n)
      ((hG x₀).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (OM.orientation x₀) = ON.orientation (G x₀)) :
    ∀ x : M, Orientation.map (Fin n)
      ((hG x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (OM.orientation x) = ON.orientation (G x) := by
  intro x
  have hx := (isLocallyConstant_orientation_agreement hG OM ON).apply_eq_of_preconnectedSpace x x₀
  rw [hx]
  exact h₀

end DifferentialGeometry.Topology.Manifold
