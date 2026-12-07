module

public import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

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


section OrientationComp

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] in
theorem preservesOrientation_of_comp (f : M ≃ₘ⟮I, I'⟯ N) (FM : M → X) (FN : N → X)
    (hFN : ∀ y, MDifferentiableAt I' J FN y) (hcomp : ∀ x, FN (f x) = FM x)
    (oM : ManifoldOrientation I M 3) (oN : ManifoldOrientation I' N 3)
    (O : ManifoldOrientation J X 3)
    (hM : ∀ x, ∃ L : TangentSpace I x ≃ₗ[ℝ] TangentSpace J (FM x),
      (∀ v, L v = mfderiv I J FM x v) ∧
        Orientation.map (Fin 3) L (oM.orientation x) = O.orientation (FM x))
    (hN : ∀ y, ∃ L : TangentSpace I' y ≃ₗ[ℝ] TangentSpace J (FN y),
      (∀ v, L v = mfderiv I' J FN y v) ∧
        Orientation.map (Fin 3) L (oN.orientation y) = O.orientation (FN y)) :
    f.preservesOrientation oM oN := by
  intro x
  obtain ⟨LM, hLM, hoM⟩ := hM x
  obtain ⟨LN, hLN, hoN⟩ := hN (f x)
  let D := (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have hFM : FM = FN ∘ f := funext fun x => (hcomp x).symm
  have key : ∀ v, LN (D v) = LM v := by
    intro v
    rw [hLM, hLN]
    have hc := mfderiv_comp x (hFN (f x)) (f.mdifferentiable (by simp) x)
    rw [← hFM] at hc
    rw [hc]
    rfl
  have hDL : D.trans LN = LM := LinearEquiv.ext key
  apply (Orientation.map (Fin 3) LN).injective
  let o := oM.orientation x
  have h1 : Orientation.map (Fin 3) (D.trans LN) o =
      Orientation.map (Fin 3) LN (Orientation.map (Fin 3) D o) := by
    induction o using Module.Ray.ind with
    | h v hv => rfl
  have e3 : O.orientation (FN (f x)) = O.orientation (FM x) := by rw [hcomp x]
  exact h1.symm.trans ((congrArg (fun L => Orientation.map (Fin 3) L (oM.orientation x))
    hDL).trans (hoM.trans (e3.symm.trans hoN.symm)))

end OrientationComp

end DifferentialGeometry.Topology.Manifold
