module

public import DifferentialGeometry.Geometry.Connection.ConnectionDifference.Basic

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

def metricCovDeriv (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X Y Z : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  NormedSpace.fromTangentSpace (g.inner x (Y x) (Z x))
      (mfderiv I 𝓘(ℝ) (fun b => g.inner b (Y b) (Z b)) x (X x))
    - g.inner x (cov.toFun Y x (X x)) (Z x)
    - g.inner x (Y x) (cov.toFun Z x (X x))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem metricCovDeriv_symm_right (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X Y Z : Π b : M, TangentSpace I b) (x : M) :
    metricCovDeriv (I := I) g cov X Y Z x = metricCovDeriv (I := I) g cov X Z Y x := by
  have hfun : (fun b : M => g.inner b (Z b) (Y b)) = (fun b : M => g.inner b (Y b) (Z b)) := by
    funext b; rw [g.symm b (Z b) (Y b)]
  have hD := congrArg
    (fun f : M → ℝ => NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ) f x (X x))) hfun
  beta_reduce at hD
  unfold metricCovDeriv
  rw [hD, g.symm x (cov.toFun Y x (X x)) (Z x), g.symm x (Y x) (cov.toFun Z x (X x))]
  ring

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [T2Space M] [BoundarylessManifold I M] in
theorem metricCovDeriv_self_eq_zero (g : SmoothRiemannianMetric I M)
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    metricCovDeriv (I := I) g (leviCivitaConnection (I := I) g) X Y Z x = 0 := by
  have hmc := (leviCivitaConnection_isMetricCompatible (I := I) g).apply hY hZ (X x)
  have hmc' : NormedSpace.fromTangentSpace (g.inner x (Y x) (Z x))
      ((mfderiv I 𝓘(ℝ) (fun b => g.inner b (Y b) (Z b)) x) (X x)) =
      g.inner x ((leviCivitaConnection (I := I) g).toFun Y x (X x)) (Z x) +
        g.inner x (Y x) ((leviCivitaConnection (I := I) g).toFun Z x (X x)) := hmc
  unfold metricCovDeriv
  rw [hmc']
  ring

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem metricCovDeriv_congr
    (g : SmoothRiemannianMetric I M)
    (D C : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X Y Z : (y : M) → TangentSpace I y) (x : M)
    (hDC : ∀ σ : (y : M) → TangentSpace I y,
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) x → D σ x = C σ x)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% Y) x)
    (hZ : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% Z) x) :
    metricCovDeriv (I := I) g D X Y Z x =
      metricCovDeriv (I := I) g C X Y Z x := by
  unfold metricCovDeriv
  rw [hDC Y hY, hDC Z hZ]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connectionDifference_koszul (g₁ g₀ : SmoothRiemannianMetric I M)
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    2 * g₁.inner x (Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (X x)) (Z x) =
      metricCovDeriv (I := I) g₁ (leviCivitaConnection (I := I) g₀) X Y Z x
      + metricCovDeriv (I := I) g₁ (leviCivitaConnection (I := I) g₀) Y X Z x
      - metricCovDeriv (I := I) g₁ (leviCivitaConnection (I := I) g₀) Z X Y x := by
  have hK1 :
      2 * g₁.inner x ((leviCivitaConnection (I := I) g₁).toFun Y x (X x)) (Z x) =
        NormedSpace.fromTangentSpace (g₁.inner x (Y x) (Z x))
          (mfderiv I 𝓘(ℝ) (fun b => g₁.inner b (Y b) (Z b)) x (X x))
        + NormedSpace.fromTangentSpace (g₁.inner x (X x) (Z x))
          (mfderiv I 𝓘(ℝ) (fun b => g₁.inner b (X b) (Z b)) x (Y x))
        - NormedSpace.fromTangentSpace (g₁.inner x (X x) (Y x))
          (mfderiv I 𝓘(ℝ) (fun b => g₁.inner b (X b) (Y b)) x (Z x))
        + g₁.inner x (VectorField.mlieBracket I X Y x) (Z x)
        - g₁.inner x (VectorField.mlieBracket I X Z x) (Y x)
        - g₁.inner x (VectorField.mlieBracket I Y Z x) (X x) := by
    have h := leviCivitaConnection_inner_eq_koszulScalar g₁ X Y Z x hX hY hZ
    unfold koszulScalar at h
    rw [show (fun b => g₁.inner b (Z b) (X b)) =
        (fun b => g₁.inner b (X b) (Z b)) by
          funext b; exact g₁.symm b _ _] at h
    rw [VectorField.mlieBracket_swap_apply (I := I) (V := Z) (W := X) (x := x)] at h
    simp only [map_neg] at h
    rw [g₁.symm x (X x) (VectorField.mlieBracket I Y Z x),
      g₁.symm x (Y x) (VectorField.mlieBracket I X Z x),
      g₁.symm x (Z x) (VectorField.mlieBracket I X Y x)] at h
    simp only [DifferentialGeometry.mvfderiv_real_eq_mfderiv] at h
    change 2 * g₁.inner x (leviCivitaConnection g₁ Y x (X x)) (Z x) = _
    linarith [h]
  have hTF : ∀ ⦃A B : Π y : M, TangentSpace I y⦄ ⦃y : M⦄,
      MDiffAt (T% A) y → MDiffAt (T% B) y →
      (leviCivitaConnection (I := I) g₀).toFun B y (A y) - (leviCivitaConnection (I := I) g₀).toFun A y (B y)
        = VectorField.mlieBracket I A B y := fun A B y hA hB =>
    (CovariantDerivative.torsion_eq_zero_iff (leviCivitaConnection (I := I) g₀)).mp
      (leviCivitaConnection_torsion_eq_zero (I := I) g₀) hA hB
  have tf_XY := hTF hX hY
  have tf_XZ := hTF hX hZ
  have tf_YZ := hTF hY hZ
  set nXY := (leviCivitaConnection (I := I) g₀).toFun Y x (X x) with hnXY
  set nYX := (leviCivitaConnection (I := I) g₀).toFun X x (Y x) with hnYX
  set nXZ := (leviCivitaConnection (I := I) g₀).toFun Z x (X x) with hnXZ
  set nZX := (leviCivitaConnection (I := I) g₀).toFun X x (Z x) with hnZX
  set nYZ := (leviCivitaConnection (I := I) g₀).toFun Z x (Y x) with hnYZ
  set nZY := (leviCivitaConnection (I := I) g₀).toFun Y x (Z x) with hnZY
  rw [Connection.ConnectionDifference.connectionDifference_apply (I := I) g₁ g₀ hY (X x)]
  unfold metricCovDeriv
  simp only [← hnXY, ← hnYX, ← hnXZ, ← hnZX, ← hnYZ, ← hnZY]
  rw [← tf_XY, ← tf_XZ, ← tf_YZ] at hK1
  have hlin : ∀ a b c : TangentSpace I x,
      g₁.inner x (a - b) c = g₁.inner x a c - g₁.inner x b c := fun a b c => by
    simp [map_sub, sub_apply]
  rw [hlin, hlin, hlin] at hK1
  rw [map_sub, sub_apply, mul_sub]
  rw [hK1]
  rw [g₁.symm x (Y x) nXZ, g₁.symm x (X x) nYZ, g₁.symm x (X x) nZY]
  let dYZ : ℝ := (mfderiv I 𝓘(ℝ) (fun b => g₁.inner b (Y b) (Z b)) x) (X x)
  let dXZ : ℝ := (mfderiv I 𝓘(ℝ) (fun b => g₁.inner b (X b) (Z b)) x) (Y x)
  let dXY : ℝ := (mfderiv I 𝓘(ℝ) (fun b => g₁.inner b (X b) (Y b)) x) (Z x)
  let pXY : ℝ := g₁.inner x nXY (Z x)
  let pYX : ℝ := g₁.inner x nYX (Z x)
  let pXZ : ℝ := g₁.inner x nXZ (Y x)
  let pZX : ℝ := g₁.inner x nZX (Y x)
  let pYZ : ℝ := g₁.inner x nYZ (X x)
  let pZY : ℝ := g₁.inner x nZY (X x)
  change (dYZ + dXZ - dXY + (pXY - pYX) - (pXZ - pZX) - (pYZ - pZY)) -
      2 * pXY =
    dYZ - pXY - pXZ + (dXZ - pYX - pYZ) - (dXY - pZX - pZY)
  ring

def metricDiffCovDeriv (g₁ g₀ : SmoothRiemannianMetric I M)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  metricCovDeriv (I := I) g₁ (leviCivitaConnection (I := I) g₀) X Y Z x
    - metricCovDeriv (I := I) g₀ (leviCivitaConnection (I := I) g₀) X Y Z x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem metricDiffCovDeriv_symm_right (g₁ g₀ : SmoothRiemannianMetric I M)
    (X Y Z : Π b : M, TangentSpace I b) (x : M) :
    metricDiffCovDeriv (I := I) g₁ g₀ X Y Z x = metricDiffCovDeriv (I := I) g₁ g₀ X Z Y x := by
  unfold metricDiffCovDeriv
  rw [metricCovDeriv_symm_right (I := I) g₁ (leviCivitaConnection (I := I) g₀) X Y Z x,
    metricCovDeriv_symm_right (I := I) g₀ (leviCivitaConnection (I := I) g₀) X Y Z x]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [T2Space M] [BoundarylessManifold I M] in
theorem metricDiffCovDeriv_eq_metricCovDeriv (g₁ g₀ : SmoothRiemannianMetric I M)
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    metricDiffCovDeriv (I := I) g₁ g₀ X Y Z x =
      metricCovDeriv (I := I) g₁ (leviCivitaConnection (I := I) g₀) X Y Z x := by
  unfold metricDiffCovDeriv
  rw [metricCovDeriv_self_eq_zero (I := I) g₀ hY hZ, sub_zero]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connectionDifference_koszul_metricDiff (g₁ g₀ : SmoothRiemannianMetric I M)
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    2 * g₁.inner x (Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (X x)) (Z x) =
      metricDiffCovDeriv (I := I) g₁ g₀ X Y Z x
      + metricDiffCovDeriv (I := I) g₁ g₀ Y X Z x
      - metricDiffCovDeriv (I := I) g₁ g₀ Z X Y x := by
  rw [metricDiffCovDeriv_eq_metricCovDeriv (I := I) g₁ g₀ hY hZ,
      metricDiffCovDeriv_eq_metricCovDeriv (I := I) g₁ g₀ hX hZ,
      metricDiffCovDeriv_eq_metricCovDeriv (I := I) g₁ g₀ hX hY]
  exact connectionDifference_koszul (I := I) g₁ g₀ hX hY hZ

end Connection
end Geometry
end DifferentialGeometry
