module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Basic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Scalar
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

@[expose] public section

namespace DifferentialGeometry.Geometry.Connection

open _root_.Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def leviCivitaConnection (g : SmoothRiemannianMetric I M) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  CovariantDerivative.leviCivitaConnection I M

theorem isLeviCivitaConnection_leviCivitaConnection (g : SmoothRiemannianMetric I M) :
    let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    (leviCivitaConnection g).IsLeviCivitaConnection := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem leviCivitaConnection_isMetricCompatible (g : SmoothRiemannianMetric I M) :
    IsMetricCompatible (leviCivitaConnection g) g := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  intro Y Z x hY hZ _ v
  have hi (y : M) (u w : TangentSpace I y) : inner ℝ u w = g.inner y u w := rfl
  have h := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I
    (M := M)).mvfderiv_inner_eq (FiberBundle.extend E v) hY hZ
  simp only [hi, FiberBundle.extend_apply_self] at h
  exact h

theorem leviCivitaConnection_isTorsionFree (g : SmoothRiemannianMetric I M) :
    IsTorsionFree (leviCivitaConnection g) := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  intro x
  exact congrFun (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I
    (M := M)) x

theorem leviCivitaConnection_isLeviCivita (g : SmoothRiemannianMetric I M) :
    IsLeviCivita (leviCivitaConnection g) g :=
  ⟨leviCivitaConnection_isMetricCompatible g, leviCivitaConnection_isTorsionFree g⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem leviCivitaConnection_inner_eq_koszulScalar
    (g : SmoothRiemannianMetric I M)
    (X Y Z : (p : M) → TangentSpace I p) (x : M)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hZ : MDiffAt (T% Z) x) :
    g.inner x (leviCivitaConnection g Y x (X x)) (Z x) =
      (1 / 2 : ℝ) * koszulScalar g X Y Z x := by
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have hi (y : M) (u w : TangentSpace I y) : inner ℝ u w = g.inner y u w := rfl
  have h := CovariantDerivative.leviCivitaConnection_apply_inner I hX hY hZ
  dsimp only at h
  simp only [hi] at h
  change g.inner x (CovariantDerivative.leviCivitaConnection I M Y x (X x)) (Z x) = _
  rw [h]
  unfold koszulScalar
  rw [VectorField.mlieBracket_swap (V := Y) (W := X),
    VectorField.mlieBracket_swap (V := X) (W := Z),
    VectorField.mlieBracket_swap (V := Z) (W := Y)]
  simp only [Pi.neg_apply, map_neg]
  ring

theorem leviCivitaConnection_inner_eq_koszulScalar_tangent
    (g : SmoothRiemannianMetric I M)
    (X Y : (p : M) → TangentSpace I p) (x : M)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    g.inner x (leviCivitaConnection g Y x (X x)) v =
      (1 / 2 : ℝ) * koszulScalar g X Y (DifferentialGeometry.TensorLieDeriv.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x v)) x := by
  have h := leviCivitaConnection_inner_eq_koszulScalar g X Y (DifferentialGeometry.TensorLieDeriv.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x v)) x
    hX hY (DifferentialGeometry.Geometry.Connection.mdifferentiableAt_tangentConstInChart_self x v)
  simpa only [TensorLieDeriv.tangentConstInChart_self_continuousLinearMapAt] using h

theorem inner_leviCivitaConnection_eq_koszul_of_commuting {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (G : SmoothRiemannianMetric I M) {X Y Z : (x : M) → TangentSpace I x} {x : M}
    (hX : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun y => (⟨y, X y⟩ : TotalSpace E (TangentSpace I))) x)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun y => (⟨y, Y y⟩ : TotalSpace E (TangentSpace I))) x)
    (hZ : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun y => (⟨y, Z y⟩ : TotalSpace E (TangentSpace I))) x)
    (hXY : VectorField.mlieBracket I X Y x = 0) (hYZ : VectorField.mlieBracket I Y Z x = 0)
    (hZX : VectorField.mlieBracket I Z X x = 0) :
    G.inner x ((leviCivitaConnection G Y x) (X x)) (Z x) =
      (1 / 2 : ℝ) * (mvfderiv I (fun y => G.inner y (Y y) (Z y)) x (X x) +
        mvfderiv I (fun y => G.inner y (Z y) (X y)) x (Y x) -
        mvfderiv I (fun y => G.inner y (X y) (Y y)) x (Z x)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := leviCivitaConnection_inner_eq_koszulScalar G X Y Z x hX hY hZ
  rw [h]
  simp only [koszulScalar, hXY, hYZ, hZX, map_zero, sub_zero, add_zero]

end DifferentialGeometry.Geometry.Connection
