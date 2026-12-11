module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import DifferentialGeometry.Geometry.Metric.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

abbrev RawTangentField :=
  (x : M) -> TangentSpace I x

abbrev RawTwoTensorField :=
  (x : M) -> TangentSpace I x -> TangentSpace I x -> Real

abbrev RawFourTensorField :=
  (x : M) -> TangentSpace I x -> TangentSpace I x -> TangentSpace I x ->
    TangentSpace I x -> Real

abbrev InverseMetricComponents (M : Type*) (Idx : Type*) :=
  M -> Idx -> Idx -> Real

def connectionRiemannCurvatureField
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X Y Z : RawTangentField (I := I) (M := M)) :
    RawTangentField (I := I) (M := M) :=
  fun x =>
    (cov (fun y => (cov Z y) (Y y)) x) (X x) -
      (cov (fun y => (cov Z y) (X y)) x) (Y x) -
        (cov Z x) (VectorField.mlieBracket I X Y x)

theorem connectionRiemannCurvatureField_swap
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X Y Z : RawTangentField (I := I) (M := M)) (x : M) :
    connectionRiemannCurvatureField (I := I) cov Y X Z x =
      -connectionRiemannCurvatureField (I := I) cov X Y Z x := by
  unfold connectionRiemannCurvatureField
  rw [VectorField.mlieBracket_swap_apply (I := I) (V := Y) (W := X) (x := x)]
  simp [map_neg, sub_eq_add_neg]
  abel

theorem connectionRiemannCurvatureField_congr
    (D C : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hD : CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    (hDC : ∀ (σ : (y : M) → TangentSpace I y) (y : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) y → D σ y = C σ y)
    {X Y Z : RawTangentField (I := I) (M := M)} {x : M}
    (hX : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% X) x)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% Y) x)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z)) :
    connectionRiemannCurvatureField D X Y Z x =
      connectionRiemannCurvatureField C X Y Z x := by
  have hDZ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y => (⟨y, D Z y⟩ : TotalSpace (E →L[ℝ] E)
        (fun y => TangentSpace I y →L[ℝ] TangentSpace I y))) := by
    rw [← contMDiffOn_univ]
    exact hD.contMDiff.contMDiff (by simpa using hZ.contMDiffOn)
  have hDZ_at := (hDZ x).mdifferentiableAt (by simp)
  have hDX := hDZ_at.clm_bundle_apply hX
  have hDY := hDZ_at.clm_bundle_apply hY
  have hinnerX : (fun y => D Z y (X y)) = (fun y => C Z y (X y)) := by
    funext y
    rw [hDC Z y ((hZ y).mdifferentiableAt (by simp))]
  have hinnerY : (fun y => D Z y (Y y)) = (fun y => C Z y (Y y)) := by
    funext y
    rw [hDC Z y ((hZ y).mdifferentiableAt (by simp))]
  unfold connectionRiemannCurvatureField
  rw [hDC _ x hDY, hDC _ x hDX,
    hDC Z x ((hZ x).mdifferentiableAt (by simp)), hinnerX, hinnerY]

section MetricTrace

variable {Idx : Type*} [Fintype Idx]

def InverseMetricComponentsInFrame [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    (gInv : InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) : Prop :=
  forall x i j,
    (∑ k : Idx, gInv x i k * g.inner x (frame k x) (frame j x)) =
        (if i = j then 1 else 0) ∧
      (∑ k : Idx, g.inner x (frame i x) (frame k x) * gInv x k j) =
        (if i = j then 1 else 0)

theorem invComp_symm [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    (gInv : InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hinv : InverseMetricComponentsInFrame (I := I) g gInv frame) :
    forall x i j, gInv x i j = gInv x j i := by
  classical
  intro x i j
  let A : Matrix Idx Idx Real := fun i j => gInv x i j
  let G : Matrix Idx Idx Real := fun i j => g.inner x (frame i x) (frame j x)
  have hAG : A * G = 1 := by
    ext a b
    simpa [A, G, Matrix.mul_apply] using! (hinv x a b).1
  have hGA : G * A = 1 := by
    ext a b
    simpa [A, G, Matrix.mul_apply] using! (hinv x a b).2
  have hGt : Matrix.transpose G = G := by
    ext a b
    simpa [G] using! g.symm x (frame b x) (frame a x)
  have hAtG : Matrix.transpose A * G = 1 := by
    calc
      Matrix.transpose A * G = Matrix.transpose A * Matrix.transpose G := by rw [hGt]
      _ = Matrix.transpose (G * A) := by rw [Matrix.transpose_mul]
      _ = 1 := by rw [hGA]; simp
  have hAt : Matrix.transpose A = A := by
    calc
      Matrix.transpose A = Matrix.transpose A * 1 := by simp
      _ = Matrix.transpose A * (G * A) := by rw [hGA]
      _ = (Matrix.transpose A * G) * A := by rw [← Matrix.mul_assoc]
      _ = 1 * A := by rw [hAtG]
      _ = A := by simp
  have hentry := congrArg (fun B : Matrix Idx Idx Real => B j i) hAt
  simpa [A] using! hentry

def ricciFromRiemann04TraceInFrame
    (Riemann04 : RawFourTensorField (I := I) (M := M))
    (gInv : InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) :
    RawTwoTensorField (I := I) (M := M) :=
  fun x X Y =>
    ∑ k : Idx, ∑ l : Idx, gInv x k l * Riemann04 x (frame k x) X Y (frame l x)

omit [IsManifold I ∞ M] in
@[simp]
theorem ricciFromRiemann04TraceInFrame_apply
    (Riemann04 : RawFourTensorField (I := I) (M := M))
    (gInv : InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (x : M) (X Y : TangentSpace I x) :
    ricciFromRiemann04TraceInFrame (I := I) Riemann04 gInv frame x X Y =
      ∑ k : Idx, ∑ l : Idx,
        gInv x k l * Riemann04 x (frame k x) X Y (frame l x) :=
  rfl

def scalarFromRicciTraceInFrame
    (Ric : RawTwoTensorField (I := I) (M := M))
    (gInv : InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) : M -> Real :=
  fun x => ∑ i : Idx, ∑ j : Idx, gInv x i j * Ric x (frame i x) (frame j x)

omit [IsManifold I ∞ M] in
@[simp]
theorem scalarFromRicciTraceInFrame_apply
    (Ric : RawTwoTensorField (I := I) (M := M))
    (gInv : InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) (x : M) :
    scalarFromRicciTraceInFrame (I := I) Ric gInv frame x =
      ∑ i : Idx, ∑ j : Idx, gInv x i j * Ric x (frame i x) (frame j x) :=
  rfl

end MetricTrace

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature.Riemann

abbrev InverseMetricComponents :=
  DifferentialGeometry.Geometry.Curvature.InverseMetricComponents

end DifferentialGeometry.Geometry.Curvature.Riemann
