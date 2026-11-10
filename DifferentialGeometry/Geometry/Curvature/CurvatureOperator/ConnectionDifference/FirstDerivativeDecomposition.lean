module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ConnectionDifference.DifferentiatedPalatini
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Pointwise
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

attribute [local instance]
  DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.DeTurck

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : IsManifold I (1 + 1) M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞)
    (by decide : ((1 : WithTop ℕ∞) + 1) ≤ ∞)
private local instance :
    ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
  TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := 1)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem nablaRiemannOp_eq_base_add_palatini_add_connectionDifference
    (gBase g₀ : SmoothRiemannianMetric I M) (x : M)
    (D X Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    nablaRiemannOp (I := I) g₀ x (D x) (X x) (Y x) (Z x) =
      nablaRiemannOp (I := I) gBase x (D x) (X x) (Y x) (Z x) +
        covDerivPalatini (I := I) gBase g₀ D X Y Z x +
        (DeTurck.connectionDifference (I := I) g₀ gBase x
            (riemannOp (cov := leviCivitaConnection (I := I) g₀) x (X x) (Y x) (Z x)) (D x) -
          riemannOp (cov := leviCivitaConnection (I := I) g₀) x
            (DeTurck.connectionDifference (I := I) g₀ gBase x (X x) (D x)) (Y x) (Z x) -
          riemannOp (cov := leviCivitaConnection (I := I) g₀) x (X x)
            (DeTurck.connectionDifference (I := I) g₀ gBase x (Y x) (D x)) (Z x) -
          riemannOp (cov := leviCivitaConnection (I := I) g₀) x (X x) (Y x)
            (DeTurck.connectionDifference (I := I) g₀ gBase x (Z x) (D x))) := by
  classical
  let Ds := D
  let Xs := X
  let Ys := Y
  let Zs := Z
  let covB := leviCivitaConnection (I := I) gBase
  let cov₀ := leviCivitaConnection (I := I) g₀
  let A := DeTurck.connectionDifference (I := I) g₀ gBase x
  let R := riemannOp (cov := leviCivitaConnection (I := I) g₀) x
  let C : TangentSpace I x :=
    A (R (X x) (Y x) (Z x)) (D x) - R (A (X x) (D x)) (Y x) (Z x) -
      R (X x) (A (Y x) (D x)) (Z x) - R (X x) (Y x) (A (Z x) (D x))
  let Rsec : Π p : M, TangentSpace I p := fun p =>
    connectionRiemannCurvatureField (I := I) cov₀
      (fun q : M => Xs q) (fun q : M => Ys q) (fun q : M => Zs q) p
  have hcov₀ : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (I := I) (E := E) (M := M) cov₀ (∞ : WithTop ℕ∞) := by
    dsimp only [cov₀]
    exact leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g₀
  have hR : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞) (T% Rsec) :=
    fun p => by
      simpa [Rsec] using
        CovariantDerivative.curvField_contMDiffAt
          (I := I) cov₀ hcov₀ Xs Ys Zs p
  have houter0 := DeTurck.connectionDifference_apply (I := I) g₀ gBase
    ((hR x).mdifferentiableAt (by simp)) (Ds x)
  have hX0 := DeTurck.connectionDifference_apply (I := I) g₀ gBase
    (Xs.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) (Ds x)
  have hY0 := DeTurck.connectionDifference_apply (I := I) g₀ gBase
    (Ys.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) (Ds x)
  have hZ0 := DeTurck.connectionDifference_apply (I := I) g₀ gBase
    (Zs.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) (Ds x)
  have houter :
      cov₀.toFun Rsec x (Ds x) =
        covB.toFun Rsec x (Ds x) +
          DeTurck.connectionDifference (I := I) g₀ gBase x (Rsec x) (Ds x) := by
    have h := (sub_eq_iff_eq_add).mp houter0.symm
    simpa [covB, cov₀, add_comm, LeviCivita_eq_leviCivitaConnection] using h
  have hX :
      covApply cov₀ (fun p => Ds p) (fun p => Xs p) x =
        covApply covB (fun p => Ds p) (fun p => Xs p) x +
          DeTurck.connectionDifference (I := I) g₀ gBase x (Xs x) (Ds x) := by
    have h := (sub_eq_iff_eq_add).mp hX0.symm
    simpa [covApply, covB, cov₀, add_comm, LeviCivita_eq_leviCivitaConnection] using h
  have hY :
      covApply cov₀ (fun p => Ds p) (fun p => Ys p) x =
        covApply covB (fun p => Ds p) (fun p => Ys p) x +
          DeTurck.connectionDifference (I := I) g₀ gBase x (Ys x) (Ds x) := by
    have h := (sub_eq_iff_eq_add).mp hY0.symm
    simpa [covApply, covB, cov₀, add_comm, LeviCivita_eq_leviCivitaConnection] using h
  have hZ :
      covApply cov₀ (fun p => Ds p) (fun p => Zs p) x =
        covApply covB (fun p => Ds p) (fun p => Zs p) x +
          DeTurck.connectionDifference (I := I) g₀ gBase x (Zs x) (Ds x) := by
    have h := (sub_eq_iff_eq_add).mp hZ0.symm
    simpa [covApply, covB, cov₀, add_comm, LeviCivita_eq_leviCivitaConnection] using h
  have houterRaw :
      (leviCivitaConnection (I := I) g₀).toFun
          (fun p : M =>
            connectionRiemannCurvatureField (I := I) (leviCivitaConnection (I := I) g₀)
              (fun q : M => Xs q) (fun q : M => Ys q) (fun q : M => Zs q) p)
          x (Ds x) =
        (leviCivitaConnection (I := I) gBase).toFun
            (fun p : M =>
              connectionRiemannCurvatureField (I := I) (leviCivitaConnection (I := I) g₀)
                (fun q : M => Xs q) (fun q : M => Ys q) (fun q : M => Zs q) p)
            x (Ds x) +
          DeTurck.connectionDifference (I := I) g₀ gBase x
            (connectionRiemannCurvatureField (I := I) (leviCivitaConnection (I := I) g₀)
              (fun q : M => Xs q) (fun q : M => Ys q) (fun q : M => Zs q) x)
            (Ds x) := by
    simpa [covB, cov₀, Rsec] using houter
  have hconn :
      curvCovDerivOpAt (I := I) cov₀ Ds Xs Ys Zs x -
          mixedCurvDeriv (I := I) gBase g₀ Ds Xs Ys Zs x =
        C := by
    let : NormedAddCommGroup
        (TangentSpace I x →L[ℝ] TangentSpace I x) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let : NormedAddCommGroup
        (TangentSpace I x →L[ℝ]
          TangentSpace I x →L[ℝ] TangentSpace I x) :=
      ContinuousLinearMap.toNormedAddCommGroup
    have hDX₀ : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
        (T% (covApply cov₀ (fun p => Ds p) (fun p => Xs p))) :=
      covApply_contMDiff (cov := cov₀) Ds.contMDiff Xs.contMDiff
    have hDY₀ : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
        (T% (covApply cov₀ (fun p => Ds p) (fun p => Ys p))) :=
      covApply_contMDiff (cov := cov₀) Ds.contMDiff Ys.contMDiff
    have hDZ₀ : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
        (T% (covApply cov₀ (fun p => Ds p) (fun p => Zs p))) :=
      covApply_contMDiff (cov := cov₀) Ds.contMDiff Zs.contMDiff
    have hDXB : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
        (T% (covApply covB (fun p => Ds p) (fun p => Xs p))) :=
      covApply_contMDiff (cov := covB) Ds.contMDiff Xs.contMDiff
    have hDYB : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
        (T% (covApply covB (fun p => Ds p) (fun p => Ys p))) :=
      covApply_contMDiff (cov := covB) Ds.contMDiff Ys.contMDiff
    have hDZB : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
        (T% (covApply covB (fun p => Ds p) (fun p => Zs p))) :=
      covApply_contMDiff (cov := covB) Ds.contMDiff Zs.contMDiff
    have hRop_of
        (A' B' C' : (p : M) → TangentSpace I p)
        (hA : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞) (T% A'))
        (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞) (T% B'))
        (hC : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞) (T% C')) :
        connectionRiemannCurvatureField (I := I) cov₀ A' B' C' x =
          riemannOp (cov := cov₀) x (A' x) (B' x) (C' x) := by
      change riemannSec cov₀ A' B' C' x =
        riemannOp (cov := cov₀) x (A' x) (B' x) (C' x)
      exact (riemannOp_apply_smooth (cov := cov₀) hA hB hC).symm
    have hRXYZ := hRop_of (fun p => Xs p) (fun p => Ys p) (fun p => Zs p)
      Xs.contMDiff Ys.contMDiff Zs.contMDiff
    have hRDX₀ := hRop_of
      (fun p => cov₀.toFun (fun q => Xs q) p (Ds p))
      (fun p => Ys p) (fun p => Zs p)
      (by simpa only [covApply] using hDX₀) Ys.contMDiff Zs.contMDiff
    have hRDXB := hRop_of
      (fun p => covB.toFun (fun q => Xs q) p (Ds p))
      (fun p => Ys p) (fun p => Zs p)
      (by simpa only [covApply] using hDXB) Ys.contMDiff Zs.contMDiff
    have hRDY₀ := hRop_of
      (fun p => Xs p) (fun p => cov₀.toFun (fun q => Ys q) p (Ds p))
      (fun p => Zs p) Xs.contMDiff
      (by simpa only [covApply] using hDY₀) Zs.contMDiff
    have hRDYB := hRop_of
      (fun p => Xs p) (fun p => covB.toFun (fun q => Ys q) p (Ds p))
      (fun p => Zs p) Xs.contMDiff
      (by simpa only [covApply] using hDYB) Zs.contMDiff
    have hRDZ₀ := hRop_of
      (fun p => Xs p) (fun p => Ys p)
      (fun p => cov₀.toFun (fun q => Zs q) p (Ds p))
      Xs.contMDiff Ys.contMDiff (by simpa only [covApply] using hDZ₀)
    have hRDZB := hRop_of
      (fun p => Xs p) (fun p => Ys p)
      (fun p => covB.toFun (fun q => Zs q) p (Ds p))
      Xs.contMDiff Ys.contMDiff (by simpa only [covApply] using hDZB)
    have hXRaw :
        cov₀.toFun (fun p => Xs p) x (Ds x) =
          covB.toFun (fun p => Xs p) x (Ds x) +
            DeTurck.connectionDifference (I := I) g₀ gBase x (Xs x) (Ds x) := by
      simpa only [covApply] using hX
    have hYRaw :
        cov₀.toFun (fun p => Ys p) x (Ds x) =
          covB.toFun (fun p => Ys p) x (Ds x) +
            DeTurck.connectionDifference (I := I) g₀ gBase x (Ys x) (Ds x) := by
      simpa only [covApply] using hY
    have hZRaw :
        cov₀.toFun (fun p => Zs p) x (Ds x) =
          covB.toFun (fun p => Zs p) x (Ds x) +
            DeTurck.connectionDifference (I := I) g₀ gBase x (Zs x) (Ds x) := by
      simpa only [covApply] using hZ
    unfold curvCovDerivOpAt mixedCurvDeriv
    simp only [cov₀]
    rw [houterRaw, hRXYZ, hRDX₀, hRDXB, hRDY₀, hRDYB, hRDZ₀, hRDZB]
    rw [hXRaw, hYRaw, hZRaw]
    simp only [map_add, add_apply]
    simp only [Ds, Xs, Ys, Zs, cov₀, C, A, R]
    abel
  have hpal := mixed_sub_eq_pal (I := I) gBase g₀ Ds Xs Ys Zs x
  have h₀ := nablaRiemannOp_eq (I := I) g₀ Ds Xs Ys Zs x
  have hB := nablaRiemannOp_eq (I := I) gBase Ds Xs Ys Zs x
  have hB' :
      curvCovDerivOpAt (I := I) covB Ds Xs Ys Zs x =
        nablaRiemannOp (I := I) gBase x (Ds x) (Xs x) (Ys x) (Zs x) := by
    dsimp only [covB]
    exact hB.symm
  simpa [Ds, Xs, Ys, Zs, covB, cov₀, C, A, R] using
    calc
      nablaRiemannOp (I := I) g₀ x (Ds x) (Xs x) (Ys x) (Zs x) =
          curvCovDerivOpAt (I := I) cov₀ Ds Xs Ys Zs x := by
            dsimp only [cov₀]
            exact h₀
      _ = (curvCovDerivOpAt (I := I) cov₀ Ds Xs Ys Zs x -
            mixedCurvDeriv (I := I) gBase g₀ Ds Xs Ys Zs x) +
          (mixedCurvDeriv (I := I) gBase g₀ Ds Xs Ys Zs x -
            curvCovDerivOpAt (I := I) covB Ds Xs Ys Zs x) +
          curvCovDerivOpAt (I := I) covB Ds Xs Ys Zs x := by abel
      _ = nablaRiemannOp (I := I) gBase x (Ds x) (Xs x) (Ys x) (Zs x) +
          covDerivPalatini (I := I) gBase g₀ Ds Xs Ys Zs x +
          C := by
            rw [hconn, hpal, hB']
            abel

end Curvature
end Geometry
end DifferentialGeometry
