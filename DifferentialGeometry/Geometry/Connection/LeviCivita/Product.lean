module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.AlongCurve
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Product
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

@[expose] public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

open Riemannian.Geodesic

variable {E H M F K N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

omit [T2Space M] in
private theorem leviCivitaConnection_scaleMetric_eq
    (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) :
    leviCivitaConnection (scaleMetric c hc g) = leviCivitaConnection g := by
  ext Y x v
  by_cases hY : MDiffAt (T% Y) x
  · exact lcConn_scaleMetric_apply (I := I) c hc g Y x hY v
  · simp [leviCivitaConnection, CovariantDerivative.leviCivitaConnection,
      CovariantDerivative.leviCivitaAux, hY]

theorem leviCivita_prod_scale_left_eq
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {c : ℝ} (hc : 0 < c) :
    leviCivitaConnection ((scaleMetric c hc g).prod h) =
      leviCivitaConnection (g.prod h) := by
  ext σ x v
  by_cases hσ : MDiffAt (T% σ) x
  · let e := trivializationAt (E × F) (TangentSpace (I.prod J)) x
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt (E × F)
      (TangentSpace (I.prod J)) x
    have hleft := CovariantDerivative.covariant_derivative_coord
      (leviCivitaConnection ((scaleMetric c hc g).prod h)) e hx hσ v
    have hright := CovariantDerivative.covariant_derivative_coord
      (leviCivitaConnection (g.prod h)) e hx hσ v
    have hform :
        (leviCivitaConnection ((scaleMetric c hc g).prod h)).connectionForm e x =
          (leviCivitaConnection (g.prod h)).connectionForm e x := by
      dsimp only [e]
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      let v' : E × F := v
      change (((leviCivitaConnection ((scaleMetric c hc g).prod h)).connectionForm
        (trivializationAt (E × F) (TangentSpace (I.prod J)) x) x) v') w =
        (((leviCivitaConnection (g.prod h)).connectionForm
          (trivializationAt (E × F) (TangentSpace (I.prod J)) x) x) v') w
      rw [connectionForm_leviCivita_prod, connectionForm_leviCivita_prod,
        leviCivitaConnection_scaleMetric_eq (I := I) g hc]
    rw [hform] at hleft
    have h := congrArg (fun z : E × F => e.symmL ℝ x z) (hleft.trans hright.symm)
    simpa only [e.symmL_continuousLinearMapAt (R := ℝ) hx] using h
  · simp [leviCivitaConnection, CovariantDerivative.leviCivitaConnection,
      CovariantDerivative.leviCivitaAux, hσ]

theorem chartChristoffelContraction_prod_scale_left
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {c : ℝ} (hc : 0 < c) (p q : M × N)
    (hq : q ∈ chartLeviCivitaGoodSet (I := I.prod J) p)
    (u w : E × F) :
    chartChristoffelContraction ((scaleMetric c hc g).prod h) p u w
        (extChartAt (I.prod J) p q) =
      chartChristoffelContraction (g.prod h) p u w
        (extChartAt (I.prod J) p q) := by
  let e := trivializationAt (E × F) (TangentSpace (I.prod J)) p
  let X := e.symmL ℝ q u
  have hX : trivToE (I := I.prod J) p q X = u := by
    dsimp only [X, trivToE, e]
    exact e.continuousLinearMapAt_symmL
      (chartLeviCivitaGoodSet_mem_baseSet hq) u
  have hconn := congrArg
    (fun cov => cov.connectionForm e q)
    (leviCivita_prod_scale_left_eq (I := I) (J := J) (g := g) (h := h) hc)
  have hleft := connectionForm_leviCivita_apply
    ((scaleMetric c hc g).prod h) p hq X w
  have hright := connectionForm_leviCivita_apply (g.prod h) p hq X w
  have hconn' : (((leviCivitaConnection ((scaleMetric c hc g).prod h)).connectionForm
        e q X) w) =
      (((leviCivitaConnection (g.prod h)).connectionForm e q X) w) :=
    congrArg (fun L : E × F →L[ℝ] E × F => L w) (DFunLike.congr_fun hconn X)
  rw [hX] at hleft hright
  rw [hconn'] at hleft
  exact hleft.symm.trans hright

end DifferentialGeometry.Geometry.Connection
