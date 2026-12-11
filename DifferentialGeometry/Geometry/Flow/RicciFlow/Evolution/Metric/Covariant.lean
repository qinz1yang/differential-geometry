module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.Components
public import DifferentialGeometry.Geometry.Bundle.Frame

@[expose] public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle
open DifferentialGeometry.Geometry.Coordinates.Connection
open scoped _root_.Manifold ContDiff BigOperators _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section Components

variable {Idx : Type*} [Fintype Idx]
variable {u : Set M}

def inverseMetricCovDerivCompInFrame
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (t : Real) (x : M) (d k l : Idx) : Real :=
  mvfderiv (I := I) (fun y : M => gInv t y k l) x (frame d x) +
    (∑ a : Idx,
      christoffelSymbolInFrame cov frame hframe x d a k * gInv t x a l) +
    (∑ a : Idx,
      christoffelSymbolInFrame cov frame hframe x d a l * gInv t x k a)

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem metricCompInFrame_mvfderiv_eq_christoffel
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (t : Real)
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (hg : g = S.metric t)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u)
    (d a b : Idx) :
    mvfderiv (I := I)
        (fun y : M => metricCompInFrame (I := I) S frame t y a b)
        x (frame d x) =
      (∑ p : Idx,
        christoffelSymbolInFrame cov frame hframe x d a p *
          metricCompInFrame (I := I) S frame t x p b) +
      (∑ p : Idx,
        christoffelSymbolInFrame cov frame hframe x d b p *
          metricCompInFrame (I := I) S frame t x a p) := by
  classical
  subst hg
  have ha := _root_.mdiffAt_of_isLocalFrameOn (I := I) frame hframe hu hx a
  have hb := _root_.mdiffAt_of_isLocalFrameOn (I := I) frame hframe hu hx b
  have hmetric :=
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner
      (I := I) hmc (frame d x) ha hb
  have hmetric' :
      mvfderiv (I := I)
          (fun y : M => metricCompInFrame (I := I) S frame t y a b)
          x (frame d x) =
        (S.metric t).inner x
          ((cov (frame a) x) (frame d x)) (frame b x) +
        (S.metric t).inner x (frame a x)
          ((cov (frame b) x) (frame d x)) := by
    simpa only [metricCompInFrame] using hmetric
  rw [hmetric']
  rw [covariantDerivative_eq_sum_christoffel (I := I) cov frame hframe hx d a]
  rw [covariantDerivative_eq_sum_christoffel (I := I) cov frame hframe hx d b]
  simp [metricCompInFrame, map_sum]

omit [SigmaCompactSpace M] in
theorem inverseMetric_derivative_row_eq
    [DecidableEq Idx]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    {u : Set M}
    (hdt : InvMetricDerivLocal (D := D) gInv gInvDt u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hunique : forall t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
      UniqueDiffWithinAt Real D.carrier (t : Real))
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x : M) (hx : x ∈ u) (i j : Idx) :
    (∑ a : Idx,
        (gInvDt (t : Real) x i a *
          metricCompInFrame (I := I) S frame (t : Real) x a j +
        gInv (t : Real) x i a *
          ((-2 : Real) * ricciCompInFrame (I := I) S frame (t : Real) x a j))) =
      0 := by
  let lhs : Real -> Real :=
    fun s => ∑ a : Idx,
      gInv s x i a * metricCompInFrame (I := I) S frame s x a j
  have hlhs :
      HasDerivWithinAt lhs
        (∑ a : Idx,
          (gInvDt (t : Real) x i a *
            metricCompInFrame (I := I) S frame (t : Real) x a j +
          gInv (t : Real) x i a *
            ((-2 : Real) * ricciCompInFrame (I := I) S frame (t : Real) x a j)))
        D.carrier
        (t : Real) := by
    dsimp [lhs]
    simpa [Finset.sum_apply] using
      (HasDerivWithinAt.fun_sum
        (u := (Finset.univ : Finset Idx))
        (A := fun a s =>
          gInv s x i a * metricCompInFrame (I := I) S frame s x a j)
        (A' := fun a =>
          (gInvDt (t : Real) x i a *
            metricCompInFrame (I := I) S frame (t : Real) x a j +
          gInv (t : Real) x i a *
            ((-2 : Real) * ricciCompInFrame (I := I) S frame (t : Real) x a j)))
        (s := D.carrier) (x := (t : Real))
        (fun a _ha =>
          by
            exact (hdt t x hx i a).mul
              (metricCompInFrame_hasDerivWithinAt (I := I) S hS frame t x a j)))
  have hconst :
      HasDerivWithinAt lhs 0 D.carrier (t : Real) := by
    dsimp [lhs]
    exact
      (hasDerivWithinAt_const
        (x := (t : Real)) (s := D.carrier)
        (c := (if i = j then 1 else 0 : Real))).congr
        (fun s _hs => by
          exact (hinv s x hx i j).1)
        (by
          exact (hinv (t : Real) x hx i j).1)
  have h1 := hlhs.derivWithin (hunique t)
  have h0 := hconst.derivWithin (hunique t)
  exact h1.symm.trans h0

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem invCovZeroLocal
    [DecidableEq Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (t : Real)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      cov (S.metric t))
    (hu : IsOpen u) {x : M} (hx : x ∈ u)
    (hginv_mdiff : ∀ a b : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => gInv t y a b) x)
    (hmetric_mdiff : ∀ a b : Idx,
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => metricCompInFrame (I := I) S frame t y a b) x)
    (d k l : Idx) :
    inverseMetricCovDerivCompInFrame (I := I) gInv cov frame hframe t x d k l = 0 := by
  classical
  let G : Idx -> Idx -> Real := fun a b =>
    metricCompInFrame (I := I) S frame t x a b
  let U : Idx -> Idx -> Real := fun a b => gInv t x a b
  let DG : Idx -> Idx -> Real := fun a b =>
    mvfderiv (I := I)
      (fun y : M => metricCompInFrame (I := I) S frame t y a b)
      x (frame d x)
  let DU : Idx -> Idx -> Real := fun a b =>
    mvfderiv (I := I) (fun y : M => gInv t y a b) x (frame d x)
  let Γ : Idx -> Idx -> Real := fun a b =>
    christoffelSymbolInFrame cov frame hframe x d a b
  have hinvAt :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis
        (I := I) (M := M) (S.metric t) x
        (hframe.toBasisAt hx) (fun a b : Idx => gInv t x a b) := by
    intro a b
    constructor
    · simpa [metricCompInFrame, IsLocalFrameOn.toBasisAt_coe] using
        (hinv t x hx a b).1
    · simpa [metricCompInFrame, IsLocalFrameOn.toBasisAt_coe] using
        (hinv t x hx a b).2
  have hsymm : ∀ a b : Idx, U a b = U b a := by
    intro a b
    simpa [U] using
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis.symmetric (I := I) (M := M) (S.metric t)
        x (hframe.toBasisAt hx) (fun a b : Idx => gInv t x a b) hinvAt a b
  have hDG : ∀ a b : Idx,
      DG a b =
        (∑ p : Idx, Γ a p * G p b) +
          (∑ p : Idx, Γ b p * G a p) := by
    intro a b
    simpa [DG, G, Γ] using
      metricCompInFrame_mvfderiv_eq_christoffel
        (I := I) S cov t (S.metric t) hmc rfl frame hframe hu hx d a b
  have hrow : ∀ m : Idx,
      (∑ a : Idx, (DU k a * G a m + U k a * DG a m)) = 0 := by
    intro m
    let F : Idx -> M -> Real := fun a y =>
      gInv t y k a * metricCompInFrame (I := I) S frame t y a m
    have hF_mdiff : ∀ a ∈ (Finset.univ : Finset Idx),
        MDifferentiableAt I 𝓘(Real, Real) (F a) x := by
      intro a _ha
      exact (hginv_mdiff k a).mul (hmetric_mdiff a m)
    have hsum :
        mvfderiv (I := I) ((Finset.univ : Finset Idx).sum F) x (frame d x) =
          ∑ a : Idx, mvfderiv (I := I) (F a) x (frame d x) := by
      simpa using DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.mvfderiv_finset_sum_real
        (I := I) (t := (Finset.univ : Finset Idx)) F (frame d x) hF_mdiff
    have hprod : ∀ a : Idx,
        mvfderiv (I := I) (F a) x (frame d x) =
          gInv t x k a * DG a m + DU k a * G a m := by
      intro a
      simpa [F, DG, DU, G, mul_comm, mul_left_comm, mul_assoc] using
        DifferentialGeometry.Geometry.Operator.mvfderiv_mul (I := I) (x := x) (frame d x)
          (hginv_mdiff k a) (hmetric_mdiff a m)
    have hconst :
        (fun y : M => ∑ a : Idx,
          gInv t y k a * metricCompInFrame (I := I) S frame t y a m) =ᶠ[nhds x]
        (fun _ : M => if k = m then 1 else 0) := by
      filter_upwards [hu.mem_nhds hx] with y hy
      exact (hinv t y hy k m).1
    have hzero_raw :
        mvfderiv (I := I)
          (fun y : M => ∑ a : Idx,
            gInv t y k a * metricCompInFrame (I := I) S frame t y a m)
          x (frame d x) = 0 := by
      have hderiv :=
        DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.deriv_congr_nhds (I := I) (x := x)
          (v := frame d x) hconst
      calc
        _ = mvfderiv (I := I) (fun _ : M => if k = m then 1 else 0)
            x (frame d x) := hderiv
        _ = 0 := by rw [mvfderiv_const]; rfl
    have hF_eq :
        ((Finset.univ : Finset Idx).sum F) =
          (fun y : M => ∑ a : Idx,
            gInv t y k a * metricCompInFrame (I := I) S frame t y a m) := by
      funext y
      simp [F]
    have hzero :
        mvfderiv (I := I) ((Finset.univ : Finset Idx).sum F) x (frame d x) = 0 := by
      rw [hF_eq]
      exact hzero_raw
    calc
      (∑ a : Idx, (DU k a * G a m + U k a * DG a m))
          = ∑ a : Idx, (gInv t x k a * DG a m + DU k a * G a m) := by
              simp [U, add_comm]
      _ = ∑ a : Idx, mvfderiv (I := I) (F a) x (frame d x) := by
              refine Finset.sum_congr rfl fun a _ha => ?_
              rw [hprod a]
      _ = mvfderiv (I := I) ((Finset.univ : Finset Idx).sum F) x (frame d x) := hsum.symm
      _ = 0 := hzero
  have hsolve := DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetric_derivative_solve
    (metric := G)
    (ric := fun a b : Idx => (-1 / 2 : Real) * DG a b)
    (gInv := U)
    (gInvDt := DU)
    k
    (by
      intro m
      calc
        (∑ a : Idx,
            (DU k a * G a m +
              U k a * ((-2 : Real) * ((-1 / 2 : Real) * DG a m)))) =
            ∑ a : Idx, (DU k a * G a m + U k a * DG a m) := by
              refine Finset.sum_congr rfl fun a _ha => ?_
              ring
        _ = 0 := hrow m)
    (by
      intro a b
      simpa [G, U] using (hinv t x hx a b).1)
    (by
      intro a b
      simpa [G, U] using (hinv t x hx a b).2)
    (by
      intro a b
      simpa [G, metricCompInFrame] using
        (S.metric t).symm x (frame a x) (frame b x))
    l
  have hUG_left : ∀ p : Idx,
      (∑ a : Idx, U k a * G a p) = (if k = p then 1 else 0) := by
    intro p
    simpa [U, G] using (hinv t x hx k p).1
  have hUG_right_sym : ∀ p : Idx,
      (∑ b : Idx, U l b * G p b) = (if p = l then 1 else 0) := by
    intro p
    calc
      (∑ b : Idx, U l b * G p b)
          = ∑ b : Idx, G p b * U b l := by
              refine Finset.sum_congr rfl fun b _hb => ?_
              rw [hsymm l b]
              ring
      _ = (if p = l then 1 else 0) := by
              simpa [U, G] using (hinv t x hx p l).2
  have hterm1 :
      (∑ a : Idx, ∑ b : Idx,
        U k a * U l b * (∑ p : Idx, Γ a p * G p b)) =
        ∑ a : Idx, Γ a l * U k a := by
    calc
      (∑ a : Idx, ∑ b : Idx,
        U k a * U l b * (∑ p : Idx, Γ a p * G p b))
          =
        ∑ a : Idx, ∑ p : Idx, U k a * Γ a p *
          (∑ b : Idx, U l b * G p b) := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            calc
              (∑ b : Idx, U k a * U l b *
                (∑ p : Idx, Γ a p * G p b))
                  =
                ∑ b : Idx, ∑ p : Idx,
                  U k a * U l b * (Γ a p * G p b) := by
                    refine Finset.sum_congr rfl fun b _hb => ?_
                    rw [Finset.mul_sum]
              _ = ∑ p : Idx, ∑ b : Idx,
                  U k a * U l b * (Γ a p * G p b) := by
                    rw [Finset.sum_comm]
              _ = ∑ p : Idx, U k a * Γ a p *
                  (∑ b : Idx, U l b * G p b) := by
                    refine Finset.sum_congr rfl fun p _hp => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun b _hb => ?_
                    ring
      _ = ∑ a : Idx, ∑ p : Idx,
          U k a * Γ a p * (if p = l then 1 else 0) := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            refine Finset.sum_congr rfl fun p _hp => ?_
            rw [hUG_right_sym p]
      _ = ∑ a : Idx, U k a * Γ a l := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            simp
      _ = ∑ a : Idx, Γ a l * U k a := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            ring
  have hterm2 :
      (∑ a : Idx, ∑ b : Idx,
        U k a * U l b * (∑ p : Idx, Γ b p * G a p)) =
        ∑ a : Idx, Γ a k * U a l := by
    calc
      (∑ a : Idx, ∑ b : Idx,
        U k a * U l b * (∑ p : Idx, Γ b p * G a p))
          =
        ∑ b : Idx, ∑ p : Idx, U l b * Γ b p *
          (∑ a : Idx, U k a * G a p) := by
            calc
              (∑ a : Idx, ∑ b : Idx,
                U k a * U l b * (∑ p : Idx, Γ b p * G a p))
                  =
                ∑ b : Idx, ∑ a : Idx,
                  U k a * U l b * (∑ p : Idx, Γ b p * G a p) := by
                    rw [Finset.sum_comm]
              _ = ∑ b : Idx, ∑ p : Idx, U l b * Γ b p *
                  (∑ a : Idx, U k a * G a p) := by
                    refine Finset.sum_congr rfl fun b _hb => ?_
                    calc
                      (∑ a : Idx, U k a * U l b *
                        (∑ p : Idx, Γ b p * G a p))
                          =
                        ∑ a : Idx, ∑ p : Idx,
                          U k a * U l b * (Γ b p * G a p) := by
                            refine Finset.sum_congr rfl fun a _ha => ?_
                            rw [Finset.mul_sum]
                      _ = ∑ p : Idx, ∑ a : Idx,
                          U k a * U l b * (Γ b p * G a p) := by
                            rw [Finset.sum_comm]
                      _ = ∑ p : Idx, U l b * Γ b p *
                          (∑ a : Idx, U k a * G a p) := by
                            refine Finset.sum_congr rfl fun p _hp => ?_
                            rw [Finset.mul_sum]
                            refine Finset.sum_congr rfl fun a _ha => ?_
                            ring
      _ = ∑ b : Idx, ∑ p : Idx,
          U l b * Γ b p * (if k = p then 1 else 0) := by
            refine Finset.sum_congr rfl fun b _hb => ?_
            refine Finset.sum_congr rfl fun p _hp => ?_
            rw [hUG_left p]
      _ = ∑ b : Idx, U l b * Γ b k := by
            refine Finset.sum_congr rfl fun b _hb => ?_
            simp
      _ = ∑ a : Idx, Γ a k * U a l := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            rw [hsymm l a]
            ring
  have htrace :
      (∑ a : Idx, ∑ b : Idx, U k a * U l b * DG a b) =
        (∑ a : Idx, Γ a l * U k a) + (∑ a : Idx, Γ a k * U a l) := by
    calc
      (∑ a : Idx, ∑ b : Idx, U k a * U l b * DG a b)
          =
        ∑ a : Idx, ∑ b : Idx,
          U k a * U l b *
            ((∑ p : Idx, Γ a p * G p b) +
              (∑ p : Idx, Γ b p * G a p)) := by
            refine Finset.sum_congr rfl fun a _ha => ?_
            refine Finset.sum_congr rfl fun b _hb => ?_
            rw [hDG a b]
      _ =
        (∑ a : Idx, ∑ b : Idx,
          U k a * U l b * (∑ p : Idx, Γ a p * G p b)) +
        (∑ a : Idx, ∑ b : Idx,
          U k a * U l b * (∑ p : Idx, Γ b p * G a p)) := by
            simp [mul_add, Finset.sum_add_distrib]
      _ = (∑ a : Idx, Γ a l * U k a) +
          (∑ a : Idx, Γ a k * U a l) := by
            rw [hterm1, hterm2]
  have hDU :
      DU k l =
        - ((∑ a : Idx, Γ a l * U k a) + (∑ a : Idx, Γ a k * U a l)) := by
    calc
      DU k l =
          2 * (∑ a : Idx, ∑ b : Idx,
            U k a * U l b * ((-1 / 2 : Real) * DG a b)) := hsolve
      _ = - (∑ a : Idx, ∑ b : Idx, U k a * U l b * DG a b) := by
            calc
              2 * (∑ a : Idx, ∑ b : Idx,
                U k a * U l b * ((-1 / 2 : Real) * DG a b))
                  =
                ∑ a : Idx, ∑ b : Idx,
                  2 * (U k a * U l b * ((-1 / 2 : Real) * DG a b)) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun a _ha => ?_
                    rw [Finset.mul_sum]
              _ = ∑ a : Idx, ∑ b : Idx,
                  -(U k a * U l b * DG a b) := by
                    refine Finset.sum_congr rfl fun a _ha => ?_
                    refine Finset.sum_congr rfl fun b _hb => ?_
                    ring
              _ = - (∑ a : Idx, ∑ b : Idx, U k a * U l b * DG a b) := by
                    rw [← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun a _ha => ?_
                    rw [← Finset.sum_neg_distrib]
      _ = - ((∑ a : Idx, Γ a l * U k a) +
          (∑ a : Idx, Γ a k * U a l)) := by
            rw [htrace]
  unfold inverseMetricCovDerivCompInFrame
  change DU k l + (∑ a : Idx, Γ a k * U a l) +
      (∑ a : Idx, Γ a l * U k a) = 0
  rw [hDU]
  ring

end Components

end DifferentialGeometry.RicciFlow
