import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.L2.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Family.Basic
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.CanonicalConnection
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Christoffel
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Connection.TensorNabla.Differentiability.Tensor
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.MetricConnectionDifference
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
import DifferentialGeometry.Geometry.Curvature.Components.LocalFrame
import DifferentialGeometry.Geometry.Curvature.Components.RicciIdentity
import DifferentialGeometry.Geometry.Curvature.MetricPairing
import DifferentialGeometry.Geometry.Curvature.Riemann.Ricci
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Connection.Difference
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Connection.TimeDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Curvature.TimeDerivative
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.IndexRaising
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricDifference
import DifferentialGeometry.Geometry.Operator.Hessian.TraceFormula
import DifferentialGeometry.Analysis.Calculus.Derivative.Product
import DifferentialGeometry.Geometry.Metric.Family.DualityDerivative

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.TensorMetric (raiseAt raiseAt_eq raiseAt_lower sharpFlat)

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

section Raise

variable {Idx : Type*} [Fintype Idx] {x : M}

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private theorem metField0 (g : SmoothRiemannianMetric I M) (x : M)
    (u Z : TangentSpace I x) :
    metricTensorField (I := I) g x (fun i : Fin 2 => if i = 0 then u else Z) =
      g.inner x u Z := by
  rw [metricTensorField_apply]; simp

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private theorem inner_expand (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x)) (W Z : TangentSpace I x) :
    g.inner x W Z = ∑ p : Idx, basis.repr W p * g.inner x (basis p) Z := by
  classical
  rw [← metField0 (I := I) g x W Z,
    tensor02_expand (I := I) (metricTensorField (I := I) g x) basis W Z]
  exact Finset.sum_congr rfl fun p _ => by rw [metField0]

private theorem mulVanish_deriv {f A : Real -> Real} {A' : Real} {s : Set Real} {t : Real}
    (hf : ContinuousWithinAt f s t) (hA : HasDerivWithinAt A A' s t) (hA0 : A t = 0) :
    HasDerivWithinAt (fun r : Real => f r * A r) (f t * A') s t :=
  DifferentialGeometry.hasDerivWithinAt_mul_of_eq_zero hf hA hA0

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem vecCurve_deriv
    (g : Real -> SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (V : Real -> TangentSpace I x) (a : Idx -> Real)
    (Ric : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    {s : Set Real} {t : Real}
    (hcont : ContinuousWithinAt V s t)
    (hPDE : ∀ X Y : TangentSpace I x,
      HasDerivWithinAt (fun r : Real => (g r).inner x X Y)
        ((-2 : Real) * Ric (fun i : Fin 2 => if i = 0 then X else Y)) s t)
    (hlow : ∀ l : Idx,
      HasDerivWithinAt (fun r : Real => (g r).inner x (V r) (basis l)) (a l) s t) :
    HasDerivWithinAt V
      (raiseAt (I := I) (g t) x basis
        (fun l : Idx => a l +
          2 * Ric (fun i : Fin 2 => if i = 0 then V t else basis l))) s t := by
  classical
  let _ := hcont
  let h : TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real :=
    (-2 : Real) • DifferentialGeometry.PDE.RicciFlow.tensor0SCurryTwo Ric
  have hPDE' : ∀ X Y : TangentSpace I x,
      HasDerivWithinAt (fun r : Real => (g r).inner x X Y) (h X Y) s t := by
    intro X Y
    have hh : h X Y =
        (-2 : Real) * Ric (fun i : Fin 2 => if i = 0 then X else Y) := by
      simp only [h, smul_apply, smul_eq_mul,
        DifferentialGeometry.PDE.RicciFlow.tensor0SCurryTwo_apply]
    rw [hh]
    exact hPDE X Y
  have hgen := DifferentialGeometry.PDE.RicciFlow.hasDerivWithinAt_of_inner_basis_hasDerivWithinAt
    (I := I) g basis V a h hPDE' hlow
  have hfun : (fun l : Idx => a l - h (V t) (basis l)) =
      (fun l : Idx => a l +
        2 * Ric (fun i : Fin 2 => if i = 0 then V t else basis l)) := by
    funext l
    have hh : h (V t) (basis l) =
        (-2 : Real) * Ric (fun i : Fin 2 => if i = 0 then V t else basis l) := by
      simp only [h, smul_apply, smul_eq_mul,
        DifferentialGeometry.PDE.RicciFlow.tensor0SCurryTwo_apply]
    rw [hh]
    ring
  rw [hfun] at hgen
  exact hgen

end Raise

section Curvature

variable {Idx : Type*} [Fintype Idx] {x : M}

omit [SigmaCompactSpace M] in
theorem rmVec_deriv
    (g : Real -> SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (X Y Z : TangentSpace I x) (rhs : Idx -> Real)
    (Ric : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    {s : Set Real} {t : Real}
    (hcont : ContinuousWithinAt
      (fun r : Real =>
        DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) (g r)) x X Y Z)
      s t)
    (hPDE : ∀ U W : TangentSpace I x,
      HasDerivWithinAt (fun r : Real => (g r).inner x U W)
        ((-2 : Real) * Ric (fun i : Fin 2 => if i = 0 then U else W)) s t)
    (hev : ∀ l : Idx,
      HasDerivWithinAt
        (fun r : Real => metricRm04At (I := I) (g r) x
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z (basis l)))
        (rhs l) s t) :
    HasDerivWithinAt
      (fun r : Real =>
        DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) (g r)) x X Y Z)
      (raiseAt (I := I) (g t) x basis
        (fun l : Idx => rhs l +
          2 * Ric (fun i : Fin 2 => if i = 0 then
            DifferentialGeometry.Geometry.Curvature.riemannOp
              (metricCov (I := I) (g t)) x X Y Z
            else basis l))) s t := by
  refine vecCurve_deriv (I := I) g basis _ rhs Ric hcont hPDE ?_
  intro l
  have h := hev l
  simpa only [metricRm04At_inner (I := I)] using h

omit [SigmaCompactSpace M] in
theorem rmVecComp_deriv
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (g : Real -> SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (Rm04 roughLapRm04 B : FourComp M Idx) (ricciOneUp : MatrixComp M Idx)
    (Ric : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (hev : Riemann04BTensorWithRicciDriftEvolutionInFrameOn (D := D)
      Rm04 roughLapRm04 B ricciOneUp)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (i j k : Idx)
    (hcont : ContinuousWithinAt
      (fun r : Real =>
        DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) (g r)) x
          (basis i) (basis j) (basis k))
      D.carrier (t : Real))
    (hPDE : ∀ U W : TangentSpace I x,
      HasDerivWithinAt (fun r : Real => (g r).inner x U W)
        ((-2 : Real) * Ric (fun q : Fin 2 => if q = 0 then U else W))
        D.carrier (t : Real))
    (hreal : ∀ (r : Real) (l : Idx),
      Rm04 r x i j k l =
        metricRm04At (I := I) (g r) x
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (basis i) (basis j) (basis k) (basis l))) :
    HasDerivWithinAt
      (fun r : Real =>
        DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) (g r)) x
          (basis i) (basis j) (basis k))
      (raiseAt (I := I) (g (t : Real)) x basis
        (fun l : Idx =>
          (roughLapRm04 (t : Real) x i j k l -
              2 * (B (t : Real) x i j k l - B (t : Real) x i j l k +
                B (t : Real) x i k j l - B (t : Real) x i l j k) -
              riemann04RicciDriftInFrame ricciOneUp Rm04 (t : Real) x i j k l) +
            2 * Ric (fun q : Fin 2 => if q = 0 then
              DifferentialGeometry.Geometry.Curvature.riemannOp
                (metricCov (I := I) (g (t : Real))) x (basis i) (basis j) (basis k)
              else basis l)))
      D.carrier (t : Real) := by
  refine rmVec_deriv (I := I) g basis (basis i) (basis j) (basis k) _ Ric hcont hPDE ?_
  intro l
  have h := hev t x i j k l
  have hfun : (fun r : Real => Rm04 r x i j k l) =
      (fun r : Real => metricRm04At (I := I) (g r) x
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
          (basis i) (basis j) (basis k) (basis l))) :=
    funext fun r => hreal r l
  rw [hfun] at h
  exact h

omit [SigmaCompactSpace M] in
theorem rmDiffVec_deriv
    (g₁ g₂ : Real -> SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (X Y Z : TangentSpace I x) (rhs₁ rhs₂ : Idx -> Real)
    (Ric₁ Ric₂ : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    {s : Set Real} {t : Real}
    (hcont₁ : ContinuousWithinAt
      (fun r : Real =>
        DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) (g₁ r)) x X Y Z)
      s t)
    (hcont₂ : ContinuousWithinAt
      (fun r : Real =>
        DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) (g₂ r)) x X Y Z)
      s t)
    (hPDE₁ : ∀ U W : TangentSpace I x,
      HasDerivWithinAt (fun r : Real => (g₁ r).inner x U W)
        ((-2 : Real) * Ric₁ (fun q : Fin 2 => if q = 0 then U else W)) s t)
    (hPDE₂ : ∀ U W : TangentSpace I x,
      HasDerivWithinAt (fun r : Real => (g₂ r).inner x U W)
        ((-2 : Real) * Ric₂ (fun q : Fin 2 => if q = 0 then U else W)) s t)
    (hev₁ : ∀ l : Idx,
      HasDerivWithinAt
        (fun r : Real => metricRm04At (I := I) (g₁ r) x
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z (basis l)))
        (rhs₁ l) s t)
    (hev₂ : ∀ l : Idx,
      HasDerivWithinAt
        (fun r : Real => metricRm04At (I := I) (g₂ r) x
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z (basis l)))
        (rhs₂ l) s t) :
    HasDerivWithinAt (fun r : Real => rmDiffVec (I := I) (g₁ r) (g₂ r) x X Y Z)
      (raiseAt (I := I) (g₁ t) x basis
          (fun l : Idx => rhs₁ l +
            2 * Ric₁ (fun q : Fin 2 => if q = 0 then
              DifferentialGeometry.Geometry.Curvature.riemannOp
                (metricCov (I := I) (g₁ t)) x X Y Z
              else basis l)) -
        raiseAt (I := I) (g₂ t) x basis
          (fun l : Idx => rhs₂ l +
            2 * Ric₂ (fun q : Fin 2 => if q = 0 then
              DifferentialGeometry.Geometry.Curvature.riemannOp
                (metricCov (I := I) (g₂ t)) x X Y Z
              else basis l))) s t := by
  have hfun : (fun r : Real => rmDiffVec (I := I) (g₁ r) (g₂ r) x X Y Z) =
      (fun r : Real =>
        DifferentialGeometry.Geometry.Curvature.riemannOp
            (metricCov (I := I) (g₁ r)) x X Y Z -
          DifferentialGeometry.Geometry.Curvature.riemannOp
            (metricCov (I := I) (g₂ r)) x X Y Z) := rfl
  rw [hfun]
  exact (rmVec_deriv (I := I) g₁ basis X Y Z rhs₁ Ric₁ hcont₁ hPDE₁ hev₁).sub
    (rmVec_deriv (I := I) g₂ basis X Y Z rhs₂ Ric₂ hcont₂ hPDE₂ hev₂)

end Curvature

section ReLower

variable {x : M}

omit [SigmaCompactSpace M] in
theorem mixLow_eq_rm04 (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    metricRm04At (I := I) g₂ x
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z
          (sharpFlat (I := I) g₁ g₂ x W)) =
      g₁.inner x
        (DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) g₂) x X Y Z)
        W := by
  set V : TangentSpace I x :=
    DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) g₂) x X Y Z with hV
  set S : TangentSpace I x := sharpFlat (I := I) g₁ g₂ x W with hSdef
  have hflat : tangentFlatEquiv (I := I) g₂ x S = tangentFlatEquiv (I := I) g₁ x W := by
    rw [hSdef]
    change tangentFlatEquiv (I := I) g₂ x
      ((tangentFlatEquiv (I := I) g₂ x).symm
        ((tangentFlatEquiv (I := I) g₁ x) W)) = _
    exact (tangentFlatEquiv (I := I) g₂ x).apply_symm_apply _
  calc metricRm04At (I := I) g₂ x
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z S)
      = g₂.inner x V S := metricRm04At_inner (I := I) g₂ x X Y Z S
    _ = g₂.inner x S V := g₂.symm x V S
    _ = tangentFlatEquiv (I := I) g₂ x S V :=
        (tangentFlatEquiv_apply (I := I) g₂ x S V).symm
    _ = tangentFlatEquiv (I := I) g₁ x W V := by rw [hflat]
    _ = g₁.inner x W V := tangentFlatEquiv_apply (I := I) g₁ x W V
    _ = g₁.inner x V W := g₁.symm x W V

end ReLower

section Commutator

variable {s : ℕ}

def lapCommFlux (g : SmoothRiemannianMetric I M)
    (L : ∀ k : ℕ, Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k ->
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1) :=
  metricNabla0S (I := I) g (L s T) - L (s + 1) (metricNabla0S (I := I) g T)

def lapCommRem (g : SmoothRiemannianMetric I M)
    (L : ∀ k : ℕ, Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k ->
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s :=
  covDiv0SField (I := I) g (L (s + 1) (metricNabla0S (I := I) g T)) -
    L s (covDiv0SField (I := I) g (metricNabla0S (I := I) g T))

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem lapComm_eq_div_flux (g : SmoothRiemannianMetric I M)
    (L : ∀ k : ℕ, Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k ->
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    roughLap0SField (I := I) g (L s T) - L s (roughLap0SField (I := I) g T) =
      covDiv0SField (I := I) g (lapCommFlux (I := I) g L T) +
        lapCommRem (I := I) g L T := by
  rw [lapCommFlux, covDiv0SField_sub, lapCommRem, roughLap0SField, roughLap0SField]
  abel

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem lapComm_self (g : SmoothRiemannianMetric I M)
    (L : ∀ k : ℕ, Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k ->
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) k)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (hflux : lapCommFlux (I := I) g L T = 0) (hrem : lapCommRem (I := I) g L T = 0) :
    roughLap0SField (I := I) g (L s T) = L s (roughLap0SField (I := I) g T) := by
  have h := lapComm_eq_div_flux (I := I) g L T
  rw [hflux, hrem, add_zero] at h
  have hz : covDiv0SField (I := I) g
      (0 : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (s + 1)) = 0 := by
    have := covDiv0SField_sub (I := I) g
      (0 : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (s + 1)) 0
    simpa using this
  rw [hz] at h
  exact sub_eq_zero.mp h

end Commutator

end DifferentialGeometry.RicciFlow

end
