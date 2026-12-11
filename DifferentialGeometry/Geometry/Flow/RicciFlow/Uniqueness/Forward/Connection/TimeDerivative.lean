module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.DifferenceNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.Family.DualityDerivative

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Variation.Connection
@[expose] public section

open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Geometry.TensorField
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M]

section Speed

def connectionDifferenceDot (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Adot : (x : M) →
      TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x)
    (t : Real) (x : M) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x :=
  (-2 : Real) •
      lowerBilin (I := I) (metricRicciAt (I := I) (g₁ t) x)
        (CovariantDerivative.difference (metricCov (I := I) (g₁ t))
          (metricCov (I := I) (g₂ t)) x) +
    lowerBilin (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) (g₁ t) x) (Adot x)

omit [SigmaCompactSpace M] [T2Space M] in
theorem connectionDifferenceDot_apply (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Adot : (x : M) →
      TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x)
    (t : Real) (x : M) (v : Fin 3 -> TangentSpace I x) :
    Tensor0SSpace.eval (connectionDifferenceDot (I := I) g₁ g₂ Adot t x) v =
      (-2 : Real) * metricRicciAt (I := I) (g₁ t) x
          (fun a : Fin 2 => if a = 0 then
            CovariantDerivative.difference (metricCov (I := I) (g₁ t))
              (metricCov (I := I) (g₂ t)) x (v 1) (v 0) else v 2) +
        (g₁ t).inner x ((Adot x (v 1)) (v 0)) (v 2) := by
  have hadd :
      Tensor0SSpace.eval (connectionDifferenceDot (I := I) g₁ g₂ Adot t x) v =
        Tensor0SSpace.eval (((-2 : Real) •
            lowerBilin (I := I) (metricRicciAt (I := I) (g₁ t) x)
              (CovariantDerivative.difference (metricCov (I := I) (g₁ t))
                (metricCov (I := I) (g₂ t)) x)) +
          lowerBilin (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) (g₁ t) x) (Adot x)) v := rfl
  rw [hadd, Tensor0SSpace.eval_add, Tensor0SSpace.eval_smul,
    lowerBilin_apply, lowerBilin_apply, Tensor0SSpace.eval_eq,
    Tensor0SSpace.eval_eq, smul_eq_mul,
    MetricCompatibility.Tensor.metricTensorField_apply]
  simp

end Speed

section

variable {x : M}

omit [SigmaCompactSpace M] [T2Space M] in
theorem connectionDifferenceLow_hasDerivAt
    (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (Adot : (x : M) →
      TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x)
    {t : Real}
    (hPDE₁ : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (g₁ r).inner x X Y)
        ((-2 : Real) * metricRicciAt (I := I) (g₁ t) x
          (fun a : Fin 2 => if a = 0 then X else Y)) t)
    (hA : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real =>
          CovariantDerivative.difference (metricCov (I := I) (g₁ r))
            (metricCov (I := I) (g₂ r)) x Y X)
        ((Adot x Y) X) t)
    (v : Fin 3 -> TangentSpace I x) :
    HasDerivAt
      (fun r : Real =>
        Tensor0SSpace.eval (connectionDifferenceLowAt (I := I) (g₁ r) (g₂ r) x) v)
      (Tensor0SSpace.eval (connectionDifferenceDot (I := I) g₁ g₂ Adot t x) v) t := by
  classical
  set b : Module.Basis
      (Fin (Module.finrank Real (TangentSpace I x))) Real (TangentSpace I x) :=
    Module.finBasis Real (TangentSpace I x) with hb
  let F : Real → TangentSpace I x := fun r =>
    CovariantDerivative.difference (metricCov (I := I) (g₁ r))
      (metricCov (I := I) (g₂ r)) x (v 1) (v 0)
  let Fdot : TangentSpace I x := (Adot x (v 1)) (v 0)
  have hF : HasDerivAt F Fdot t := hA (v 0) (v 1)
  let h : TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real :=
    (-2 : Real) • Geometry.Metric.Family.tensor0SCurryTwo
      (metricRicciAt (I := I) (g₁ t) x)
  have hPDE' : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (g₁ r).inner x X Y) (h X Y) t := by
    intro X Y
    have hh : h X Y =
        (-2 : Real) * metricRicciAt (I := I) (g₁ t) x
          (fun a : Fin 2 => if a = 0 then X else Y) := by
      simp only [h, smul_apply, smul_eq_mul,
        Geometry.Metric.Family.tensor0SCurryTwo_apply]
    rw [hh]
    exact hPDE₁ X Y
  have hAderiv : HasDerivAt F Fdot t := by
    have hlow : ∀ l : Fin (Module.finrank Real (TangentSpace I x)),
        HasDerivAt (fun r : Real => (g₁ r).inner x (F r) (b l))
          (h (F t) (b l) + (g₁ t).inner x Fdot (b l)) t :=
      fun l => Geometry.Metric.Family.hasDerivAt_inner_of_hasDerivAt
        (I := I) g₁ b F Fdot h hPDE' hF (b l)
    have hgen := Geometry.Metric.Family.hasDerivAt_of_inner_basis_hasDerivAt
      (I := I) g₁ b F
      (fun l => h (F t) (b l) + (g₁ t).inner x Fdot (b l)) h hPDE' hlow
    have hcoef : (fun l => h (F t) (b l) + (g₁ t).inner x Fdot (b l) -
        h (F t) (b l)) = fun l => (g₁ t).inner x Fdot (b l) := by
      funext l
      ring
    rw [hcoef, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.raiseAt_lower] at hgen
    exact hgen
  have hpair := Geometry.Metric.Family.hasDerivAt_inner_of_hasDerivAt
    (I := I) g₁ b F Fdot h hPDE' hAderiv (v 2)
  have hfun : (fun r : Real =>
        Tensor0SSpace.eval (connectionDifferenceLowAt (I := I) (g₁ r) (g₂ r) x) v) =
      fun r : Real => (g₁ r).inner x (F r) (v 2) := by
    funext r
    rw [connectionDifferenceLowAt_apply]
  rw [hfun]
  convert hpair using 1
  rw [connectionDifferenceDot_apply]
  simp only [h, smul_apply, smul_eq_mul,
    Geometry.Metric.Family.tensor0SCurryTwo_apply, F, Fdot]

end

section Frame

variable {Idx : Type*} [Fintype Idx] {u : Set M} {x : M}

omit [Fintype Idx] [SigmaCompactSpace M] [T2Space M] in
theorem connectionDifferenceLow_hasDerivAt_frame [Finite Idx]
    (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (frame : Idx -> (y : M) -> TangentSpace I y)
    (hframe : IsLocalFrameOn I E 1 frame u) (hu : IsOpen u) (hx : x ∈ u) {t : Real}
    (Adot : (y : M) →
      TangentSpace I y →L[Real] TangentSpace I y →L[Real] TangentSpace I y)
    (hPDE₁ : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (g₁ r).inner x X Y)
        ((-2 : Real) * metricRicciAt (I := I) (g₁ t) x
          (fun a : Fin 2 => if a = 0 then X else Y)) t)
    (hΓ : ∀ i j k : Idx,
      HasDerivAt
        (fun r : Real =>
          DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
              (metricCov (I := I) (g₁ r)) frame hframe x i j k -
            DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
              (metricCov (I := I) (g₂ r)) frame hframe x i j k)
        (hframe.coeff k x ((Adot x (frame j x)) (frame i x))) t)
    (v : Fin 3 -> TangentSpace I x) :
    HasDerivAt (fun r : Real => connectionDifferenceLowAt (I := I) (g₁ r) (g₂ r) x v)
      (connectionDifferenceDot (I := I) g₁ g₂ Adot t x v) t := by
  classical
  let _ : Fintype Idx := Fintype.ofFinite Idx
  exact connectionDifferenceLow_hasDerivAt (I := I) g₁ g₂ Adot hPDE₁
    (fun X Y => connectionDifferenceVec_hasDerivAt (I := I) g₁ g₂ frame hframe hu hx Adot hΓ X Y) v

def bilinOfComp (b : Module.Basis Idx Real (TangentSpace I x))
    (c : Idx -> Idx -> Idx -> Real) :
    TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x :=
  LinearMap.toContinuousLinearMap
    (b.constr Real fun j =>
      LinearMap.toContinuousLinearMap (b.constr Real fun i => ∑ k, c i j k • b k))

omit [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] in
@[simp]
theorem bilinOfComp_basis (b : Module.Basis Idx Real (TangentSpace I x))
    (c : Idx -> Idx -> Idx -> Real) (i j : Idx) :
    (bilinOfComp (I := I) b c (b j)) (b i) = ∑ k, c i j k • b k := by
  have h : bilinOfComp (I := I) b c (b j) =
      LinearMap.toContinuousLinearMap (b.constr Real fun i => ∑ k, c i j k • b k) := by
    change (b.constr Real fun j' =>
      LinearMap.toContinuousLinearMap (b.constr Real fun i => ∑ k, c i j' k • b k)) (b j) = _
    rw [Module.Basis.constr_basis]
  rw [h]
  change (b.constr Real fun i' => ∑ k, c i' j k • b k) (b i) = _
  rw [Module.Basis.constr_basis]

omit [SigmaCompactSpace M] [T2Space M] in
theorem coeff_bilinOfComp (frame : Idx -> (y : M) -> TangentSpace I y)
    (hframe : IsLocalFrameOn I E 1 frame u) (hx : x ∈ u)
    (c : Idx -> Idx -> Idx -> Real) (i j k : Idx) :
    hframe.coeff k x
        ((bilinOfComp (I := I) (hframe.toBasisAt hx) c (frame j x)) (frame i x)) =
      c i j k := by
  classical
  set b : Module.Basis Idx Real (TangentSpace I x) := hframe.toBasisAt hx with hbdef
  have hbcoe : ∀ l : Idx, b l = frame l x := fun l =>
    IsLocalFrameOn.toBasisAt_coe hframe hx l
  have hcoeff : ∀ (l : Idx) (w : TangentSpace I x),
      hframe.coeff l x w = b.repr w l := by
    intro l w
    simp [IsLocalFrameOn.coeff, hx, hbdef, Module.Basis.coord_apply]
  rw [← hbcoe i, ← hbcoe j, hcoeff k, bilinOfComp_basis]
  simp [Finsupp.single_apply]

end Frame

section SolutionBridge

variable {Idx : Type*} {u : Set M}

omit [SigmaCompactSpace M] [T2Space M] in
theorem christoffel_symbol_in_frame_eq_solution_metric_connection
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (frame : Idx -> (y : M) -> TangentSpace I y)
    (hframe : IsLocalFrameOn I E 1 frame u)
    (s : Real) (x : M) (i j k : Idx) :
    DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
        (S.connection s) frame hframe x i j k =
      DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
        (metricCov (I := I) (S.metric s)) frame hframe x i j k := rfl

end SolutionBridge

end DifferentialGeometry.RicciFlow

end
