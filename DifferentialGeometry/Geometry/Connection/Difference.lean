module

public import DifferentialGeometry.Geometry.Connection.ConnectionDifference
public import DifferentialGeometry.Geometry.Coordinates.Connection.Christoffel
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Operator.CovariantTensor
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.MetricConnectionDifference
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.ConnectionDifferenceBounds
public import DifferentialGeometry.Geometry.Connection.LeviCivita.DifferenceNorm
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem metricNabla_metricTensor_eq_lapDiffFlux (g₁ g₂ : SmoothRiemannianMetric I M) :
    metricNabla0S (I := I) g₁ (MetricCompatibility.Tensor.metricTensorField (I := I) g₂) =
      lapDiffFlux (I := I) g₁ g₂ (MetricCompatibility.Tensor.metricTensorField (I := I) g₂) := by
  rw [lapDiffFlux, metricNabla0S_self]
  abel

omit [SigmaCompactSpace M] in
theorem nabla_ricci_sub_eq (g₁ g₂ : SmoothRiemannianMetric I M)
    (Ric₁ Ric₂ : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2) :
    metricNabla0S (I := I) g₁ Ric₁ - metricNabla0S (I := I) g₂ Ric₂ =
      metricNabla0S (I := I) g₁ (Ric₁ - Ric₂) + lapDiffFlux (I := I) g₁ g₂ Ric₂ := by
  rw [metricNabla0S_sub, lapDiffFlux]
  abel

omit [SigmaCompactSpace M] in
theorem normSq_nabla_ricciDiff_le (g₁ g₂ : SmoothRiemannianMetric I M)
    (Ric₁ Ric₂ : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2) (x : M) :
    normSq0S (I := I) g₁ x 3
        ((metricNabla0S (I := I) g₁ Ric₁ - metricNabla0S (I := I) g₂ Ric₂) x) ≤
      2 * normSq0S (I := I) g₁ x 3 (metricNabla0S (I := I) g₁ (Ric₁ - Ric₂) x) +
        8 * (Module.finrank Real E : Real) ^ 3 * connectionDifferenceSq (I := I) g₁ g₂ x *
          normSq0S (I := I) g₁ x 2 (Ric₂ x) := by
  have hpt : (metricNabla0S (I := I) g₁ Ric₁ - metricNabla0S (I := I) g₂ Ric₂) x =
      metricNabla0S (I := I) g₁ (Ric₁ - Ric₂) x + lapDiffFlux (I := I) g₁ g₂ Ric₂ x := by
    rw [nabla_ricci_sub_eq (I := I) g₁ g₂ Ric₁ Ric₂]; rfl
  rw [hpt]
  refine le_trans (normSq0S_add_le (I := I) g₁ x 3 _ _) ?_
  have hflux : normSq0S (I := I) g₁ x 3 (lapDiffFlux (I := I) g₁ g₂ Ric₂ x) ≤
      4 * (Module.finrank Real E : Real) ^ 3 * connectionDifferenceSq (I := I) g₁ g₂ x *
        normSq0S (I := I) g₁ x 2 (Ric₂ x) := by
    refine (fluxNormSq_le (I := I) (s := 2) g₁ g₂ Ric₂ x).trans_eq ?_
    norm_num
  linarith

variable {Idx : Type*} [Fintype Idx] {u : Set M} {x : M}

omit [SigmaCompactSpace M] [T2Space M] [Fintype Idx] in
theorem coeff_connectionDifference_eq
    (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (frame : Idx -> (y : M) -> TangentSpace I y)
    (hframe : IsLocalFrameOn I E 1 frame u) (hu : IsOpen u) (hx : x ∈ u) {t : Real}
    (Adot : (y : M) →
      TangentSpace I y →L[Real] TangentSpace I y →L[Real] TangentSpace I y)
    (hA : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real =>
          CovariantDerivative.difference (metricCov (I := I) (g₁ r))
            (metricCov (I := I) (g₂ r)) x Y X)
        ((Adot x Y) X) t)
    (c : Idx -> Idx -> Idx -> Real)
    (hΓ : ∀ i j k : Idx,
      HasDerivAt
        (fun r : Real =>
          DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
              (metricCov (I := I) (g₁ r)) frame hframe x i j k -
            DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
              (metricCov (I := I) (g₂ r)) frame hframe x i j k)
        (c i j k) t)
    (i j k : Idx) :
    hframe.coeff k x ((Adot x (frame j x)) (frame i x)) = c i j k := by
  classical
  set b : Module.Basis Idx Real (TangentSpace I x) := hframe.toBasisAt hx with hbdef
  have hbcoe : ∀ l : Idx, b l = frame l x := fun l =>
    IsLocalFrameOn.toBasisAt_coe hframe hx l
  have hcoeff : ∀ (l : Idx) (w : TangentSpace I x),
      hframe.coeff l x w = b.repr w l := by
    intro l w
    simp [IsLocalFrameOn.coeff, hx, hbdef, Module.Basis.coord_apply]
  have hfr : ∀ l : Idx, MDifferentiableAt I I.tangent (T% (frame l)) x := fun l =>
    (hframe.contMDiffAt hu hx l).mdifferentiableAt (by simp)
  have hdiff : ∀ r : Real,
      CovariantDerivative.difference (metricCov (I := I) (g₁ r))
          (metricCov (I := I) (g₂ r)) x (b j) (b i) =
        (metricCov (I := I) (g₁ r) (frame j) x) (frame i x) -
          (metricCov (I := I) (g₂ r) (frame j) x) (frame i x) := by
    intro r
    have h := IsCovariantDerivativeOn.difference_apply
      (metricCov (I := I) (g₁ r)).isCovariantDerivativeOnUniv
      (metricCov (I := I) (g₂ r)).isCovariantDerivativeOnUniv
      (x := x) (Set.mem_univ x) (σ := fun y => frame j y) (hfr j)
    have h' : CovariantDerivative.difference (metricCov (I := I) (g₁ r))
        (metricCov (I := I) (g₂ r)) x (frame j x) =
          metricCov (I := I) (g₁ r) (frame j) x -
            metricCov (I := I) (g₂ r) (frame j) x := by
      simpa [CovariantDerivative.difference] using h
    rw [hbcoe j, hbcoe i, h']
    rfl
  have hfun : (fun r : Real =>
      b.repr (CovariantDerivative.difference (metricCov (I := I) (g₁ r))
        (metricCov (I := I) (g₂ r)) x (b j) (b i)) k) =
      fun r : Real =>
        DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
            (metricCov (I := I) (g₁ r)) frame hframe x i j k -
          DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
            (metricCov (I := I) (g₂ r)) frame hframe x i j k := by
    funext r
    rw [hdiff r, ← hcoeff k]
    simp only [DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame_eval]
    exact map_sub (hframe.coeff k x) _ _
  have hL : HasDerivAt
      (fun r : Real =>
        b.repr (CovariantDerivative.difference (metricCov (I := I) (g₁ r))
          (metricCov (I := I) (g₂ r)) x (b j) (b i)) k)
      (b.repr ((Adot x (b j)) (b i)) k) t := by
    have h := (LinearMap.toContinuousLinearMap
      (b.coord k)).hasFDerivAt.comp_hasDerivAt t (hA (b i) (b j))
    change HasDerivAt
      (fun r : Real => b.repr (CovariantDerivative.difference (metricCov (I := I) (g₁ r))
        (metricCov (I := I) (g₂ r)) x (b j) (b i)) k)
      (b.repr (Adot x (b j) (b i)) k) t at h
    exact h
  rw [hfun] at hL
  have huniq := hL.unique (hΓ i j k)
  rw [hcoeff k, ← hbcoe i, ← hbcoe j]
  exact huniq

end DifferentialGeometry.Geometry
