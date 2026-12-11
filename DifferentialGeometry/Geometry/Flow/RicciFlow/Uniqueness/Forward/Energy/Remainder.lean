module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Algebra.TensorDecomposition
public import DifferentialGeometry.Geometry.Operator.Laplacian.Bounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Connection.Bounds

public import DifferentialGeometry.Geometry.Curvature.Metric.Relowering
public import DifferentialGeometry.Geometry.TensorField.Estimates
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.IndexRaising
public import DifferentialGeometry.Geometry.Metric.TensorInner.OrthonormalBasis
public section

set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra
  (metricDiffAt metricDiffAt_apply metricDiffSq metricDiffSq_def traceNormSq_le)

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff BigOperators _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]

section Fiber

variable {Idx : Type*} [Fintype Idx] {x : M}

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem lowOfComp_ext (g : SmoothRiemannianMetric I M)
    (b : Module.Basis Idx Real (TangentSpace I x))
    (c : Idx → Idx → Idx → Idx → Real)
    (T : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x)
    (hcomp : ∀ i j k l,
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval T (vec4 (I := I) (b i) (b j) (b k) (b l)) = c i j k l) :
    lowOfComp (I := I) g b c = T := by
  classical
  refine ContinuousMultilinearMap.toMultilinearMap_injective
    (Module.Basis.ext_multilinear (fun _ : Fin 4 => b) fun w => ?_)
  have hw : (fun p : Fin 4 => b (w p)) =
      vec4 (I := I) (b (w 0)) (b (w 1)) (b (w 2)) (b (w 3)) := by
    funext p
    fin_cases p <;> simp [vec4]
  change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (lowOfComp (I := I) g b c) (fun p => b (w p)) =
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval T (fun p => b (w p))
  rw [hw]
  rw [lowOfComp_eval]
  exact (hcomp (w 0) (w 1) (w 2) (w 3)).symm

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem lowerTri_low (g : SmoothRiemannianMetric I M)
    (q : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x)
    (b : Module.Basis Idx Real (TangentSpace I x)) :
    lowOfComp (I := I) g b
        (fun i j k l =>
          q (fun a : Fin 2 => if a = 0 then ((A (b i)) (b j)) (b k) else b l)) =
      DifferentialGeometry.Geometry.TensorField.lowerTri (I := I) q A := by
  apply lowOfComp_ext (I := I)
  intro i j k l
  exact DifferentialGeometry.Geometry.TensorField.lowerTri_apply (I := I) q A
    (vec4 (I := I) (b i) (b j) (b k) (b l))

end Fiber

section ComponentRemainder

variable {Idx : Type*} [Fintype Idx]

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem rmDotRem_low
    (g₁ g₂ : SmoothRiemannianMetric I M)
    (T₂ : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (basisAt : (y : M) → Module.Basis Idx Real (TangentSpace I y))
    (Rm₁ Rm₂ B₁ B₂ : FourComp M Idx) (Ric₁ Ric₂ : MatrixComp M Idx)
    (t : Real) (x : M) :
    lowOfComp (I := I) g₁ (basisAt x)
        (rmDotRem (I := I) g₁ g₂ T₂ Rm₁ Rm₂ B₁ B₂ Ric₁ Ric₂
          (fun m z => basisAt z m) t x) =
      lapDiffRem (I := I) g₁ g₂ T₂ x -
        (2 : Real) • lowOfComp (I := I) g₁ (basisAt x)
          (fun i j k l =>
            (B₁ t x i j k l - B₂ t x i j k l) -
              (B₁ t x i j l k - B₂ t x i j l k) +
            (B₁ t x i k j l - B₂ t x i k j l) -
              (B₁ t x i l j k - B₂ t x i l j k)) -
        lowOfComp (I := I) g₁ (basisAt x)
          (fun i j k l =>
            riemann04RicciDriftInFrame Ric₁ Rm₁ t x i j k l -
              riemann04RicciDriftInFrame Ric₂ Rm₂ t x i j k l) := by
  apply lowOfComp_ext (I := I)
  intro i j k l
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_sub,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_sub,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_smul,
    lowOfComp_eval, lowOfComp_eval]
  rfl

variable [NeZero (Module.finrank Real E)]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem rmDotRemSq_le
    (g₁ g₂ : SmoothRiemannianMetric I M)
    (T₂ : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (basisAt : (y : M) → Module.Basis Idx Real (TangentSpace I y))
    (Rm₁ Rm₂ B₁ B₂ : FourComp M Idx) (Ric₁ Ric₂ : MatrixComp M Idx)
    (t : Real) (x : M) {Λ B₅ B₆ BQ BD : Real}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ v : TangentSpace I x, g₁.inner x v v ≤ Λ * g₂.inner x v v)
    (hB₅ : normSq0S (I := I) g₁ x 5 (metricNabla0S (I := I) g₂ T₂ x) ≤ B₅)
    (hB₆ : normSq0S (I := I) g₁ x 6
      (metricNabla0S (I := I) g₂ (metricNabla0S (I := I) g₂ T₂) x) ≤ B₆)
    (hBQ : normSq0S (I := I) g₁ x 4
      (lowOfComp (I := I) g₁ (basisAt x)
        (fun i j k l =>
          (B₁ t x i j k l - B₂ t x i j k l) -
            (B₁ t x i j l k - B₂ t x i j l k) +
          (B₁ t x i k j l - B₂ t x i k j l) -
            (B₁ t x i l j k - B₂ t x i l j k))) ≤ BQ)
    (hBD : normSq0S (I := I) g₁ x 4
      (lowOfComp (I := I) g₁ (basisAt x)
        (fun i j k l =>
          riemann04RicciDriftInFrame Ric₁ Rm₁ t x i j k l -
            riemann04RicciDriftInFrame Ric₂ Rm₂ t x i j k l)) ≤ BD) :
    normSq0S (I := I) g₁ x 4
      (lowOfComp (I := I) g₁ (basisAt x)
        (rmDotRem (I := I) g₁ g₂ T₂ Rm₁ Rm₂ B₁ B₂ Ric₁ Ric₂
          (fun m z => basisAt z m) t x)) ≤
      4 * (50 * (Module.finrank Real E : Real) ^ 12 *
          connectionDifferenceSq (I := I) g₁ g₂ x * B₅ +
        2 * (Module.finrank Real E : Real) ^ 10 * Λ ^ 2 *
          metricDiffSq (I := I) g₁ g₂ x * B₆) +
      16 * BQ + 2 * BD := by
  let Q : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
    lowOfComp (I := I) g₁ (basisAt x)
      (fun i j k l =>
        (B₁ t x i j k l - B₂ t x i j k l) -
          (B₁ t x i j l k - B₂ t x i j l k) +
        (B₁ t x i k j l - B₂ t x i k j l) -
          (B₁ t x i l j k - B₂ t x i l j k))
  let D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
    lowOfComp (I := I) g₁ (basisAt x)
      (fun i j k l =>
        riemann04RicciDriftInFrame Ric₁ Rm₁ t x i j k l -
          riemann04RicciDriftInFrame Ric₂ Rm₂ t x i j k l)
  have hL := rmRemNormSq_le (I := I) g₁ g₂ T₂ x hΛ0 hΛ hB₅ hB₆
  have houter := normSq0S_sub_le (I := I) g₁ x 4
    (lapDiffRem (I := I) g₁ g₂ T₂ x - (2 : Real) • Q) D
  have hinner := normSq0S_sub_le (I := I) g₁ x 4
    (lapDiffRem (I := I) g₁ g₂ T₂ x) ((2 : Real) • Q)
  have hscale :
      normSq0S (I := I) g₁ x 4 ((2 : Real) • Q) =
        4 * normSq0S (I := I) g₁ x 4 Q := by
    rw [normSq0S_eq_inner, inner0S_smul_left, inner0S_smul_right,
      ← normSq0S_eq_inner]
    ring
  rw [rmDotRem_low (I := I) g₁ g₂ T₂ basisAt Rm₁ Rm₂ B₁ B₂ Ric₁ Ric₂ t x]
  change normSq0S (I := I) g₁ x 4
      (lapDiffRem (I := I) g₁ g₂ T₂ x - (2 : Real) • Q - D) ≤ _
  calc
    normSq0S (I := I) g₁ x 4
        (lapDiffRem (I := I) g₁ g₂ T₂ x - (2 : Real) • Q - D)
        ≤ 2 * normSq0S (I := I) g₁ x 4
            (lapDiffRem (I := I) g₁ g₂ T₂ x - (2 : Real) • Q) +
          2 * normSq0S (I := I) g₁ x 4 D := houter
    _ ≤ 4 * normSq0S (I := I) g₁ x 4 (lapDiffRem (I := I) g₁ g₂ T₂ x) +
          4 * normSq0S (I := I) g₁ x 4 ((2 : Real) • Q) +
          2 * normSq0S (I := I) g₁ x 4 D := by linarith
    _ = 4 * normSq0S (I := I) g₁ x 4 (lapDiffRem (I := I) g₁ g₂ T₂ x) +
          16 * normSq0S (I := I) g₁ x 4 Q +
          2 * normSq0S (I := I) g₁ x 4 D := by rw [hscale]; ring
    _ ≤ 4 * (50 * (Module.finrank Real E : Real) ^ 12 *
            connectionDifferenceSq (I := I) g₁ g₂ x * B₅ +
          2 * (Module.finrank Real E : Real) ^ 10 * Λ ^ 2 *
            metricDiffSq (I := I) g₁ g₂ x * B₆) +
        16 * BQ + 2 * BD := by
      dsimp [Q, D] at hBQ hBD ⊢
      gcongr

end ComponentRemainder


section GapRemainder

variable {Idx : Type*} [Fintype Idx]

omit [SigmaCompactSpace M] in
theorem uhlSpeed_low
    (g : Real → SmoothRiemannianMetric I M)
    (basisAt : (y : M) → Module.Basis Idx Real (TangentSpace I y))
    (Rm04 roughLapRm04 B : FourComp M Idx) (ricciOneUp : MatrixComp M Idx)
    (t : Real) (x : M) :
    lowOfComp (I := I) (g t) (basisAt x)
        (fun i j k l =>
          (roughLapRm04 t x i j k l -
              2 * (B t x i j k l - B t x i j l k + B t x i k j l - B t x i l j k) -
              riemann04RicciDriftInFrame ricciOneUp Rm04 t x i j k l) +
            2 * metricRicciAt (I := I) (g t) x
              (fun q : Fin 2 =>
                if q = 0 then
                  riemannOp (metricCov (I := I) (g t)) x
                    (basisAt x i) (basisAt x j) (basisAt x k)
                else basisAt x l)) =
      DifferentialGeometry.Geometry.TensorField.lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) (g t) x)
        (uhlRm2Vec (I := I) g basisAt Rm04 roughLapRm04 B ricciOneUp t x) := by
  apply lowOfComp_ext (I := I)
  intro i j k l
  rw [DifferentialGeometry.Geometry.TensorField.lowerTri_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_eq, MetricCompatibility.Tensor.metricTensorField_apply]
  have hv :
      ((uhlRm2Vec (I := I) g basisAt Rm04 roughLapRm04 B ricciOneUp t x
        (basisAt x i)) (basisAt x j)) (basisAt x k) =
          uhlRaisedDeriv (I := I) g basisAt Rm04 roughLapRm04 B ricciOneUp t x i j k :=
    by
      unfold uhlRm2Vec
      rw [quadOfComp_basis, Module.Basis.sum_repr]
  change (g t).inner x
      (((uhlRm2Vec (I := I) g basisAt Rm04 roughLapRm04 B ricciOneUp t x
        (basisAt x i)) (basisAt x j)) (basisAt x k)) (basisAt x l) = _
  rw [hv]
  unfold uhlRaisedDeriv
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.inner_raiseAt]

omit [SigmaCompactSpace M] in
theorem gapDot_uhl
    (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (basisAt : (y : M) → Module.Basis Idx Real (TangentSpace I y))
    (Rm04₂ roughLapRm04₂ B₂ : FourComp M Idx) (ricciOneUp₂ : MatrixComp M Idx)
    (t : Real) (x : M) :
    gapDot (I := I) (g₁ t) (g₂ t)
        (uhlRm2Vec (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t x) =
      (2 : Real) • lowOfComp (I := I) (g₁ t) (basisAt x)
        (fun i j k l =>
          (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x)
            (fun a : Fin 2 =>
              if a = 0 then
                riemannOp (metricCov (I := I) (g₂ t)) x
                  (basisAt x i) (basisAt x j) (basisAt x k)
              else basisAt x l)) -
      lowOfComp (I := I) (g₁ t) (basisAt x)
        (fun i j k l =>
          metricDiffAt (I := I) (g₁ t) (g₂ t) x
            (fun a : Fin 2 =>
              if a = 0 then
                uhlRaisedDeriv (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂
                  t x i j k
              else basisAt x l)) := by
  have hRic :
      lowOfComp (I := I) (g₁ t) (basisAt x)
          (fun i j k l =>
            (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x)
              (fun a : Fin 2 =>
                if a = 0 then
                  riemannOp (metricCov (I := I) (g₂ t)) x
                    (basisAt x i) (basisAt x j) (basisAt x k)
                else basisAt x l)) =
        DifferentialGeometry.Geometry.TensorField.lowerTri (I := I)
          (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x)
          (riemannOp (metricCov (I := I) (g₂ t)) x) :=
    lowerTri_low (I := I) (g₁ t)
      (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x)
      (riemannOp (metricCov (I := I) (g₂ t)) x) (basisAt x)
  have hSpeed :
      lowOfComp (I := I) (g₁ t) (basisAt x)
          (fun i j k l =>
            metricDiffAt (I := I) (g₁ t) (g₂ t) x
              (fun a : Fin 2 =>
                if a = 0 then
                  uhlRaisedDeriv (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂
                    t x i j k
                else basisAt x l)) =
        DifferentialGeometry.Geometry.TensorField.lowerTri (I := I) (metricDiffAt (I := I) (g₁ t) (g₂ t) x)
          (uhlRm2Vec (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t x) := by
    apply lowOfComp_ext (I := I)
    intro i j k l
    rw [DifferentialGeometry.Geometry.TensorField.lowerTri_apply]
    have hv :
        ((uhlRm2Vec (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂ t x
          (basisAt x i)) (basisAt x j)) (basisAt x k) =
            uhlRaisedDeriv (I := I) g₂ basisAt Rm04₂ roughLapRm04₂ B₂ ricciOneUp₂
              t x i j k :=
      by
        unfold uhlRm2Vec
        rw [quadOfComp_basis, Module.Basis.sum_repr]
    congr 1
    funext a
    fin_cases a <;> simp [vec4, hv]
  rw [gapDot, ← hRic, ← hSpeed]

end GapRemainder

end DifferentialGeometry.RicciFlow
