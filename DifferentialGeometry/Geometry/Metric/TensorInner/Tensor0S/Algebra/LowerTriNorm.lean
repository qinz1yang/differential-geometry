module

public import DifferentialGeometry.Geometry.TensorField.OutputLowering
public import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.TraceBound
public import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.TensorProductNorm
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
public import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Tensor0SBundle

open Bundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

section LowerTriBound

variable [IsManifold I ∞ M]

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.RSTensor

omit [IsManifold I 1 M] in
private theorem rem_onFrame (g : SmoothRiemannianMetric I M) (x : M) :
    ∃ b : Module.Basis (Fin (Module.finrank Real (TangentSpace I x))) Real
        (TangentSpace I x),
      ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : Real) else 0 := by
  classical
  let D := (tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  let ob := stdOrthonormalBasis Real (TangentSpace I x)
  refine ⟨ob.toBasis, ?_⟩
  intro i j
  have hinner : Inner.inner Real (ob i) (ob j) = D.inner (ob i) (ob j) :=
    MetricFiberData.toCore_inner D (ob i) (ob j)
  change g.inner x (ob.toBasis i) (ob.toBasis j) = if i = j then (1 : Real) else 0
  rw [← TangentMetricData.realizes_inner
    (tangentMetricData (I := I) g x) (ob.toBasis i) (ob.toBasis j)]
  change D.inner (ob i) (ob j) = if i = j then (1 : Real) else 0
  rw [← hinner]
  exact ob.inner_eq_ite i j

private def lowerTriPerm : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective ![2, 3, 4, 0, 1, 5] (by decide)

theorem normSq0S_lowerTri_le (g : SmoothRiemannianMetric I M)
    {x : M}
    (Q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x) :
    normSq0S (I := I) g x 4 (lowerTri (I := I) Q A) ≤
      (Module.finrank Real E : Real) ^ 6 *
        (normSq0S (I := I) g x 2 Q *
          normSq0S (I := I) g x 4
            (lowerTri (I := I) (metricTensorField (I := I) g x) A)) := by
  classical
  obtain ⟨basis, hON⟩ := rem_onFrame (I := I) g x
  have hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x)))) :=
    DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g basis hON
  let P : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
    lowerTri (I := I) (metricTensorField (I := I) g x) A
  let V : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 6 x :=
    (Tensor0SSpace.product P Q).domDomCongr lowerTriPerm
  have htrace :
      lowerTri (I := I) Q A =
        metricTraceFirstTwo0STensor (I := I) g V := by
    refine ContinuousMultilinearMap.ext fun u => ?_
    change Tensor0SSpace.eval (lowerTri (I := I) Q A) u =
      Tensor0SSpace.eval (metricTraceFirstTwo0STensor (I := I) g V) u
    have htraceBasis :
        Tensor0SSpace.eval (metricTraceFirstTwo0STensor (I := I) g V) u =
          metricTrace0S2InBasis (I := I) basis identityInvMetric V u := by
      change metricTraceFirstTwo0STensor (I := I) g V u = _
      rw [metricTraceFirstTwo0STensor_apply,
        metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis _ hinv]
    rw [lowerTri_apply, htraceBasis]
    unfold metricTrace0S2InBasis
    change Tensor0SSpace.eval Q
        (fun a : Fin 2 => if a = 0 then ((A (u 0)) (u 1)) (u 2) else u 3) =
      ∑ i, ∑ j, identityInvMetric i j *
        Tensor0SSpace.eval V (metricTraceInput (I := I) (basis i) (basis j) u)
    have hV : ∀ i j,
        Tensor0SSpace.eval V (metricTraceInput (I := I) (basis i) (basis j) u) =
          Tensor0SSpace.eval (lowerTri (I := I) (metricTensorField (I := I) g x) A)
              ![u 0, u 1, u 2, basis i] *
            Tensor0SSpace.eval Q (fun a : Fin 2 => if a = 0 then basis j else u 3) := by
      intro i j
      dsimp only [V, P]
      rw [Tensor0SSpace.eval_domDomCongr]
      have hproduct := Tensor0SSpace.product_apply
        (lowerTri (I := I) (metricTensorField (I := I) g x) A) Q
        (metricTraceInput (I := I) (basis i) (basis j) u ∘ lowerTriPerm)
      change Tensor0SSpace.eval
          (Tensor0SSpace.product
            (lowerTri (I := I) (metricTensorField (I := I) g x) A) Q) _ =
        Tensor0SSpace.eval
            (lowerTri (I := I) (metricTensorField (I := I) g x) A) _ *
          Tensor0SSpace.eval Q _ at hproduct
      rw [hproduct]
      have hPslots :
          ((metricTraceInput (I := I) (basis i) (basis j) u ∘ lowerTriPerm) ∘
            Fin.castAdd 2) =
            ![u 0, u 1, u 2, basis i] := by
        funext p
        fin_cases p <;>
          simp [Function.comp_apply, lowerTriPerm, Equiv.ofBijective, Fin.castAdd,
            metricTraceInput_apply]
      have hQslots :
          ((metricTraceInput (I := I) (basis i) (basis j) u ∘ lowerTriPerm) ∘
            Fin.natAdd 4) =
            fun a : Fin 2 => if a = 0 then basis j else u 3 := by
        funext p
        fin_cases p <;>
          simp [Function.comp_apply, lowerTriPerm, Equiv.ofBijective, Fin.natAdd,
            metricTraceInput_apply]
      rw [hPslots, hQslots]
    simp_rw [hV]
    simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul]
    have hQ := tensor02_expand (I := I) Q basis
      (((A (u 0)) (u 1)) (u 2)) (u 3)
    change Tensor0SSpace.eval Q
        (fun a : Fin 2 => if a = 0 then ((A (u 0)) (u 1)) (u 2) else u 3) =
      ∑ k, basis.repr (((A (u 0)) (u 1)) (u 2)) k *
        Tensor0SSpace.eval Q (fun a : Fin 2 => if a = 0 then basis k else u 3) at hQ
    have hrepr : ∀ (v : TangentSpace I x)
        (k : Fin (Module.finrank Real (TangentSpace I x))),
        basis.repr v k = g.inner x v (basis k) := by
      intro v k
      classical
      have hval : g.inner x v (basis k) =
          Tensor0SSpace.eval (metricTensorField (I := I) g x)
            (fun a : Fin 2 => if a = 0 then v else basis k) := by
        rw [metricTensorField_eval]; simp
      have hexp := tensor02_expand (I := I) (metricTensorField (I := I) g x) basis v (basis k)
      have hexp' : Tensor0SSpace.eval (metricTensorField (I := I) g x)
          (fun a : Fin 2 => if a = 0 then v else basis k) =
        ∑ j, basis.repr v j *
          Tensor0SSpace.eval (metricTensorField (I := I) g x)
            (fun a : Fin 2 => if a = 0 then basis j else basis k) := by
        simpa only [Tensor0SSpace.eval_eq] using hexp
      rw [hval, hexp']
      have hbb : ∀ l,
          Tensor0SSpace.eval (metricTensorField (I := I) g x)
              (fun a : Fin 2 => if a = 0 then basis l else basis k) =
            (if l = k then (1 : Real) else 0) := by
        intro l
        rw [metricTensorField_eval]
        simpa using hON l k
      simp only [hbb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hQ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrepr]
    simp [lowerTri_apply]
  rw [htrace]
  have htr := DifferentialGeometry.TensorMetric.traceNormSq_le (I := I) (s := 4) g x V
  have hcongr :
      normSq0S (I := I) g x 6 V =
        normSq0S (I := I) g x 6 (Tensor0SSpace.product P Q) :=
    normSq0S_domDomCongr (I := I) g x basis hinv lowerTriPerm _
  have hprod :
      normSq0S (I := I) g x 6 (Tensor0SSpace.product P Q) =
        normSq0S (I := I) g x 4 P * normSq0S (I := I) g x 2 Q :=
    normSq0S_prod (I := I) g x basis hinv P Q
  rw [hcongr, hprod] at htr
  simpa [P, mul_comm] using htr

end LowerTriBound

end DifferentialGeometry.Tensor0SBundle
