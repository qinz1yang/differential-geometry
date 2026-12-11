module

public import DifferentialGeometry.Geometry.Metric.TensorInner.OrthonormalBasis
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricDifference
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.TraceBound
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.TensorProductNorm
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.Curvature.DifferenceFields
public import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
public import DifferentialGeometry.Topology.Compactness.Finite

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry

open _root_.Bundle DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra
  (metricDiffAt metricDiffAt_apply metricDiffSq metricDiffSq_def traceNormSq_le)
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.MetricTrace
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [FiniteDimensional ℝ E] in
private theorem tensor02_expand_eval {Idx : Type*} [Fintype Idx] {x : M}
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (b : Module.Basis Idx Real (TangentSpace I x)) (W Z : TangentSpace I x) :
    Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then W else Z) =
      ∑ k, b.repr W k *
        Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then b k else Z) := by
  have h := tensor02_expand (I := I) q b W Z
  change Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then W else Z) =
    ∑ k, b.repr W k *
      Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then b k else Z) at h
  exact h

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [FiniteDimensional ℝ E] in
private theorem onFrame_inv {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (b : Module.Basis Idx Real (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : Real) else 0) :
    TensorInner.Cotangent.MetricInverseInBasis (I := I) g x b (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) := by
  intro i j
  constructor <;> simp [TensorInner.Tensor0S.Coordinates.identityInvMetric, TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hON]

private def slotEq2 {Idx : Type*} : (Fin 2 -> Idx) ≃ Idx × Idx where
  toFun s := (s 0, s 1)
  invFun p := fun a => if a = 0 then p.1 else p.2
  left_inv := by intro s; funext a; fin_cases a <;> simp
  right_inv := by intro p; simp

private theorem sumSlots2 {Idx : Type*} [Fintype Idx] (F : (Fin 2 -> Idx) -> Real) :
    ∑ s : Fin 2 -> Idx, F s =
      ∑ i : Idx, ∑ j : Idx, F (fun a : Fin 2 => if a = 0 then i else j) := by
  classical
  have h := Equiv.sum_comp (slotEq2 (Idx := Idx)) (fun p => F (slotEq2.symm p))
  simp only [Equiv.symm_apply_apply] at h
  rw [h, Fintype.sum_prod_type]
  rfl

private def slotEq3 {Idx : Type*} : (Fin 3 -> Idx) ≃ Idx × Idx × Idx where
  toFun s := (s 0, s 1, s 2)
  invFun p := fun a => if a = 0 then p.1 else if a = 1 then p.2.1 else p.2.2
  left_inv := by intro s; funext a; fin_cases a <;> simp
  right_inv := by intro p; simp

private theorem sumSlots3 {Idx : Type*} [Fintype Idx] (F : (Fin 3 -> Idx) -> Real) :
    ∑ s : Fin 3 -> Idx, F s =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx,
        F (fun a : Fin 3 => if a = 0 then i else if a = 1 then j else k) := by
  classical
  have h := Equiv.sum_comp (slotEq3 (Idx := Idx)) (fun p => F (slotEq3.symm p))
  simp only [Equiv.symm_apply_apply] at h
  rw [h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem comp_lowerBilin {Idx : Type*} {x : M}
    (b : Module.Basis Idx Real (TangentSpace I x))
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x)
    (i j k : Idx) :
    Coordinates.component0S (I := I) b (lowerBilin (I := I) q A)
        (fun a : Fin 3 => if a = 0 then i else if a = 1 then j else k) =
      Tensor0SSpace.eval q
        (fun a : Fin 2 => if a = 0 then (A (b j)) (b i) else b k) := by
  classical
  change Tensor0SSpace.eval (lowerBilin (I := I) q A)
      (fun a : Fin 3 => b (if a = 0 then i else if a = 1 then j else k)) = _
  rw [lowerBilin_apply]
  congr 1

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem normSq_lowerBilin_le_tensor (g : SmoothRiemannianMetric I M) (x : M)
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x) :
    TensorInner.FiberMetric.normSq0S (I := I) g x 3 (lowerBilin (I := I) q A) ≤
      TensorInner.FiberMetric.normSq0S (I := I) g x 2 q *
        TensorInner.FiberMetric.normSq0S (I := I) g x 3
          (lowerBilin (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g x) A) := by
  classical
  obtain ⟨b, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  have hinv := onFrame_inv (I := I) g b hON
  have hq : TensorInner.FiberMetric.normSq0S (I := I) g x 2 q =
      ∑ l : Fin (Module.finrank Real (TangentSpace I x)),
        ∑ k : Fin (Module.finrank Real (TangentSpace I x)),
          (Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then b l else b k)) ^ 2 := by
    rw [TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x 2 b hinv, sumSlots2]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [Coordinates.component0S_apply]
    congr 1
    funext a
    by_cases ha : a = 0 <;> simp [ha]
  have href : TensorInner.FiberMetric.normSq0S (I := I) g x 3
      (lowerBilin (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g x) A) =
      ∑ i : Fin (Module.finrank Real (TangentSpace I x)),
        ∑ j : Fin (Module.finrank Real (TangentSpace I x)),
          ∑ l : Fin (Module.finrank Real (TangentSpace I x)),
            (b.repr ((A (b j)) (b i)) l) ^ 2 := by
    rw [TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x 3 b hinv, sumSlots3]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [comp_lowerBilin (I := I) b _ A i j l, MetricCompatibility.Tensor.metricTensorField_eval,
      basis_repr_eq_inner_of_orthonormal (I := I) g b hON]
    simp
  have hlow : TensorInner.FiberMetric.normSq0S (I := I) g x 3 (lowerBilin (I := I) q A) =
      ∑ i : Fin (Module.finrank Real (TangentSpace I x)),
        ∑ j : Fin (Module.finrank Real (TangentSpace I x)),
          ∑ k : Fin (Module.finrank Real (TangentSpace I x)),
            (∑ l : Fin (Module.finrank Real (TangentSpace I x)),
              b.repr ((A (b j)) (b i)) l *
                Tensor0SSpace.eval q
                  (fun a : Fin 2 => if a = 0 then b l else b k)) ^ 2 := by
    rw [TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x 3 b hinv, sumSlots3]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [comp_lowerBilin (I := I) b q A i j k,
      tensor02_expand_eval (I := I) q b ((A (b j)) (b i)) (b k)]
  rw [hlow, hq, href, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hstep : ∑ k : Fin (Module.finrank Real (TangentSpace I x)),
        (∑ l : Fin (Module.finrank Real (TangentSpace I x)),
          b.repr ((A (b j)) (b i)) l *
            Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then b l else b k)) ^ 2 ≤
      ∑ k : Fin (Module.finrank Real (TangentSpace I x)),
        ((∑ l : Fin (Module.finrank Real (TangentSpace I x)),
            (b.repr ((A (b j)) (b i)) l) ^ 2) *
          ∑ l : Fin (Module.finrank Real (TangentSpace I x)),
            (Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then b l else b k)) ^ 2) :=
    Finset.sum_le_sum fun k _ =>
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun l => b.repr ((A (b j)) (b i)) l)
        (fun l => Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then b l else b k))
  refine hstep.trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  ring

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem inner_le_sum_sq {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g₁ g₂ : SmoothRiemannianMetric I M) {x : M}
    (b : Module.Basis Idx Real (TangentSpace I x))
    (hON : ∀ i j, g₁.inner x (b i) (b j) = if i = j then (1 : Real) else 0)
    {Λ : Real} (hΛ : ∀ v : TangentSpace I x, g₁.inner x v v ≤ Λ * g₂.inner x v v)
    (v : TangentSpace I x) :
    ∑ k : Idx, (g₁.inner x v (b k)) ^ 2 ≤ Λ ^ 2 * ∑ k : Idx, (g₂.inner x v (b k)) ^ 2 := by
  classical
  have hrepr : ∀ k : Idx, b.repr v k = g₁.inner x v (b k) :=
    fun k => basis_repr_eq_inner_of_orthonormal (I := I) g₁ b hON v k
  have hpar : ∀ g : SmoothRiemannianMetric I M,
      g.inner x v v = ∑ k : Idx, g₁.inner x v (b k) * g.inner x v (b k) := by
    intro g
    have hv : g.inner x v v =
        Tensor0SSpace.eval (MetricCompatibility.Tensor.metricTensorField (I := I) g x)
          (fun a : Fin 2 => if a = 0 then v else v) := by
      rw [MetricCompatibility.Tensor.metricTensorField_eval]; simp
    rw [hv, tensor02_expand_eval (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g x) b v v]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hval : Tensor0SSpace.eval (MetricCompatibility.Tensor.metricTensorField (I := I) g x)
        (fun a : Fin 2 => if a = 0 then b k else v) = g.inner x (b k) v := by
      rw [MetricCompatibility.Tensor.metricTensorField_eval]; simp
    rw [hval, g.symm x (b k) v, hrepr k]
  set N : Real := ∑ k : Idx, (g₁.inner x v (b k)) ^ 2 with hNdef
  set Q : Real := ∑ k : Idx, (g₂.inner x v (b k)) ^ 2 with hQdef
  have hN : g₁.inner x v v = N := by
    rw [hpar g₁, hNdef]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hNnn : 0 ≤ N := by rw [hNdef]; positivity
  have hQnn : 0 ≤ Q := by rw [hQdef]; positivity
  have hCS : (g₂.inner x v v) ^ 2 ≤ N * Q := by
    rw [hpar g₂]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k => g₁.inner x v (b k)) (fun k => g₂.inner x v (b k))
  have hsq : N ^ 2 ≤ Λ ^ 2 * (g₂.inner x v v) ^ 2 := by
    have h := hΛ v
    rw [hN] at h
    nlinarith [mul_self_le_mul_self hNnn h]
  rcases eq_or_lt_of_le hNnn with hN0 | hNpos
  · rw [← hN0]; positivity
  · nlinarith [hsq, hCS, hNpos, sq_nonneg Λ, hQnn]

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem normSq_lowerBilin_le (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    {Λ : Real} (hΛ : ∀ v : TangentSpace I x, g₁.inner x v v ≤ Λ * g₂.inner x v v)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x) :
    TensorInner.FiberMetric.normSq0S (I := I) g₁ x 3 (lowerBilin (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁ x) A) ≤
      Λ ^ 2 * TensorInner.FiberMetric.normSq0S (I := I) g₁ x 3
        (lowerBilin (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g₂ x) A) := by
  classical
  obtain ⟨b, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g₁ x
  have hinv := onFrame_inv (I := I) g₁ b hON
  have hexp : ∀ q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x,
      TensorInner.FiberMetric.normSq0S (I := I) g₁ x 3 (lowerBilin (I := I) q A) =
        ∑ i : Fin (Module.finrank Real (TangentSpace I x)),
          ∑ j : Fin (Module.finrank Real (TangentSpace I x)),
            ∑ k : Fin (Module.finrank Real (TangentSpace I x)),
              (Tensor0SSpace.eval q
                (fun a : Fin 2 => if a = 0 then (A (b j)) (b i) else b k)) ^ 2 := by
    intro q
    rw [TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g₁ x 3 b hinv, sumSlots3]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [comp_lowerBilin (I := I) b q A i j k]
  have hcomp : ∀ (g : SmoothRiemannianMetric I M) (w : TangentSpace I x)
      (k : Fin (Module.finrank Real (TangentSpace I x))),
      Tensor0SSpace.eval (MetricCompatibility.Tensor.metricTensorField (I := I) g x)
          (fun a : Fin 2 => if a = 0 then w else b k) =
        g.inner x w (b k) := by
    intro g w k
    rw [MetricCompatibility.Tensor.metricTensorField_eval]; simp
  rw [hexp, hexp, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [hcomp]
  exact inner_le_sum_sq (I := I) g₁ g₂ b hON hΛ ((A (b j)) (b i))

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [FiniteDimensional ℝ E] in
theorem sum_invGram_mul_inner_eq {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {x : M}
    (g : SmoothRiemannianMetric I M)
    (b : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x b gInv)
    (L : Idx -> Real) (k : Idx) :
    ∑ m : Idx, (∑ l : Idx, gInv m l * L l) * g.inner x (b m) (b k) = L k := by
  classical
  have hrow : ∀ m : Idx, (∑ l : Idx, gInv m l * L l) * g.inner x (b m) (b k) =
      ∑ l : Idx, g.inner x (b k) (b m) * gInv m l * L l := by
    intro m
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [g.symm x (b m) (b k)]
    ring
  rw [Finset.sum_congr rfl fun m _ => hrow m, Finset.sum_comm]
  have hcol : ∀ l : Idx,
      (∑ m : Idx, g.inner x (b k) (b m) * gInv m l * L l) =
        (if k = l then (1 : Real) else 0) * L l := by
    intro l
    rw [← Finset.sum_mul]
    exact congrArg (fun r : Real => r * L l) (hinv k l).2
  rw [Finset.sum_congr rfl fun l _ => hcol l]
  simp

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem rem_onFrame (g : SmoothRiemannianMetric I M) (x : M) :
    ∃ b : Module.Basis (Fin (Module.finrank Real (TangentSpace I x))) Real
        (TangentSpace I x),
      ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : Real) else 0 := by
  classical
  let D := (TensorInner.Fiber.tangentMetricData (I := I) g x).metric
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
  rw [← TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner
    (TensorInner.Fiber.tangentMetricData (I := I) g x) (ob.toBasis i) (ob.toBasis j)]
  change D.inner (ob i) (ob j) = if i = j then (1 : Real) else 0
  rw [← hinner]
  exact ob.inner_eq_ite i j

private def lowerTriPerm : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective ![2, 3, 4, 0, 1, 5] (by decide)

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem lowerTriSq_le (g : SmoothRiemannianMetric I M)
    {x : M}
    (Q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x) :
    TensorInner.FiberMetric.normSq0S (I := I) g x 4 (lowerTri (I := I) Q A) ≤
      (Module.finrank Real E : Real) ^ 6 *
        (TensorInner.FiberMetric.normSq0S (I := I) g x 2 Q *
          TensorInner.FiberMetric.normSq0S (I := I) g x 4
            (lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g x) A)) := by
  classical
  obtain ⟨basis, hON⟩ := rem_onFrame (I := I) g x
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x)))) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON
  let P : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
    lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g x) A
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
          metricTrace0S2InBasis (I := I) basis TensorInner.Tensor0S.Coordinates.identityInvMetric V u := by
      change metricTraceFirstTwo0STensor (I := I) g V u = _
      rw [metricTraceFirstTwo0STensor_apply,
        metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis _ hinv]
    rw [lowerTri_apply, htraceBasis]
    unfold metricTrace0S2InBasis
    change Tensor0SSpace.eval Q
        (fun a : Fin 2 => if a = 0 then ((A (u 0)) (u 1)) (u 2) else u 3) =
      ∑ i, ∑ j, TensorInner.Tensor0S.Coordinates.identityInvMetric i j *
        Tensor0SSpace.eval V (metricTraceInput (I := I) (basis i) (basis j) u)
    have hV : ∀ i j,
        Tensor0SSpace.eval V (metricTraceInput (I := I) (basis i) (basis j) u) =
          Tensor0SSpace.eval (lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g x) A)
              ![u 0, u 1, u 2, basis i] *
            Tensor0SSpace.eval Q (fun a : Fin 2 => if a = 0 then basis j else u 3) := by
      intro i j
      dsimp only [V, P]
      rw [Tensor0SSpace.eval_domDomCongr]
      have hproduct := Tensor0SSpace.product_apply
        (lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g x) A) Q
        (metricTraceInput (I := I) (basis i) (basis j) u ∘ lowerTriPerm)
      change Tensor0SSpace.eval
          (Tensor0SSpace.product
            (lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g x) A) Q) _ =
        Tensor0SSpace.eval
            (lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g x) A) _ *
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
    simp only [TensorInner.Tensor0S.Coordinates.identityInvMetric, TensorInner.Tensor0S.Coordinates.diagonalInvMetric, ite_mul, one_mul, zero_mul]
    have hQ := tensor02_expand (I := I) Q basis
      (((A (u 0)) (u 1)) (u 2)) (u 3)
    change Tensor0SSpace.eval Q
        (fun a : Fin 2 => if a = 0 then ((A (u 0)) (u 1)) (u 2) else u 3) =
      ∑ k, basis.repr (((A (u 0)) (u 1)) (u 2)) k *
        Tensor0SSpace.eval Q (fun a : Fin 2 => if a = 0 then basis k else u 3) at hQ
    rw [hQ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [basis_repr_eq_inner_of_orthonormal (I := I) g basis hON]
    simp [lowerTri_apply]
  rw [htrace]
  have htr := traceNormSq_le (I := I) (s := 4) g x V
  have hcongr :
      TensorInner.FiberMetric.normSq0S (I := I) g x 6 V =
        TensorInner.FiberMetric.normSq0S (I := I) g x 6 (Tensor0SSpace.product P Q) :=
    TensorInner.Estimates.normSq0S_domDomCongr (I := I) g x basis hinv lowerTriPerm _
  have hprod :
      TensorInner.FiberMetric.normSq0S (I := I) g x 6 (Tensor0SSpace.product P Q) =
        TensorInner.FiberMetric.normSq0S (I := I) g x 4 P * TensorInner.FiberMetric.normSq0S (I := I) g x 2 Q :=
    TensorInner.Estimates.normSq0S_prod (I := I) g x basis hinv P Q
  rw [hcongr, hprod] at htr
  simpa [P, mul_comm] using htr

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem normSq_lowerTri_metricDiff_le (g₁ g₂ : SmoothRiemannianMetric I M)
    {x : M}
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x) :
    TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4
        (lowerTri (I := I) (metricDiffAt (I := I) g₁ g₂ x) A) ≤
      (Module.finrank Real E : Real) ^ 6 *
        (TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4
            (lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁ x) A) *
          metricDiffSq (I := I) g₁ g₂ x) := by
  simpa only [metricDiffSq_def, mul_comm] using
    (lowerTriSq_le (I := I) g₁ (metricDiffAt (I := I) g₁ g₂ x) A)

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem normSq_metricTrace_product_le (g : SmoothRiemannianMetric I M) {a b r : ℕ}
    (A : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) a)
    (B : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) b)
    (σ : Fin (a + b) ≃ Fin (r + 2)) (x : M) :
    TensorInner.FiberMetric.normSq0S (I := I) g x r
        (metricTraceFirstTwoField (I := I) (M := M) (s := r) g
          (MultilinearSection.domDomCongr (𝕜 := Real) (F := E) (IB := I)
            (E := TangentSpace I) (∞ : WithTop ℕ∞) σ
            (MultilinearSection.product (𝕜 := Real) (F := E) (IB := I)
              (E := TangentSpace I) (n := (∞ : WithTop ℕ∞))
              (s := a) (q := b) A B)) x) ≤
      (Module.finrank Real E : Real) ^ (r + 2) *
        (TensorInner.FiberMetric.normSq0S (I := I) g x a (A x) * TensorInner.FiberMetric.normSq0S (I := I) g x b (B x)) := by
  classical
  obtain ⟨basis, hON⟩ := rem_onFrame (I := I) g x
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x)))) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON
  let W : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (r + 2) :=
    MultilinearSection.domDomCongr (𝕜 := Real) (F := E) (IB := I)
      (E := TangentSpace I) (∞ : WithTop ℕ∞) σ
      (MultilinearSection.product (𝕜 := Real) (F := E) (IB := I)
        (E := TangentSpace I) (n := (∞ : WithTop ℕ∞))
        (s := a) (q := b) A B)
  rw [show metricTraceFirstTwoField (I := I) (M := M) (s := r) g W x =
      metricTraceFirstTwo0STensor (I := I) g (W x) from rfl]
  have htr := traceNormSq_le (I := I) (s := r) g x (W x)
  have hcongr :
      TensorInner.FiberMetric.normSq0S (I := I) g x (r + 2) (W x) =
        TensorInner.FiberMetric.normSq0S (I := I) g x (a + b)
          (MultilinearSection.product (𝕜 := Real) (F := E) (IB := I)
            (E := TangentSpace I) (n := (∞ : WithTop ℕ∞))
            (s := a) (q := b) A B x) := by
    change TensorInner.FiberMetric.normSq0S (I := I) g x (r + 2)
        (ContinuousMultilinearMap.domDomCongr σ
          (MultilinearSection.product (𝕜 := Real) (F := E) (IB := I)
            (E := TangentSpace I) (n := (∞ : WithTop ℕ∞))
            (s := a) (q := b) A B x)) = _
    exact TensorInner.Estimates.normSq0S_domDomCongr (I := I) g x basis hinv σ
      (MultilinearSection.product (𝕜 := Real) (F := E) (IB := I)
        (E := TangentSpace I) (n := (∞ : WithTop ℕ∞))
        (s := a) (q := b) A B x)
  have hprod :
      TensorInner.FiberMetric.normSq0S (I := I) g x (a + b)
          (MultilinearSection.product (𝕜 := Real) (F := E) (IB := I)
            (E := TangentSpace I) (n := (∞ : WithTop ℕ∞))
            (s := a) (q := b) A B x) =
        TensorInner.FiberMetric.normSq0S (I := I) g x a (A x) * TensorInner.FiberMetric.normSq0S (I := I) g x b (B x) :=
    TensorInner.Estimates.normSq0S_product (I := I) g x basis hinv A B
  rw [hcongr, hprod] at htr
  exact htr

section SlabBound

variable [CompactSpace M]

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem exists_normSq_bound_on_slab {a c : ℝ} {s : ℕ}
    (g : ℝ → SmoothRiemannianMetric I M)
    (A : ℝ → (x : M) → Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (hA : ContinuousOn (fun p : ℝ × M => TensorInner.FiberMetric.normSq0S (I := I) (g p.1) p.2 s (A p.1 p.2))
      (Set.Icc a c ×ˢ (Set.univ : Set M))) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Set.Icc a c, ∀ x : M, TensorInner.FiberMetric.normSq0S (I := I) (g t) x s (A t x) ≤ B := by
  obtain ⟨B, hB0, hB⟩ :=
    DifferentialGeometry.Topology.exists_abs_bound_on_compact_slab (M := M)
      (fun t x => TensorInner.FiberMetric.normSq0S (I := I) (g t) x s (A t x)) hA
  exact ⟨B, hB0, fun t ht x => (le_abs_self _).trans (hB t ht x)⟩

end SlabBound

end DifferentialGeometry.Geometry
