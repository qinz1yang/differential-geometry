module

public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.TraceBound
public import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.TensorProductNorm
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
public import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative
import all DifferentialGeometry.Geometry.TensorField.Defs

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

section Lowering

variable {x : M}

omit [FiniteDimensional ℝ E] in
private theorem tensor0S_one_apply_add
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (X Y : TangentSpace I x) :
    α (fun _ : Fin 1 => X + Y) =
      α (fun _ : Fin 1 => X) + α (fun _ : Fin 1 => Y) := by
  let base : Fin 1 -> TangentSpace I x := fun _ => 0
  have h := α.map_update_add base (0 : Fin 1) X Y
  have hleft :
      Function.update base (0 : Fin 1) (X + Y) =
        (fun _ : Fin 1 => X + Y) := by
    funext i
    fin_cases i
    simp [base]
  have hX :
      Function.update base (0 : Fin 1) X =
        (fun _ : Fin 1 => X) := by
    funext i
    fin_cases i
    simp [base]
  have hY :
      Function.update base (0 : Fin 1) Y =
        (fun _ : Fin 1 => Y) := by
    funext i
    fin_cases i
    simp [base]
  rw [← hleft, ← hX, ← hY]
  exact h

omit [FiniteDimensional ℝ E] in
private theorem tensor0S_one_apply_smul
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (c : Real) (X : TangentSpace I x) :
    α (fun _ : Fin 1 => c • X) =
      c • α (fun _ : Fin 1 => X) := by
  let base : Fin 1 -> TangentSpace I x := fun _ => 0
  have h := α.map_update_smul base (0 : Fin 1) c X
  have hleft :
      Function.update base (0 : Fin 1) (c • X) =
        (fun _ : Fin 1 => c • X) := by
    funext i
    fin_cases i
    simp [base]
  have hX :
      Function.update base (0 : Fin 1) X =
        (fun _ : Fin 1 => X) := by
    funext i
    fin_cases i
    simp [base]
  rw [← hleft, ← hX]
  exact h

noncomputable def bilinearCovectorCompSlot
    (A :
      TangentSpace I x →L[Real]
        TangentSpace I x →L[Real] TangentSpace I x)
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (X : TangentSpace I x) :
    TangentSpace I x →L[Real] Real :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => α (fun _ : Fin 1 => (A Y) X)
      map_add' := by
        intro Y Z
        change α (fun _ : Fin 1 => (A (Y + Z)) X) =
          α (fun _ : Fin 1 => (A Y) X) + α (fun _ : Fin 1 => (A Z) X)
        rw [map_add]
        exact tensor0S_one_apply_add (I := I) α ((A Y) X) ((A Z) X)
      map_smul' := by
        intro c Y
        change α (fun _ : Fin 1 => (A (c • Y)) X) =
          c • α (fun _ : Fin 1 => (A Y) X)
        rw [map_smul]
        exact tensor0S_one_apply_smul (I := I) α c ((A Y) X) }

noncomputable def bilinearCovectorComp
    (A :
      TangentSpace I x →L[Real]
        TangentSpace I x →L[Real] TangentSpace I x)
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x :=
  (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).symm
    (ContinuousLinearMap.uncurryLeft
      (𝕜 := Real) (n := 1) (Ei := fun _ : Fin 2 => TangentSpace I x) (G := Real)
      (LinearMap.toContinuousLinearMap
        { toFun := fun X =>
            (continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).symm
              (bilinearCovectorCompSlot (I := I) A α X)
          map_add' := by
            intro X Y
            apply (continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).injective
            ext Z
            change α (fun _ : Fin 1 => (A Z) (X + Y)) =
              α (fun _ : Fin 1 => (A Z) X) + α (fun _ : Fin 1 => (A Z) Y)
            rw [map_add]
            exact tensor0S_one_apply_add (I := I) α ((A Z) X) ((A Z) Y)
          map_smul' := by
            intro c X
            apply (continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).injective
            ext Z
            change α (fun _ : Fin 1 => (A Z) (c • X)) =
              c • α (fun _ : Fin 1 => (A Z) X)
            rw [map_smul]
            exact tensor0S_one_apply_smul (I := I) α c ((A Z) X) }))

@[simp]
theorem bilinearCovectorComp_apply
    (A :
      TangentSpace I x →L[Real]
        TangentSpace I x →L[Real] TangentSpace I x)
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (v : Fin 2 -> TangentSpace I x) :
    Tensor0SSpace.eval (bilinearCovectorComp (I := I) A α) v =
      Tensor0SSpace.eval α (fun _ : Fin 1 => (A (v 1)) (v 0)) := by
  unfold bilinearCovectorComp Tensor0SSpace.eval
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [ContinuousLinearMap.uncurryLeft_apply]
  change
    ((continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).symm
        (bilinearCovectorCompSlot (I := I) A α (v 0))) (fun i : Fin 1 => v i.succ) =
      α (fun _ : Fin 1 => (A (v 1)) (v 0))
  have htail : (fun i : Fin 1 => v i.succ) = fun _ : Fin 1 => v 1 := by
    funext i
    fin_cases i
    rfl
  rw [htail]
  rfl

theorem bilinearCovectorComp_apply_slots
    (A :
      TangentSpace I x →L[Real]
        TangentSpace I x →L[Real] TangentSpace I x)
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (X Y : TangentSpace I x) :
    Tensor0SSpace.eval (bilinearCovectorComp (I := I) A α)
        (fun q : Fin 2 => if q = 0 then X else Y) =
      Tensor0SSpace.eval α (fun _ : Fin 1 => (A Y) X) := by
  rw [bilinearCovectorComp_apply]
  simp

def bilinearToTensor
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x) :
    TensorRSSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 2 x :=
  LinearMap.toContinuousLinearMap
    { toFun := fun α => bilinearCovectorComp (I := I) A α
      map_add' := by
        intro α β
        apply ContinuousMultilinearMap.ext
        intro v
        change Tensor0SSpace.eval (bilinearCovectorComp (I := I) A (α + β)) v =
          Tensor0SSpace.eval
            (bilinearCovectorComp (I := I) A α + bilinearCovectorComp (I := I) A β) v
        rw [bilinearCovectorComp_apply]
        change Tensor0SSpace.eval (α + β) (fun _ : Fin 1 => (A (v 1)) (v 0)) = _
        rw [Tensor0SSpace.eval_add]
        rw [Tensor0SSpace.eval_add, bilinearCovectorComp_apply,
          bilinearCovectorComp_apply]
      map_smul' := by
        intro c α
        apply ContinuousMultilinearMap.ext
        intro v
        change Tensor0SSpace.eval (bilinearCovectorComp (I := I) A (c • α)) v =
          Tensor0SSpace.eval (c • bilinearCovectorComp (I := I) A α) v
        rw [bilinearCovectorComp_apply]
        change Tensor0SSpace.eval (c • α) (fun _ : Fin 1 => (A (v 1)) (v 0)) = _
        rw [Tensor0SSpace.eval_smul]
        rw [Tensor0SSpace.eval_smul, bilinearCovectorComp_apply] }

@[simp]
theorem bilinearToTensor_apply
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x)
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (v : Fin 2 -> TangentSpace I x) :
    Tensor0SSpace.eval (bilinearToTensor (I := I) A α) v =
      Tensor0SSpace.eval α (fun _ : Fin 1 => (A (v 1)) (v 0)) := by
  change Tensor0SSpace.eval (bilinearCovectorComp (I := I) A α) v = _
  rw [bilinearCovectorComp_apply]

def lowerBilinOut (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x :=
  (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 3 x).symm
    (ContinuousLinearMap.uncurryLeft (𝕜 := Real) (n := 2)
      (Ei := fun _ : Fin 3 => TangentSpace I x) (G := Real)
      (LinearMap.toContinuousLinearMap
        { toFun := fun W =>
            tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x
              (bilinearToTensor (I := I) A
                ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x).symm
                  (ContinuousMultilinearMap.curryLeft
                    (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x q) W)))
          map_add' := by
            intro W₁ W₂
            rw [map_add, map_add, map_add, map_add]
          map_smul' := by
            intro c W
            rw [map_smul, map_smul, map_smul, map_smul, RingHom.id_apply] }))

private theorem lowerBilinOut_apply
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x)
    (w : Fin 3 -> TangentSpace I x) :
    Tensor0SSpace.eval (lowerBilinOut (I := I) q A) w =
      Tensor0SSpace.eval q
        (fun a : Fin 2 => if a = 0 then w 0 else (A (w 2)) (w 1)) := by
  have h : Tensor0SSpace.eval (lowerBilinOut (I := I) q A) w =
      Tensor0SSpace.eval
        (bilinearToTensor (I := I) A
          ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x).symm
            (ContinuousMultilinearMap.curryLeft
              (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x q) (w 0))))
        (Fin.tail w) := by
    unfold lowerBilinOut Tensor0SSpace.eval
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.uncurryLeft_apply]
    rw [LinearMap.coe_toContinuousLinearMap']
    rfl
  rw [h, bilinearToTensor_apply, Tensor0SSpace.eval_fiber_equiv_symm,
    ContinuousMultilinearMap.curryLeft_apply]
  change Tensor0SSpace.eval q
      (Fin.cons (w 0) (fun x_1 => (A (Fin.tail w 1)) (Fin.tail w 0))) = _
  congr 1
  funext a
  fin_cases a <;> simp [Fin.tail]

def lowerStdPerm : Equiv.Perm (Fin 3) where
  toFun i := if i = 0 then 2 else if i = 1 then 0 else 1
  invFun i := if i = 0 then 1 else if i = 1 then 2 else 0
  left_inv i := by fin_cases i <;> simp
  right_inv i := by fin_cases i <;> simp

def lowerBilin (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x :=
  Tensor0SSpace.domDomCongr
    (lowerBilinOut (I := I)
      (Tensor0SSpace.domDomCongr q (Equiv.swap (0 : Fin 2) 1)) A)
    lowerStdPerm

theorem lowerBilin_apply
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x)
    (v : Fin 3 -> TangentSpace I x) :
    Tensor0SSpace.eval (lowerBilin (I := I) q A) v =
      Tensor0SSpace.eval q
        (fun a : Fin 2 => if a = 0 then (A (v 1)) (v 0) else v 2) := by
  have h : Tensor0SSpace.eval (lowerBilin (I := I) q A) v =
      Tensor0SSpace.eval
        (lowerBilinOut (I := I)
          (Tensor0SSpace.domDomCongr q (Equiv.swap (0 : Fin 2) 1)) A)
        (fun i : Fin 3 => v (lowerStdPerm i)) := rfl
  rw [h, lowerBilinOut_apply]
  rw [Tensor0SSpace.eval_domDomCongr]
  congr 1
  funext a
  fin_cases a <;> simp [lowerStdPerm]

end Lowering

section Expansion

variable {x : M}

omit [FiniteDimensional ℝ E] in
theorem tensor02_expand {ι : Type*} [Fintype ι]
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (b : Module.Basis ι Real (TangentSpace I x)) (W Z : TangentSpace I x) :
    q (fun a : Fin 2 => if a = 0 then W else Z) =
      ∑ k, b.repr W k * q (fun a : Fin 2 => if a = 0 then b k else Z) := by
  classical
  set m : Fin 2 -> TangentSpace I x := fun a => if a = 0 then W else Z with hm
  have hupd : ∀ W' : TangentSpace I x,
      Function.update m 0 W' = (fun a : Fin 2 => if a = 0 then W' else Z) := by
    intro W'
    funext a
    fin_cases a <;> simp [hm]
  have hW : (∑ k, b.repr W k • b k) = W := b.sum_repr W
  calc q (fun a : Fin 2 => if a = 0 then W else Z)
      = q (Function.update m 0 (∑ k, b.repr W k • b k)) := by rw [hupd, hW]
    _ = ∑ k, q (Function.update m 0 (b.repr W k • b k)) :=
        q.toMultilinearMap.map_update_sum Finset.univ 0 (fun k => b.repr W k • b k) m
    _ = ∑ k, b.repr W k * q (fun a : Fin 2 => if a = 0 then b k else Z) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [q.map_update_smul, hupd, smul_eq_mul]

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
theorem bilin_expand {ι : Type*} [Fintype ι]
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x)
    (b : Module.Basis ι Real (TangentSpace I x)) (X Y : TangentSpace I x) :
    (A Y) X = ∑ j, ∑ i, (b.repr Y j * b.repr X i) • (A (b j)) (b i) := by
  classical
  have hY : (∑ j, b.repr Y j • b j) = Y := b.sum_repr Y
  have hX : (∑ i, b.repr X i • b i) = X := b.sum_repr X
  have step1 : (A Y) X = ∑ j, b.repr Y j • ((A (b j)) X) := by
    conv_lhs => rw [← hY]
    simp only [map_sum, map_smul, sum_apply,
      smul_apply]
  have step2 : ∀ j : ι, (A (b j)) X = ∑ i, b.repr X i • (A (b j)) (b i) := by
    intro j
    conv_lhs => rw [← hX]
    simp only [map_sum, map_smul]
  rw [step1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [step2 j, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]

end Expansion

end DifferentialGeometry.Tensor0SBundle

end

noncomputable section

namespace DifferentialGeometry.Tensor0SBundle

open Bundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

section Lowering

variable {x : M}

omit [FiniteDimensional ℝ E] in
private theorem tensor02_add_left
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (u₁ u₂ Z : TangentSpace I x) :
    Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then u₁ + u₂ else Z) =
      Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then u₁ else Z) +
        Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then u₂ else Z) := by
  classical
  set m : Fin 2 -> TangentSpace I x := fun a => if a = 0 then u₁ else Z with hm
  have hupd : ∀ u : TangentSpace I x,
      Function.update m 0 u = (fun a : Fin 2 => if a = 0 then u else Z) := by
    intro u
    funext a
    fin_cases a <;> simp [hm]
  rw [Tensor0SSpace.eval_eq, Tensor0SSpace.eval_eq, Tensor0SSpace.eval_eq]
  calc q (fun a : Fin 2 => if a = 0 then u₁ + u₂ else Z)
      = q (Function.update m 0 (u₁ + u₂)) := by rw [hupd]
    _ = q (Function.update m 0 u₁) + q (Function.update m 0 u₂) := q.map_update_add m 0 u₁ u₂
    _ = q (fun a : Fin 2 => if a = 0 then u₁ else Z) +
          q (fun a : Fin 2 => if a = 0 then u₂ else Z) := by rw [hupd, hupd]

omit [FiniteDimensional ℝ E] in
private theorem tensor02_smul_left
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (c : Real) (u Z : TangentSpace I x) :
    Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then c • u else Z) =
      c * Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then u else Z) := by
  classical
  set m : Fin 2 -> TangentSpace I x := fun a => if a = 0 then u else Z with hm
  have hupd : ∀ u' : TangentSpace I x,
      Function.update m 0 u' = (fun a : Fin 2 => if a = 0 then u' else Z) := by
    intro u'
    funext a
    fin_cases a <;> simp [hm]
  rw [Tensor0SSpace.eval_eq, Tensor0SSpace.eval_eq]
  calc q (fun a : Fin 2 => if a = 0 then c • u else Z)
      = q (Function.update m 0 (c • u)) := by rw [hupd]
    _ = c • q (Function.update m 0 u) := q.map_update_smul m 0 c u
    _ = c * q (fun a : Fin 2 => if a = 0 then u else Z) := by rw [hupd, smul_eq_mul]

private theorem lowerBilin_add
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A B : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x) :
    lowerBilin (I := I) q (A + B) =
      lowerBilin (I := I) q A + lowerBilin (I := I) q B := by
  apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 3 x).injective
  apply ContinuousMultilinearMap.ext
  intro v
  change Tensor0SSpace.eval (lowerBilin (I := I) q (A + B)) v =
    Tensor0SSpace.eval (lowerBilin (I := I) q A + lowerBilin (I := I) q B) v
  rw [Tensor0SSpace.eval_add, lowerBilin_apply, lowerBilin_apply, lowerBilin_apply]
  have hAB : ((A + B) (v 1)) (v 0) = (A (v 1)) (v 0) + (B (v 1)) (v 0) := rfl
  rw [hAB, tensor02_add_left]

private theorem lowerBilin_smul
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (c : Real)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x) :
    lowerBilin (I := I) q (c • A) = c • lowerBilin (I := I) q A := by
  apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 3 x).injective
  apply ContinuousMultilinearMap.ext
  intro v
  change Tensor0SSpace.eval (lowerBilin (I := I) q (c • A)) v =
    Tensor0SSpace.eval (c • lowerBilin (I := I) q A) v
  rw [Tensor0SSpace.eval_smul, lowerBilin_apply, lowerBilin_apply]
  have hA : ((c • A) (v 1)) (v 0) = c • ((A (v 1)) (v 0)) := rfl
  rw [hA, tensor02_smul_left, smul_eq_mul]

def lowerTriOut
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
  ContinuousLinearMap.uncurryLeft (𝕜 := Real) (n := 3)
    (Ei := fun _ : Fin 4 => TangentSpace I x) (G := Real)
    (LinearMap.toContinuousLinearMap
      { toFun := fun X =>
          (lowerBilin (I := I) q (A X) :
            ContinuousMultilinearMap Real (fun _ : Fin 3 => TangentSpace I x) Real)
        map_add' := by
          intro X₁ X₂
          rw [map_add]
          exact lowerBilin_add (I := I) q (A X₁) (A X₂)
        map_smul' := by
          intro c X
          rw [map_smul]
          exact lowerBilin_smul (I := I) q c (A X) })

private theorem lowerTriOut_apply
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x)
    (w : Fin 4 -> TangentSpace I x) :
    Tensor0SSpace.eval (lowerTriOut (I := I) q A) w =
      Tensor0SSpace.eval q
        (fun a : Fin 2 => if a = 0 then ((A (w 0)) (w 2)) (w 1) else w 3) := by
  have h : Tensor0SSpace.eval (lowerTriOut (I := I) q A) w =
      Tensor0SSpace.eval (lowerBilin (I := I) q (A (w 0))) (Fin.tail w) := by
    rfl
  rw [h, lowerBilin_apply]
  congr 1

def lowerTri
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
  ContinuousMultilinearMap.domDomCongr (Equiv.swap (1 : Fin 4) 2)
    (lowerTriOut (I := I) q A)

theorem lowerTri_apply
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x)
    (v : Fin 4 -> TangentSpace I x) :
    Tensor0SSpace.eval (lowerTri (I := I) q A) v =
      Tensor0SSpace.eval q
        (fun a : Fin 2 => if a = 0 then ((A (v 0)) (v 1)) (v 2) else v 3) := by
  have h : Tensor0SSpace.eval (lowerTri (I := I) q A) v =
      Tensor0SSpace.eval (lowerTriOut (I := I) q A)
        (fun i : Fin 4 => v (Equiv.swap (1 : Fin 4) 2 i)) := rfl
  rw [h, lowerTriOut_apply]
  congr 1

end Lowering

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
  rw [← TangentMetricData.inner_eq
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

end
