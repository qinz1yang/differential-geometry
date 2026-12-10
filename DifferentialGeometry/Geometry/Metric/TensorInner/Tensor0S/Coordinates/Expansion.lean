module

public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import DifferentialGeometry.Geometry.TensorField.Algebra.Product
public import DifferentialGeometry.Analysis.InnerProductSpace.PositiveTrace
public import DifferentialGeometry.Analysis.InnerProductSpace.HilbertSchmidt

public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates


noncomputable section

open scoped Manifold ContDiff BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem sum_fin_two_fun {Idx : Type*} [Fintype Idx]
    {α : Type*} [AddCommMonoid α]
    (F : (Fin 2 -> Idx) -> α) :
    (∑ I0 : Fin 2 -> Idx, F I0) =
      ∑ i : Idx, ∑ j : Idx, F (fun a : Fin 2 => if a = 0 then i else j) := by
  classical
  rw [Fintype.sum_equiv (finTwoArrowEquiv Idx) F
    (fun p : Idx × Idx => F (fun a : Fin 2 => if a = 0 then p.1 else p.2))]
  · rw [Fintype.sum_prod_type]
  · intro I0
    congr
    funext a
    fin_cases a <;> simp [finTwoArrowEquiv]

theorem sum_fin_succ_fun {Idx : Type*} [Fintype Idx]
    {α : Type*} [AddCommMonoid α] (s : Nat)
    (F : (Fin (s + 1) -> Idx) -> α) :
    (∑ I0 : Fin (s + 1) -> Idx, F I0) =
      ∑ i : Idx, ∑ tail : Fin s -> Idx, F (Fin.cons i tail) := by
  classical
  rw [Fintype.sum_equiv
    (Fin.consEquiv (fun _ : Fin (s + 1) => Idx)).symm
    F (fun p : Idx × (Fin s -> Idx) => F (Fin.cons p.1 p.2))]
  · rw [Fintype.sum_prod_type]
  · intro I0
    congr 1
    exact (Fin.cons_self_tail I0).symm

theorem sum_fin_one_fun {Idx : Type*} [Fintype Idx]
    {α : Type*} [AddCommMonoid α]
    (F : (Fin 1 -> Idx) -> α) :
    (∑ I0 : Fin 1 -> Idx, F I0) =
      ∑ i : Idx, F (fun _ : Fin 1 => i) := by
  classical
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Idx)
    F (fun i : Idx => F (fun _ : Fin 1 => i))]
  intro I0
  congr 1
  funext a
  simpa [Equiv.funUnique] using congrArg I0 (Subsingleton.elim a (0 : Fin 1))

theorem sum_fin_three_eq_nested_sum {A : Type*} [Fintype A]
    {B : Type*} [AddCommMonoid B] (F : (Fin 3 -> A) -> B) :
    (∑ slots : Fin 3 -> A, F slots) =
      ∑ a, ∑ b, ∑ c, F ![a, b, c] := by
  rw [Coordinates.sum_fin_succ_fun 2]
  apply Finset.sum_congr rfl
  intro a _
  rw [Coordinates.sum_fin_succ_fun 1]
  apply Finset.sum_congr rfl
  intro b _
  rw [Coordinates.sum_fin_one_fun]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] in
theorem basis_repr_eq_sum_inv_inner
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (Z : TangentSpace I x) (i : Idx) :
    basis.repr Z i =
      ∑ j : Idx, gInv i j * g.inner x Z (basis j) := by
  classical
  let Z' : TangentSpace I x :=
    ∑ i : Idx, (∑ j : Idx, gInv i j * g.inner x Z (basis j)) • basis i
  have hZ : Z = Z' := by
    apply TensorInner.Cotangent.eq_of_inner_basis_eq (I := I) g x basis
    intro l
    calc
      g.inner x Z (basis l)
          = ∑ j : Idx, (if l = j then 1 else 0) *
              g.inner x Z (basis j) := by
            simp
      _ = ∑ j : Idx,
            (∑ i : Idx, g.inner x (basis l) (basis i) * gInv i j) *
              g.inner x Z (basis j) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [(hinv l j).2]
      _ = ∑ i : Idx,
            (∑ j : Idx, gInv i j * g.inner x Z (basis j)) *
              g.inner x (basis i) (basis l) := by
            calc
              (∑ j : Idx,
                  (∑ i : Idx, g.inner x (basis l) (basis i) * gInv i j) *
                    g.inner x Z (basis j))
                  = ∑ j : Idx, ∑ i : Idx,
                      (g.inner x (basis l) (basis i) * gInv i j) *
                        g.inner x Z (basis j) := by
                      apply Finset.sum_congr rfl
                      intro j _
                      rw [Finset.sum_mul]
              _ = ∑ i : Idx, ∑ j : Idx,
                      (g.inner x (basis l) (basis i) * gInv i j) *
                        g.inner x Z (basis j) := by
                      rw [Finset.sum_comm]
              _ = ∑ i : Idx,
                    (∑ j : Idx, gInv i j * g.inner x Z (basis j)) *
                      g.inner x (basis i) (basis l) := by
                      apply Finset.sum_congr rfl
                      intro i _
                      rw [Finset.sum_mul]
                      apply Finset.sum_congr rfl
                      intro j _
                      rw [g.symm x (basis l) (basis i)]
                      ring
      _ = g.inner x Z' (basis l) := by
            simp [Z', map_sum]
  calc
    basis.repr Z i = basis.repr Z' i := by rw [hZ]
    _ = ∑ j : Idx, gInv i j * g.inner x Z (basis j) := by
      change
        basis.repr
            (∑ i : Idx, (∑ j : Idx, gInv i j * g.inner x Z (basis j)) • basis i) i =
          ∑ j : Idx, gInv i j * g.inner x Z (basis j)
      rw [map_sum]
      rw [show
          (∑ x_1 : Idx,
              basis.repr
                ((∑ j : Idx, gInv x_1 j * g.inner x Z (basis j)) • basis x_1)) i =
          ∑ x_1 : Idx,
              (basis.repr
                ((∑ j : Idx, gInv x_1 j * g.inner x Z (basis j)) • basis x_1)) i by
        simp]
      simp only [map_smul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hi
        simp at hi

omit [FiniteDimensional ℝ E] in
theorem linearMap_trace_eq_sum_inv_inner_apply
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (A : TangentSpace I x →ₗ[Real] TangentSpace I x) :
    LinearMap.trace Real (TangentSpace I x) A =
      ∑ i : Idx, ∑ j : Idx, gInv i j * g.inner x (A (basis i)) (basis j) := by
  classical
  let cd : InnerProductSpace.Core Real (TangentSpace I x) :=
    g.toRiemannianMetric.toCore x
  let : FiniteDimensional Real (TangentSpace I x) := basis.finiteDimensional_of_finite
  have hc : ContinuousAt (fun v : TangentSpace I x => cd.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt x
  have hbnd : Bornology.IsVonNBounded Real {v : TangentSpace I x |
      RCLike.re (cd.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded x
  let : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let : InnerProductSpace Real (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  let A' : TangentSpace I x →L[Real] TangentSpace I x := A.toContinuousLinearMap
  have hInnerV : ∀ u v : TangentSpace I x, Inner.inner Real u v = g.inner x u v := by
    intro u v
    change cd.inner u v = g.inner x u v
    rfl
  have hInv : ∀ i j : Idx,
      ∑ k : Idx, gInv i k * Inner.inner Real (basis k) (basis j) =
        if i = j then 1 else 0 := by
    intro i j
    have h := (hinv i j).1
    simpa [hInnerV] using h
  have hHS := ContinuousLinearMap.hilbertSchmidtInner_eq_sum_invGram
    basis gInv hInv A' (ContinuousLinearMap.id Real (TangentSpace I x))
  have hL : ContinuousLinearMap.hilbertSchmidtInner A'
      (ContinuousLinearMap.id Real (TangentSpace I x)) =
      LinearMap.trace Real (TangentSpace I x) A := by
    rw [ContinuousLinearMap.hilbertSchmidtInner_eq_sum
      (stdOrthonormalBasis Real (TangentSpace I x))]
    rw [LinearMap.trace_eq_sum_inner A
      (stdOrthonormalBasis Real (TangentSpace I x))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ContinuousLinearMap.id_apply]
    exact real_inner_comm (stdOrthonormalBasis Real (TangentSpace I x) i)
      (A (stdOrthonormalBasis Real (TangentSpace I x) i))
  calc
    LinearMap.trace Real (TangentSpace I x) A =
        ContinuousLinearMap.hilbertSchmidtInner A'
          (ContinuousLinearMap.id Real (TangentSpace I x)) := hL.symm
    _ = ∑ i : Idx, ∑ j : Idx,
          gInv i j * Inner.inner Real
            (A' (basis i)) ((ContinuousLinearMap.id Real (TangentSpace I x)) (basis j)) := hHS
    _ = ∑ i : Idx, ∑ j : Idx,
          gInv i j * g.inner x (A (basis i)) (basis j) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [ContinuousLinearMap.id_apply, hInnerV]
      rfl

theorem linearMap_trace_nonneg_of_metric_inner_apply_self_nonneg
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : TangentSpace I x →ₗ[Real] TangentSpace I x)
    (hA : ∀ v : TangentSpace I x, 0 <= g.inner x (A v) v) :
    0 <= LinearMap.trace Real (TangentSpace I x) A := by
  classical
  let D := (TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  refine LinearMap.trace_nonneg_of_inner_apply_self_nonneg A (fun v => ?_)
  have hinner : Inner.inner Real (A v) v = g.inner x (A v) v := by
    change D.inner (A v) v = g.inner x (A v) v
    rfl
  rw [hinner]
  exact hA v

private theorem homFlatLinear_eq_sum_invGram
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {W : Type*} [AddCommGroup W] [Module Real W]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (D : MetricFiberData W)
    (A B : TangentSpace I x →ₗ[Real] W) :
    MetricFiberData.homFlatLinear (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D A B =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * D.inner (A (basis i)) (B (basis j)) := by
  classical
  let DV := (TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let cd : InnerProductSpace.Core Real (TangentSpace I x) := DV.toCore
  have hc : ContinuousAt (fun v : TangentSpace I x => cd.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt x
  have hbnd : Bornology.IsVonNBounded Real {v : TangentSpace I x |
      RCLike.re (cd.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded x
  let : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let : InnerProductSpace Real (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  let : InnerProductSpace.Core Real W := D.toCore
  let : NormedAddCommGroup W :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real W _ _ _ D.toCore
  let : InnerProductSpace Real W :=
    @InnerProductSpace.ofCore Real W _ _ _ D.toCore.toCore
  let A' : TangentSpace I x →L[Real] W := A.toContinuousLinearMap
  let B' : TangentSpace I x →L[Real] W := B.toContinuousLinearMap
  have hInnerV : ∀ u v : TangentSpace I x, Inner.inner Real u v = g.inner x u v := by
    intro u v
    change DV.inner u v = g.inner x u v
    rfl
  have hInv : ∀ i j : Idx,
      ∑ k : Idx, gInv i k * Inner.inner Real (basis k) (basis j) =
        if i = j then 1 else 0 := by
    intro i j
    have h := (hinv i j).1
    simpa [hInnerV] using h
  have hHS := ContinuousLinearMap.hilbertSchmidtInner_eq_sum_invGram
    basis gInv hInv A' B'
  have hL : ContinuousLinearMap.hilbertSchmidtInner A' B' =
      MetricFiberData.homFlatLinear DV D A B := by
    change ContinuousLinearMap.hilbertSchmidtInner A' B' =
      LinearMap.trace Real (TangentSpace I x) ((DV.adjoint D A).comp B)
    rw [ContinuousLinearMap.hilbertSchmidtInner_eq_sum
      (stdOrthonormalBasis Real (TangentSpace I x))]
    rw [LinearMap.trace_eq_sum_inner _
      (stdOrthonormalBasis Real (TangentSpace I x))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [LinearMap.comp_apply]
    rw [← real_inner_comm (stdOrthonormalBasis Real (TangentSpace I x) i)
      (DV.adjoint D A (B (stdOrthonormalBasis Real (TangentSpace I x) i)))]
    change Inner.inner Real (A (stdOrthonormalBasis Real (TangentSpace I x) i))
        (B (stdOrthonormalBasis Real (TangentSpace I x) i)) =
      Inner.inner Real
        (DV.adjoint D A (B (stdOrthonormalBasis Real (TangentSpace I x) i)))
        (stdOrthonormalBasis Real (TangentSpace I x) i)
    rw [MetricFiberData.toCore_inner D]
    rw [show Inner.inner Real
        (DV.adjoint D A (B (stdOrthonormalBasis Real (TangentSpace I x) i)))
        (stdOrthonormalBasis Real (TangentSpace I x) i) =
        DV.inner (DV.adjoint D A (B (stdOrthonormalBasis Real (TangentSpace I x) i)))
          (stdOrthonormalBasis Real (TangentSpace I x) i) from rfl]
    rw [MetricFiberData.adjoint_inner]
    exact D.symm _ _
  calc
    MetricFiberData.homFlatLinear (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D A B =
        ContinuousLinearMap.hilbertSchmidtInner A' B' := hL.symm
    _ = ∑ i : Idx, ∑ j : Idx,
          gInv i j * Inner.inner Real (A' (basis i)) (B' (basis j)) := hHS
    _ = ∑ i : Idx, ∑ j : Idx,
          gInv i j * D.inner (A (basis i)) (B (basis j)) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [MetricFiberData.toCore_inner D]
      rfl

theorem hom_normSq_eq_basis
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {W : Type*} [AddCommGroup W] [Module Real W]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (D : MetricFiberData W)
    (A : TangentSpace I x →ₗ[Real] W) :
    MetricFiberData.homFlatLinear (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D A A =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * D.inner (A (basis i)) (A (basis j)) := by
  exact homFlatLinear_eq_sum_invGram (I := I) g x basis gInv hinv D A A

theorem hom_inner_eq_basis
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {W : Type*} [AddCommGroup W] [Module Real W]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (D : MetricFiberData W)
    (A B : TangentSpace I x →ₗ[Real] W) :
    MetricFiberData.homFlatLinear (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D A B =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * D.inner (A (basis i)) (B (basis j)) := by
  exact homFlatLinear_eq_sum_invGram (I := I) g x basis gInv hinv D A B

theorem homCLM_normSq_eq_basis
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {W : Type*} [AddCommGroup W] [Module Real W] [TopologicalSpace W]
    (hTopAdd : IsTopologicalAddGroup W) (hContSMul : ContinuousSMul Real W)
    [FiniteDimensional Real W]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (D : MetricFiberData W)
    (A : TangentSpace I x →L[Real] W) :
    (@MetricFiberData.homCLM
      (TangentSpace I x) W
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
        inferInstance
      inferInstance inferInstance inferInstance hTopAdd hContSMul inferInstance
      (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D).flat A A =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * D.inner (A (basis i)) (A (basis j)) := by
  exact hom_normSq_eq_basis (I := I) g x basis gInv hinv D A.toLinearMap

theorem homCLM_inner_eq_basis
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {W : Type*} [AddCommGroup W] [Module Real W] [TopologicalSpace W]
    (hTopAdd : IsTopologicalAddGroup W) (hContSMul : ContinuousSMul Real W)
    [FiniteDimensional Real W]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (D : MetricFiberData W)
    (A B : TangentSpace I x →L[Real] W) :
    (@MetricFiberData.homCLM
      (TangentSpace I x) W
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
        inferInstance
      inferInstance inferInstance inferInstance hTopAdd hContSMul inferInstance
      (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D).flat A B =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * D.inner (A (basis i)) (B (basis j)) := by
  exact hom_inner_eq_basis (I := I) g x basis gInv hinv D A.toLinearMap B.toLinearMap

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem tensor0S_curry_one_apply
    [IsManifold I 1 M]
    {x : M} (A : TensorField.Tensor0SSpace 2 I x)
    (X Y : TangentSpace I x) :
    (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x A X)
        (fun _ : Fin 1 => Y) =
      A (fun a : Fin 2 => if a = 0 then X else Y) := by
  change
    (((continuousMultilinearCurryLeftEquiv Real
        (fun _ : Fin (1 + 1) => TangentSpace I x) Real)
        ((TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) (1 + 1) x) A)
        X)
        (fun _ : Fin 1 => Y)) =
      ((TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) (1 + 1) x) A)
        (fun a : Fin 2 => if a = 0 then X else Y)
  rw [continuousMultilinearCurryLeftEquiv_apply]
  congr 1
  funext a
  fin_cases a <;> simp [Fin.cons_zero]

omit [FiniteDimensional ℝ E] in
theorem tensor0S_curry_apply_cons
    {x : M} (s : Nat) (A : TensorField.Tensor0SSpace (s + 1) I x)
    (X : TangentSpace I x) (tail : Fin s -> TangentSpace I x) :
    (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x A X) tail =
      A (Fin.cons X tail) := by
  change
    (((continuousMultilinearCurryLeftEquiv Real
        (fun _ : Fin (s + 1) => TangentSpace I x) Real)
        ((TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) (s + 1) x) A)
        X)
        tail) =
      ((TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) (s + 1) x) A)
        (Fin.cons X tail)
  rw [continuousMultilinearCurryLeftEquiv_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem coordInner0S_zero_eq
    {Idx : Type*} [Fintype Idx] {x : M}
    (gInv : Idx -> Idx -> Real)
    (A B : TensorField.Tensor0SSpace 0 I x)
    (basis : Module.Basis Idx Real (TangentSpace I x)) :
    FiberMetric.coordInner0S (I := I) (x := x) 0 gInv A B basis =
      A Fin.elim0 * B Fin.elim0 := by
  classical
  unfold FiberMetric.coordInner0S FiberMetric.tensor0SComponent
  simp only [Finset.univ_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
    Finset.sum_singleton]
  congr <;> funext a <;> exact Fin.elim0 a

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem coordInner0S_one_eq
    {Idx : Type*} [Fintype Idx] {x : M}
    (gInv : Idx -> Idx -> Real)
    (α β : TensorField.Tensor0SSpace 1 I x)
    (basis : Module.Basis Idx Real (TangentSpace I x)) :
    FiberMetric.coordInner0S (I := I) (x := x) 1 gInv α β basis =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * TensorInner.Cotangent.cotangentToDual (I := I) α (basis i) *
          TensorInner.Cotangent.cotangentToDual (I := I) β (basis j) := by
  classical
  unfold FiberMetric.coordInner0S FiberMetric.tensor0SComponent
  rw [sum_fin_one_fun]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_fin_one_fun]
  apply Finset.sum_congr rfl
  intro j _
  simp [TensorInner.Cotangent.cotangentToDual_apply]

omit [FiniteDimensional ℝ E] in
theorem coordInner0S_succ_summand_eq
    {Idx : Type*} {x : M} (s : Nat)
    (gInv : Idx -> Idx -> Real)
    (A B : TensorField.Tensor0SSpace (s + 1) I x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (i j : Idx) (tailI tailJ : Fin s -> Idx) :
    ((∏ a : Fin (s + 1),
        gInv (((Fin.cons i tailI : Fin (s + 1) -> Idx) a))
          (((Fin.cons j tailJ : Fin (s + 1) -> Idx) a))) *
        A (fun a : Fin (s + 1) =>
          basis (((Fin.cons i tailI : Fin (s + 1) -> Idx) a)))) *
      B (fun a : Fin (s + 1) =>
        basis (((Fin.cons j tailJ : Fin (s + 1) -> Idx) a))) =
      (gInv i j * (∏ a : Fin s, gInv (tailI a) (tailJ a)) *
          ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x A) (basis i))
            (fun a : Fin s => basis (tailI a))) *
        ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x B) (basis j))
          (fun a : Fin s => basis (tailJ a)) := by
  rw [Fin.prod_univ_succ]
  rw [tensor0S_curry_apply_cons, tensor0S_curry_apply_cons]
  have hA :
      (fun a : Fin (s + 1) =>
          basis (((Fin.cons i tailI : Fin (s + 1) -> Idx) a))) =
        Fin.cons (basis i) (fun a : Fin s => basis (tailI a)) := by
    funext a
    cases a using Fin.cases <;> simp
  have hB :
      (fun a : Fin (s + 1) =>
          basis (((Fin.cons j tailJ : Fin (s + 1) -> Idx) a))) =
        Fin.cons (basis j) (fun a : Fin s => basis (tailJ a)) := by
    funext a
    cases a using Fin.cases <;> simp
  rw [hA, hB]
  simp [Fin.cons_zero, Fin.cons_succ]

omit [FiniteDimensional ℝ E] in
theorem coordInner0S_succ_eq
    {Idx : Type*} [Fintype Idx] {x : M} (s : Nat)
    (gInv : Idx -> Idx -> Real)
    (A B : TensorField.Tensor0SSpace (s + 1) I x)
    (basis : Module.Basis Idx Real (TangentSpace I x)) :
    FiberMetric.coordInner0S (I := I) (x := x) (s + 1) gInv A B basis =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          FiberMetric.coordInner0S (I := I) (x := x) s gInv
            ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x A) (basis i))
            ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x B) (basis j))
            basis := by
  classical
  unfold FiberMetric.coordInner0S FiberMetric.tensor0SComponent
  rw [sum_fin_succ_fun s]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ tailI : Fin s -> Idx,
        ∑ J0 : Fin (s + 1) -> Idx,
          ((∏ a : Fin (s + 1),
              gInv (((Fin.cons i tailI : Fin (s + 1) -> Idx) a)) (J0 a)) *
              A (fun a : Fin (s + 1) =>
                basis (((Fin.cons i tailI : Fin (s + 1) -> Idx) a)))) *
            B (fun a : Fin (s + 1) => basis (J0 a)))
        =
        ∑ tailI : Fin s -> Idx, ∑ j : Idx, ∑ tailJ : Fin s -> Idx,
          ((∏ a : Fin (s + 1),
              gInv (((Fin.cons i tailI : Fin (s + 1) -> Idx) a))
                (((Fin.cons j tailJ : Fin (s + 1) -> Idx) a))) *
              A (fun a : Fin (s + 1) =>
                basis (((Fin.cons i tailI : Fin (s + 1) -> Idx) a)))) *
            B (fun a : Fin (s + 1) =>
              basis (((Fin.cons j tailJ : Fin (s + 1) -> Idx) a))) := by
          apply Finset.sum_congr rfl
          intro tailI _
          rw [sum_fin_succ_fun s]
    _ =
        ∑ tailI : Fin s -> Idx, ∑ j : Idx, ∑ tailJ : Fin s -> Idx,
          (gInv i j * (∏ a : Fin s, gInv (tailI a) (tailJ a)) *
              ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x A) (basis i))
                (fun a : Fin s => basis (tailI a))) *
            ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x B) (basis j))
              (fun a : Fin s => basis (tailJ a)) := by
          apply Finset.sum_congr rfl
          intro tailI _
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro tailJ _
          exact coordInner0S_succ_summand_eq (I := I) s gInv A B basis i j tailI tailJ
    _ =
        ∑ j : Idx, ∑ tailI : Fin s -> Idx, ∑ tailJ : Fin s -> Idx,
          (gInv i j * (∏ a : Fin s, gInv (tailI a) (tailJ a)) *
              ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x A) (basis i))
                (fun a : Fin s => basis (tailI a))) *
            ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x B) (basis j))
              (fun a : Fin s => basis (tailJ a)) := by
          rw [Finset.sum_comm]
    _ =
        ∑ j : Idx,
          gInv i j *
            ∑ tailI : Fin s -> Idx, ∑ tailJ : Fin s -> Idx,
              (∏ a : Fin s, gInv (tailI a) (tailJ a)) *
                ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x A) (basis i))
                  (fun a : Fin s => basis (tailI a)) *
                  ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x B) (basis j))
                    (fun a : Fin s => basis (tailJ a)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro tailI _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro tailJ _
          ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem coordInner0S_smul_smul
    {Idx : Type*} [Fintype Idx] {x : M} (s : Nat)
    (gInv : Idx -> Idx -> Real)
    (A B : TensorField.Tensor0SSpace s I x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (c d : Real) :
    FiberMetric.coordInner0S (I := I) (x := x) s gInv (c • A) (d • B) basis =
      c * d * FiberMetric.coordInner0S (I := I) (x := x) s gInv A B basis := by
  classical
  unfold FiberMetric.coordInner0S FiberMetric.tensor0SComponent
  simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem coordInner0S_smul_right
    {Idx : Type*} [Fintype Idx] {x : M} (s : Nat)
    (gInv : Idx -> Idx -> Real)
    (A B : TensorField.Tensor0SSpace s I x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (c : Real) :
    FiberMetric.coordInner0S (I := I) (x := x) s gInv A (c • B) basis =
      c * FiberMetric.coordInner0S (I := I) (x := x) s gInv A B basis := by
  classical
  unfold FiberMetric.coordInner0S FiberMetric.tensor0SComponent
  simp [Finset.mul_sum, mul_left_comm, mul_comm]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem coordInner0S_smul_left
    {Idx : Type*} [Fintype Idx] {x : M} (s : Nat)
    (gInv : Idx -> Idx -> Real)
    (A B : TensorField.Tensor0SSpace s I x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (c : Real) :
    FiberMetric.coordInner0S (I := I) (x := x) s gInv (c • A) B basis =
      c * FiberMetric.coordInner0S (I := I) (x := x) s gInv A B basis := by
  classical
  unfold FiberMetric.coordInner0S FiberMetric.tensor0SComponent
  simp [Finset.mul_sum, mul_left_comm, mul_comm]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem coordInner0S_zero_left
    {Idx : Type*} [Fintype Idx] {x : M} (s : Nat)
    (gInv : Idx -> Idx -> Real)
    (B : TensorField.Tensor0SSpace s I x)
    (basis : Module.Basis Idx Real (TangentSpace I x)) :
    FiberMetric.coordInner0S (I := I) (x := x) s gInv 0 B basis = 0 := by
  classical
  unfold FiberMetric.coordInner0S FiberMetric.tensor0SComponent
  simp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem coordInner0S_add_left
    {Idx : Type*} [Fintype Idx] {x : M} (s : Nat)
    (gInv : Idx -> Idx -> Real)
    (A B C : TensorField.Tensor0SSpace s I x)
    (basis : Module.Basis Idx Real (TangentSpace I x)) :
    FiberMetric.coordInner0S (I := I) (x := x) s gInv (A + B) C basis =
      FiberMetric.coordInner0S (I := I) (x := x) s gInv A C basis +
        FiberMetric.coordInner0S (I := I) (x := x) s gInv B C basis := by
  classical
  unfold FiberMetric.coordInner0S FiberMetric.tensor0SComponent
  simp [Finset.sum_add_distrib, mul_add, mul_left_comm, mul_comm]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem coordInner0S_sum_left
    {Idx ι : Type*} [Fintype Idx] [Fintype ι] {x : M} (s : Nat)
    (gInv : Idx -> Idx -> Real)
    (A : ι -> TensorField.Tensor0SSpace s I x) (B : TensorField.Tensor0SSpace s I x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (c : ι -> Real) :
    FiberMetric.coordInner0S (I := I) (x := x) s gInv
        (∑ i : ι, c i • A i) B basis =
      ∑ i : ι, c i *
        FiberMetric.coordInner0S (I := I) (x := x) s gInv (A i) B basis := by
  classical
  simpa using
    (show
      FiberMetric.coordInner0S (I := I) (x := x) s gInv
          ((Finset.univ : Finset ι).sum fun i : ι => c i • A i) B basis =
        (Finset.univ : Finset ι).sum fun i : ι =>
          c i * FiberMetric.coordInner0S (I := I) (x := x) s gInv (A i) B basis from by
        refine Finset.induction_on (Finset.univ : Finset ι) ?base ?step
        · exact coordInner0S_zero_left (I := I) s gInv B basis
        · intro a S ha hS
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          change
            FiberMetric.coordInner0S (I := I) (x := x) s gInv
                ((c a • A a) + (∑ i ∈ S, c i • A i)) B basis =
              c a * FiberMetric.coordInner0S (I := I) (x := x) s gInv (A a) B basis +
                ∑ i ∈ S, c i *
                  FiberMetric.coordInner0S (I := I) (x := x) s gInv (A i) B basis
          rw [coordInner0S_add_left (I := I) s gInv (c a • A a)
            (∑ i ∈ S, c i • A i) B basis]
          rw [coordInner0S_smul_left (I := I) s gInv (A a) B basis]
          rw [hS])

omit [FiniteDimensional ℝ E] in
theorem tensor0S_curry_product_one_two
    {x : M}
    (α : TensorField.Tensor0SSpace 1 I x) (A : TensorField.Tensor0SSpace 2 I x)
    (X : TangentSpace I x) :
    (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
        (TensorField.Tensor0SSpace.product (r := 1) (s := 2) α A) X) =
      α (fun _ : Fin 1 => X) • A := by
  refine ContinuousMultilinearMap.ext fun v => ?_
  change
    (((continuousMultilinearCurryLeftEquiv Real
        (fun _ : Fin 3 => TangentSpace I x) Real)
        (TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) 3 x
          (TensorField.Tensor0SSpace.product (r := 1) (s := 2) α A)) X) v) =
      α (fun _ : Fin 1 => X) * A v
  rw [continuousMultilinearCurryLeftEquiv_apply,
    TensorField.tensor0SSpaceFiberContinuousLinearEquiv_apply_apply, TensorField.Tensor0SSpace.product_apply]
  have hhead :
      (Fin.cons X v ∘ Fin.castAdd 2) = fun _ : Fin 1 => X := by
    funext a
    fin_cases a
    rfl
  have htail :
      (Fin.cons X v ∘ Fin.natAdd 1) = v := by
    funext a
    fin_cases a <;> rfl
  rw [hhead, htail]

end


end DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
