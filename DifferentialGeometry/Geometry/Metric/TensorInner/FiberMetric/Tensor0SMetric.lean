module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
public import DifferentialGeometry.Geometry.Metric.MetricFiberData.Hom
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian

@[expose] public section

namespace DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric


noncomputable section

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def scalarMetricData (x : M) :
  MetricFiberData (TensorField.Tensor0SSpace 0 I x) :=
  MetricFiberData.pullback
    ((TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) 0 x).toLinearEquiv.trans
      (continuousMultilinearCurryFin0 Real (TangentSpace I x) Real).toLinearEquiv)
    MetricFiberData.real

def tensor0SMetricStep
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (D : MetricFiberData (TensorField.Tensor0SSpace s I x)) :
    MetricFiberData (TensorField.Tensor0SSpace (s + 1) I x) :=
  have hTopAdd0 : IsTopologicalAddGroup (TensorField.Tensor0SSpace s I x) :=
    Bundle.continuousMultilinearMap.instIsTopologicalAddGroup
      (𝕜 := Real) (F := E) (E := TangentSpace I) s x
  letI : IsTopologicalAddGroup (TensorField.Tensor0SSpace s I x) := hTopAdd0
  have hContAdd0 : ContinuousAdd (TensorField.Tensor0SSpace s I x) :=
    IsTopologicalAddGroup.toContinuousAdd
  letI : ContinuousAdd (TensorField.Tensor0SSpace s I x) := hContAdd0
  have hContSMul0 : ContinuousSMul Real (TensorField.Tensor0SSpace s I x) :=
    Bundle.continuousMultilinearMap.instContinuousSMul
      (𝕜 := Real) (F := E) (E := TangentSpace I) s x
  letI : ContinuousSMul Real (TensorField.Tensor0SSpace s I x) := hContSMul0
  letI : ContinuousConstSMul Real (TensorField.Tensor0SSpace s I x) := inferInstance
  letI : TopologicalSpace (TangentSpace I x →L[Real] TensorField.Tensor0SSpace s I x) :=
    @ContinuousLinearMap.topologicalSpace
      Real Real inferInstance inferInstance (RingHom.id Real)
      (TangentSpace I x) (TensorField.Tensor0SSpace s I x)
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance hTopAdd0
  letI : AddCommGroup (TangentSpace I x →L[Real] TensorField.Tensor0SSpace s I x) :=
    @ContinuousLinearMap.addCommGroup
      Real inferInstance Real inferInstance
      (TangentSpace I x) inferInstance inferInstance
      (TensorField.Tensor0SSpace s I x) inferInstance inferInstance
      inferInstance inferInstance (RingHom.id Real) hTopAdd0
  letI : Module Real (TangentSpace I x →L[Real] TensorField.Tensor0SSpace s I x) :=
    @ContinuousLinearMap.module
      Real Real Real inferInstance inferInstance inferInstance
      (TangentSpace I x) inferInstance inferInstance inferInstance
      (TensorField.Tensor0SSpace s I x) inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      (RingHom.id Real) hContAdd0
  letI : FiniteDimensional Real (TangentSpace I x →L[Real] TensorField.Tensor0SSpace s I x) :=
    (@LinearMap.toContinuousLinearMap
      Real inferInstance
      (TangentSpace I x) inferInstance inferInstance inferInstance inferInstance inferInstance
      (TensorField.Tensor0SSpace s I x) inferInstance inferInstance inferInstance hTopAdd0 hContSMul0
      inferInstance inferInstance inferInstance).finiteDimensional
  MetricFiberData.pullback
    (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x).toLinearEquiv
    (@MetricFiberData.homCLM
      (TangentSpace I x) (TensorField.Tensor0SSpace s I x)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
        inferInstance
      inferInstance inferInstance inferInstance hTopAdd0 hContSMul0 inferInstance
      (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D)

def tensor0SMetricData (g : SmoothRiemannianMetric I M) (x : M) :
    (s : Nat) -> MetricFiberData (TensorField.Tensor0SSpace s I x)
  | 0 => scalarMetricData (I := I) x
  | 1 => TensorInner.Cotangent.cotangentMetricData (I := I) g x
  | s + 2 =>
      tensor0SMetricStep (I := I) g x (s + 1) (tensor0SMetricData g x (s + 1))

def inner0S
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A B : TensorField.Tensor0SSpace s I x) : Real :=
  (tensor0SMetricData (I := I) g x s).inner A B

theorem inner0S_symm {s : Nat}
    (g : SmoothRiemannianMetric I M) (x : M)
    (A B : TensorField.Tensor0SSpace s I x) :
    inner0S (I := I) g x s A B = inner0S (I := I) g x s B A :=
  (tensor0SMetricData (I := I) g x s).inner_comm A B

theorem inner0S_add_left
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A B C : TensorField.Tensor0SSpace s I x) :
    inner0S (I := I) g x s (A + B) C =
      inner0S (I := I) g x s A C + inner0S (I := I) g x s B C := by
  simp [inner0S, MetricFiberData.inner, map_add]

theorem inner0S_add_right
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A B C : TensorField.Tensor0SSpace s I x) :
    inner0S (I := I) g x s A (B + C) =
      inner0S (I := I) g x s A B + inner0S (I := I) g x s A C := by
  rw [inner0S_symm, inner0S_add_left, inner0S_symm (s := s) g x B A,
    inner0S_symm (s := s) g x C A]

theorem inner0S_sub_left
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A B C : TensorField.Tensor0SSpace s I x) :
    inner0S (I := I) g x s (A - B) C =
      inner0S (I := I) g x s A C - inner0S (I := I) g x s B C := by
  simp [inner0S, MetricFiberData.inner, map_sub]

def flat0S
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat) :
    TensorField.Tensor0SSpace s I x ≃ₗ[Real] Module.Dual Real (TensorField.Tensor0SSpace s I x) :=
  (tensor0SMetricData (I := I) g x s).flat

def normSq0S
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A : TensorField.Tensor0SSpace s I x) : Real :=
  inner0S (I := I) g x s A A

noncomputable def tensor0SFiberNorm
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A : TensorField.Tensor0SSpace s I x) : Real :=
  Real.sqrt (normSq0S (I := I) g x s A)

noncomputable def tensor04FiberNorm
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : TensorField.Tensor0SSpace 4 I x) : Real :=
  tensor0SFiberNorm (I := I) g x 4 A

theorem tensor0S_inner_eq_inner0S
    (g : SmoothRiemannianMetric I M) (x : M) {s : Nat}
    (A B : TensorField.Tensor0SSpace s I x) :
    letI : InnerProductSpace.Core Real (TensorField.Tensor0SSpace s I x) :=
      (tensor0SMetricData (I := I) g x s).toCore
    letI : NormedAddCommGroup (TensorField.Tensor0SSpace s I x) :=
      InnerProductSpace.Core.toNormedAddCommGroup
    letI : InnerProductSpace Real (TensorField.Tensor0SSpace s I x) :=
      @InnerProductSpace.ofCore Real (TensorField.Tensor0SSpace s I x) _ _ _
        (tensor0SMetricData (I := I) g x s).toCore.toCore
    inner Real A B = inner0S (I := I) g x s A B := by
  change MetricFiberData.inner (tensor0SMetricData (I := I) g x s) A B =
    inner0S (I := I) g x s A B
  rfl

theorem tensor0S_norm_sq_eq_normSq0S
    (g : SmoothRiemannianMetric I M) (x : M) {s : Nat}
    (A : TensorField.Tensor0SSpace s I x) :
    letI : InnerProductSpace.Core Real (TensorField.Tensor0SSpace s I x) :=
      (tensor0SMetricData (I := I) g x s).toCore
    letI : NormedAddCommGroup (TensorField.Tensor0SSpace s I x) :=
      InnerProductSpace.Core.toNormedAddCommGroup
    letI : InnerProductSpace Real (TensorField.Tensor0SSpace s I x) :=
      @InnerProductSpace.ofCore Real (TensorField.Tensor0SSpace s I x) _ _ _
        (tensor0SMetricData (I := I) g x s).toCore.toCore
    ‖A‖ ^ 2 = normSq0S (I := I) g x s A := by
  change Real.sqrt (inner0S (I := I) g x s A A) ^ 2 =
    inner0S (I := I) g x s A A
  rw [Real.sq_sqrt]
  exact (tensor0SMetricData (I := I) g x s).nonneg A

theorem tensor0SFiberNorm_eq_norm
    (g : SmoothRiemannianMetric I M) (x : M) {s : Nat}
    (A : TensorField.Tensor0SSpace s I x) :
    letI : InnerProductSpace.Core Real (TensorField.Tensor0SSpace s I x) :=
      (tensor0SMetricData (I := I) g x s).toCore
    letI : NormedAddCommGroup (TensorField.Tensor0SSpace s I x) :=
      InnerProductSpace.Core.toNormedAddCommGroup
    letI : InnerProductSpace Real (TensorField.Tensor0SSpace s I x) :=
      @InnerProductSpace.ofCore Real (TensorField.Tensor0SSpace s I x) _ _ _
        (tensor0SMetricData (I := I) g x s).toCore.toCore
    tensor0SFiberNorm (I := I) g x s A = ‖A‖ := by
  rfl

noncomputable def tensor0SFiberNormHomeomorph
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat) :
    let metricNorm : NormedAddCommGroup (TensorField.Tensor0SSpace s I x) :=
      @InnerProductSpace.Core.toNormedAddCommGroup Real
        (TensorField.Tensor0SSpace s I x) _ _ _
          (tensor0SMetricData (I := I) g x s).toCore
    let metricTopology : TopologicalSpace (TensorField.Tensor0SSpace s I x) :=
      metricNorm.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let standardTopology : TopologicalSpace (TensorField.Tensor0SSpace s I x) := inferInstance
    @Homeomorph (TensorField.Tensor0SSpace s I x) (TensorField.Tensor0SSpace s I x)
      metricTopology standardTopology := by
  classical
  let metricNorm : NormedAddCommGroup (TensorField.Tensor0SSpace s I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real
      (TensorField.Tensor0SSpace s I x) _ _ _
        (tensor0SMetricData (I := I) g x s).toCore
  let metricTopology : TopologicalSpace (TensorField.Tensor0SSpace s I x) :=
    metricNorm.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let standardTopology : TopologicalSpace (TensorField.Tensor0SSpace s I x) := inferInstance
  refine @Homeomorph.mk (TensorField.Tensor0SSpace s I x) (TensorField.Tensor0SSpace s I x)
    metricTopology standardTopology (Equiv.refl (TensorField.Tensor0SSpace s I x)) ?_ ?_
  · let : NormedAddCommGroup (TensorField.Tensor0SSpace s I x) := metricNorm
    let : InnerProductSpace.Core Real (TensorField.Tensor0SSpace s I x) :=
      (tensor0SMetricData (I := I) g x s).toCore
    let : NormedSpace Real (TensorField.Tensor0SSpace s I x) :=
      InnerProductSpace.Core.toNormedSpace
    let : IsBoundedSMul Real (TensorField.Tensor0SSpace s I x) := inferInstance
    let : ContinuousSMul Real (TensorField.Tensor0SSpace s I x) := inferInstance
    exact @LinearMap.continuous_of_finiteDimensional Real inferInstance
      (TensorField.Tensor0SSpace s I x)
      inferInstance inferInstance metricTopology inferInstance inferInstance
      (TensorField.Tensor0SSpace s I x)
      inferInstance inferInstance standardTopology inferInstance inferInstance
      inferInstance inferInstance inferInstance
      (LinearMap.id : TensorField.Tensor0SSpace s I x →ₗ[Real] TensorField.Tensor0SSpace s I x)
  · let : NormedAddCommGroup (TensorField.Tensor0SSpace s I x) := metricNorm
    let : InnerProductSpace.Core Real (TensorField.Tensor0SSpace s I x) :=
      (tensor0SMetricData (I := I) g x s).toCore
    let : NormedSpace Real (TensorField.Tensor0SSpace s I x) :=
      InnerProductSpace.Core.toNormedSpace
    let : IsBoundedSMul Real (TensorField.Tensor0SSpace s I x) := inferInstance
    let : ContinuousSMul Real (TensorField.Tensor0SSpace s I x) := inferInstance
    exact @LinearMap.continuous_of_finiteDimensional Real inferInstance
      (TensorField.Tensor0SSpace s I x)
      inferInstance inferInstance standardTopology inferInstance inferInstance
      (TensorField.Tensor0SSpace s I x)
      inferInstance inferInstance metricTopology inferInstance inferInstance
      inferInstance inferInstance inferInstance
      (LinearMap.id : TensorField.Tensor0SSpace s I x →ₗ[Real] TensorField.Tensor0SSpace s I x)

theorem tensor0SFiberNorm_sq_eq_normSq0S
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A : TensorField.Tensor0SSpace s I x) :
    tensor0SFiberNorm (I := I) g x s A ^ 2 =
      normSq0S (I := I) g x s A := by
  unfold tensor0SFiberNorm
  rw [Real.sq_sqrt]
  exact (tensor0SMetricData (I := I) g x s).nonneg A

@[simp] theorem normSq0S_eq_inner
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A : TensorField.Tensor0SSpace s I x) :
    normSq0S (I := I) g x s A = inner0S (I := I) g x s A A := by
  rfl

theorem normSq0S_eq_zero_iff
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A : TensorField.Tensor0SSpace s I x) :
    normSq0S (I := I) g x s A = 0 ↔ A = 0 :=
  (tensor0SMetricData (I := I) g x s).inner_self_eq_zero_iff A

theorem inner0S_sq_le_mul
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A B : TensorField.Tensor0SSpace s I x) :
    (inner0S (I := I) g x s A B) ^ 2 <=
      normSq0S (I := I) g x s A * normSq0S (I := I) g x s B := by
  let D := tensor0SMetricData (I := I) g x s
  let : PreInnerProductSpace.Core Real (TensorField.Tensor0SSpace s I x) :=
    D.toCore.toCore
  let : Inner Real (TensorField.Tensor0SSpace s I x) :=
    D.toCore.toCore.toInner
  have hcs :=
    InnerProductSpace.Core.inner_mul_inner_self_le
      (𝕜 := Real) (F := TensorField.Tensor0SSpace s I x) A B
  have hAB :
      Inner.inner Real A B = inner0S (I := I) g x s A B := by
    rfl
  have hBA :
      Inner.inner Real B A = inner0S (I := I) g x s A B := by
    change D.inner B A = D.inner A B
    exact D.inner_comm B A
  have hAA :
      Inner.inner Real A A = normSq0S (I := I) g x s A := by
    rfl
  have hBB :
      Inner.inner Real B B = normSq0S (I := I) g x s B := by
    rfl
  rw [hAB, hBA, hAA, hBB] at hcs
  simpa [Real.norm_eq_abs, pow_two] using hcs

theorem normSq0S_nonneg
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A : TensorField.Tensor0SSpace s I x) :
    0 <= normSq0S (I := I) g x s A := by
  exact (tensor0SMetricData (I := I) g x s).nonneg A

theorem finrank_ne_zero_of_normSq0S_ne_zero
    (g : SmoothRiemannianMetric I M) (x : M) {s : ℕ} (hs : 0 < s)
    (A : TensorField.Tensor0SSpace s I x) (hA : normSq0S (I := I) g x s A ≠ 0) :
    Module.finrank ℝ E ≠ 0 := by
  intro h0
  refine hA ?_
  rw [normSq0S_eq_zero_iff]
  let : Subsingleton E := Module.finrank_zero_iff.mp h0
  apply TensorField.Tensor0SSpace.toModel_injective
  change TensorField.Tensor0SSpace.toModel A = TensorField.Tensor0SSpace.toModel (0 : TensorField.Tensor0SSpace s I x)
  rw [TensorField.Tensor0SSpace.toModel_zero]
  ext v
  exact (TensorField.Tensor0SSpace.toModel A).map_coord_zero ⟨0, hs⟩ (Subsingleton.elim _ _)

theorem inner0S_one_eq_cotangent
    (g : SmoothRiemannianMetric I M) (x : M)
    (α β : TensorField.Tensor0SSpace 1 I x) :
    inner0S (I := I) g x 1 α β =
      TensorInner.Cotangent.cotangentInner (I := I) g x α β := by
  rfl

def tensor0SComponent {Idx : Type*} {s : Nat} {x : M}
    (A : TensorField.Tensor0SSpace s I x)
    (frame : Idx -> TangentSpace I x)
    (slots : Fin s -> Idx) : Real :=
  A (fun a => frame (slots a))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp] theorem tensor0SComponent_apply {Idx : Type*} {s : Nat} {x : M}
    (A : TensorField.Tensor0SSpace s I x)
    (frame : Idx -> TangentSpace I x)
    (slots : Fin s -> Idx) :
    tensor0SComponent (I := I) A frame slots =
      A (fun a => frame (slots a)) := by
  rfl

def coordInner0S
    {Idx : Type*} [Fintype Idx] {x : M} (s : Nat)
    (gInv : Idx -> Idx -> Real)
    (A B : TensorField.Tensor0SSpace s I x)
    (basis : Module.Basis Idx Real (TangentSpace I x)) : Real :=
  ∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx,
    (∏ a : Fin s, gInv (I0 a) (J0 a)) *
      tensor0SComponent (I := I) A (fun i => basis i) I0 *
        tensor0SComponent (I := I) B (fun i => basis i) J0

omit [FiniteDimensional ℝ E] in
private theorem basis_repr_eq_sum_inv_inner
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

private theorem hom_normSq_eq_basis
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {W : Type*} [AddCommGroup W] [Module Real W] [FiniteDimensional Real W]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (D : MetricFiberData W)
    (A : TangentSpace I x →ₗ[Real] W) :
    (MetricFiberData.hom (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D).inner A A =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * D.inner (A (basis i)) (A (basis j)) := by
  change LinearMap.trace Real (TangentSpace I x)
      ((MetricFiberData.adjoint (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D A).comp A) =
    ∑ i : Idx, ∑ j : Idx,
      gInv i j * D.inner (A (basis i)) (A (basis j))
  classical
  rw [LinearMap.trace_eq_matrix_trace Real basis
    ((MetricFiberData.adjoint (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D A).comp A)]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply]
  rw [basis_repr_eq_sum_inv_inner (I := I) g x basis gInv hinv]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change
    g.inner x
        ((MetricFiberData.adjoint (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D A)
          (A (basis i)))
        (basis j) =
      D.inner (A (basis i)) (A (basis j))
  rw [← TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner (I := I)
    (TensorInner.Fiber.tangentMetricData (I := I) g x)
    ((MetricFiberData.adjoint (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D A)
      (A (basis i)))
    (basis j)]
  exact MetricFiberData.adjoint_inner
    (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D A (A (basis i)) (basis j)

private theorem hom_inner_eq_basis
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {W : Type*} [AddCommGroup W] [Module Real W] [FiniteDimensional Real W]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (D : MetricFiberData W)
    (A B : TangentSpace I x →ₗ[Real] W) :
    (MetricFiberData.hom (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D).inner A B =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * D.inner (A (basis i)) (B (basis j)) := by
  rw [(MetricFiberData.hom (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D).inner_comm A B]
  change LinearMap.trace Real (TangentSpace I x)
      ((MetricFiberData.adjoint (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D B).comp A) =
    ∑ i : Idx, ∑ j : Idx,
      gInv i j * D.inner (A (basis i)) (B (basis j))
  classical
  rw [LinearMap.trace_eq_matrix_trace Real basis
    ((MetricFiberData.adjoint (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D B).comp A)]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply]
  rw [basis_repr_eq_sum_inv_inner (I := I) g x basis gInv hinv]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change
    g.inner x
        ((MetricFiberData.adjoint (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D B)
          (A (basis i)))
        (basis j) =
      D.inner (A (basis i)) (B (basis j))
  rw [← TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner (I := I)
    (TensorInner.Fiber.tangentMetricData (I := I) g x)
    ((MetricFiberData.adjoint (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D B)
      (A (basis i)))
    (basis j)]
  exact MetricFiberData.adjoint_inner
    (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D B (A (basis i)) (basis j)

omit [FiniteDimensional ℝ E] in
private theorem tensor0S_curry_one_apply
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

private theorem inner0S_zero_eq
    (g : SmoothRiemannianMetric I M) (x : M)
    (A B : TensorField.Tensor0SSpace 0 I x) :
    inner0S (I := I) g x 0 A B = A Fin.elim0 * B Fin.elim0 := by
  unfold inner0S tensor0SMetricData scalarMetricData MetricFiberData.inner
    MetricFiberData.pullback MetricFiberData.real MetricFiberData.ofFlat
    MetricFiberData.realFlatLinear
  change
    ((continuousMultilinearCurryFin0 Real (TangentSpace I x) Real)
        ((TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) 0 x) A)) *
      ((continuousMultilinearCurryFin0 Real (TangentSpace I x) Real)
        ((TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) 0 x) B)) =
      A Fin.elim0 * B Fin.elim0
  rw [continuousMultilinearCurryFin0_apply, continuousMultilinearCurryFin0_apply]
  rw [TensorField.tensor0SSpaceFiberContinuousLinearEquiv_apply,
    TensorField.tensor0SSpaceFiberContinuousLinearEquiv_apply]
  have hzero : (0 : Fin 0 → TangentSpace I x) = Fin.elim0 := Subsingleton.elim _ _
  rw [hzero]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem coordInner0S_zero_eq
    {Idx : Type*} [Fintype Idx] {x : M}
    (gInv : Idx -> Idx -> Real)
    (A B : TensorField.Tensor0SSpace 0 I x)
    (basis : Module.Basis Idx Real (TangentSpace I x)) :
    coordInner0S (I := I) (x := x) 0 gInv A B basis =
      A Fin.elim0 * B Fin.elim0 := by
  classical
  unfold coordInner0S tensor0SComponent
  simp only [Finset.univ_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
    Finset.sum_singleton]
  congr <;> funext a <;> exact Fin.elim0 a

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem coordInner0S_one_eq
    {Idx : Type*} [Fintype Idx] {x : M}
    (gInv : Idx -> Idx -> Real)
    (α β : TensorField.Tensor0SSpace 1 I x)
    (basis : Module.Basis Idx Real (TangentSpace I x)) :
    coordInner0S (I := I) (x := x) 1 gInv α β basis =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * TensorInner.Cotangent.cotangentToDual (I := I) α (basis i) *
          TensorInner.Cotangent.cotangentToDual (I := I) β (basis j) := by
  classical
  have hsum_fin_one : ∀ (F : (Fin 1 -> Idx) -> ℝ),
      (∑ I0 : Fin 1 -> Idx, F I0) = ∑ i : Idx, F (fun _ : Fin 1 => i) := by
    intro F
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Idx) F
      (fun i : Idx => F (fun _ : Fin 1 => i))]
    intro I0
    congr 1
    funext a
    simpa [Equiv.funUnique] using congrArg I0 (Subsingleton.elim a (0 : Fin 1))
  unfold coordInner0S tensor0SComponent
  rw [hsum_fin_one]
  apply Finset.sum_congr rfl
  intro i _
  rw [hsum_fin_one]
  apply Finset.sum_congr rfl
  intro j _
  simp [TensorInner.Cotangent.cotangentToDual_apply]

private theorem tensor0SMetricStep_inner_eq_coordStep
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (D : MetricFiberData (TensorField.Tensor0SSpace s I x))
    (A B : TensorField.Tensor0SSpace (s + 1) I x) :
    (tensor0SMetricStep (I := I) g x s D).inner A B =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          D.inner
            ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x A) (basis i))
            ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x B) (basis j)) := by
  classical
  have hTopAdd0 : IsTopologicalAddGroup (TensorField.Tensor0SSpace s I x) :=
    Bundle.continuousMultilinearMap.instIsTopologicalAddGroup
      (𝕜 := Real) (F := E) (E := TangentSpace I) s x
  have : IsTopologicalAddGroup (TensorField.Tensor0SSpace s I x) := hTopAdd0
  have hContSMul0 : ContinuousSMul Real (TensorField.Tensor0SSpace s I x) :=
    Bundle.continuousMultilinearMap.instContinuousSMul
      (𝕜 := Real) (F := E) (E := TangentSpace I) s x
  have : ContinuousSMul Real (TensorField.Tensor0SSpace s I x) := hContSMul0
  have hContAdd0 : ContinuousAdd (TensorField.Tensor0SSpace s I x) :=
    IsTopologicalAddGroup.toContinuousAdd
  have : ContinuousAdd (TensorField.Tensor0SSpace s I x) := hContAdd0
  have : ContinuousConstSMul Real (TensorField.Tensor0SSpace s I x) := inferInstance
  let : TopologicalSpace (TangentSpace I x →L[Real] TensorField.Tensor0SSpace s I x) :=
    @ContinuousLinearMap.topologicalSpace
      Real Real inferInstance inferInstance (RingHom.id Real)
      (TangentSpace I x) (TensorField.Tensor0SSpace s I x)
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance hTopAdd0
  let : AddCommGroup (TangentSpace I x →L[Real] TensorField.Tensor0SSpace s I x) :=
    @ContinuousLinearMap.addCommGroup
      Real inferInstance Real inferInstance
      (TangentSpace I x) inferInstance inferInstance
      (TensorField.Tensor0SSpace s I x) inferInstance inferInstance
      inferInstance inferInstance (RingHom.id Real) hTopAdd0
  let : Module Real (TangentSpace I x →L[Real] TensorField.Tensor0SSpace s I x) :=
    @ContinuousLinearMap.module
      Real Real Real inferInstance inferInstance inferInstance
      (TangentSpace I x) inferInstance inferInstance inferInstance
      (TensorField.Tensor0SSpace s I x) inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      (RingHom.id Real) hContAdd0
  let : FiniteDimensional Real (TangentSpace I x →L[Real] TensorField.Tensor0SSpace s I x) :=
    (@LinearMap.toContinuousLinearMap
      Real inferInstance
      (TangentSpace I x) inferInstance inferInstance inferInstance inferInstance inferInstance
      (TensorField.Tensor0SSpace s I x) inferInstance inferInstance inferInstance hTopAdd0 hContSMul0
      inferInstance inferInstance inferInstance).finiteDimensional
  unfold MetricFiberData.inner tensor0SMetricStep MetricFiberData.pullback
    MetricFiberData.homCLM MetricFiberData.hom
  change
    (MetricFiberData.hom (TensorInner.Fiber.tangentMetricData (I := I) g x).metric D).inner
      ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x A).toLinearMap)
      ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x B).toLinearMap) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          D.inner
            ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x A) (basis i))
            ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x B) (basis j))
  rw [hom_inner_eq_basis (I := I) g x basis gInv hinv D
    ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x A).toLinearMap)
    ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x B).toLinearMap)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rfl

omit [FiniteDimensional ℝ E] in
private theorem coordInner0S_succ_summand_eq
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
  have hcurry : ∀ (s : Nat) (A : TensorField.Tensor0SSpace (s + 1) I x)
      (X : TangentSpace I x) (tail : Fin s -> TangentSpace I x),
      (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x A X) tail =
        A (Fin.cons X tail) := by
    intro s A X tail
    change
      (((continuousMultilinearCurryLeftEquiv Real
          (fun _ : Fin (s + 1) => TangentSpace I x) Real)
          ((TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) (s + 1) x) A)
          X)
          tail) =
        ((TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) (s + 1) x) A)
          (Fin.cons X tail)
    rw [continuousMultilinearCurryLeftEquiv_apply]
  rw [hcurry, hcurry]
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
private theorem coordInner0S_succ_eq
    {Idx : Type*} [Fintype Idx] {x : M} (s : Nat)
    (gInv : Idx -> Idx -> Real)
    (A B : TensorField.Tensor0SSpace (s + 1) I x)
    (basis : Module.Basis Idx Real (TangentSpace I x)) :
    coordInner0S (I := I) (x := x) (s + 1) gInv A B basis =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          coordInner0S (I := I) (x := x) s gInv
            ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x A) (basis i))
            ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x B) (basis j))
            basis := by
  classical
  have hsum_fin_succ : ∀ (F : (Fin (s + 1) -> Idx) -> ℝ),
      (∑ I0 : Fin (s + 1) -> Idx, F I0) =
        ∑ i : Idx, ∑ tail : Fin s -> Idx, F (Fin.cons i tail) := by
    intro F
    rw [Fintype.sum_equiv
      (Fin.consEquiv (fun _ : Fin (s + 1) => Idx)).symm
      F (fun p : Idx × (Fin s -> Idx) => F (Fin.cons p.1 p.2))]
    · rw [Fintype.sum_prod_type]
    · intro I0
      congr 1
      exact (Fin.cons_self_tail I0).symm
  unfold coordInner0S tensor0SComponent
  rw [hsum_fin_succ]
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
          rw [hsum_fin_succ]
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

theorem inner0S_eq_coord
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (A B : TensorField.Tensor0SSpace s I x) :
    inner0S (I := I) g x s A B =
      coordInner0S (I := I) (x := x) s gInv A B basis := by
  induction s with
  | zero =>
      rw [inner0S_zero_eq (I := I) g x A B,
        coordInner0S_zero_eq (I := I) gInv A B basis]
  | succ s ih =>
      cases s with
      | zero =>
          rw [inner0S_one_eq_cotangent (I := I) g x A B,
            TensorInner.Cotangent.cotangentInner_eq_coord (I := I) g x basis gInv hinv A B,
            coordInner0S_one_eq (I := I) gInv A B basis]
      | succ s =>
          rw [coordInner0S_succ_eq (I := I) (s + 1) gInv A B basis]
          unfold inner0S
          change
            (tensor0SMetricStep (I := I) g x (s + 1)
              (tensor0SMetricData (I := I) g x (s + 1))).inner A B =
              ∑ i : Idx, ∑ j : Idx,
                gInv i j *
                  coordInner0S (I := I) (x := x) (s + 1) gInv
                    ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) (s + 1) x A)
                      (basis i))
                    ((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) (s + 1) x B)
                      (basis j))
                    basis
          rw [tensor0SMetricStep_inner_eq_coordStep (I := I) g x (s + 1)
            basis gInv hinv (tensor0SMetricData (I := I) g x (s + 1)) A B]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          change
            gInv i j *
                inner0S (I := I) g x (s + 1)
                  (((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) (s + 1) x A)
                    (basis i)))
                  (((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) (s + 1) x B)
                    (basis j))) =
              gInv i j *
                coordInner0S (I := I) (x := x) (s + 1) gInv
                  (((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) (s + 1) x A)
                    (basis i)))
                  (((TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) (s + 1) x B)
                    (basis j)))
                  basis
          rw [ih]

theorem normSq0S_eq_coord
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (A : TensorField.Tensor0SSpace s I x) :
    normSq0S (I := I) g x s A =
      coordInner0S (I := I) (x := x) s gInv A A basis := by
  rw [normSq0S_eq_inner, inner0S_eq_coord (I := I) g x s basis gInv hinv]

theorem normSq0S_two_eq_coord
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (A : TensorField.Tensor0SSpace 2 I x) :
    normSq0S (I := I) g x 2 A =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        gInv i k * gInv j l *
          A (fun a : Fin 2 => if a = 0 then basis i else basis j) *
            A (fun a : Fin 2 => if a = 0 then basis k else basis l) := by
  have hsum_fin_two : ∀ (F : (Fin 2 -> Idx) -> ℝ),
      (∑ I0 : Fin 2 -> Idx, F I0) =
        ∑ i : Idx, ∑ j : Idx, F (fun a : Fin 2 => if a = 0 then i else j) := by
    intro F
    rw [Fintype.sum_equiv (finTwoArrowEquiv Idx) F
      (fun p : Idx × Idx => F (fun a : Fin 2 => if a = 0 then p.1 else p.2))]
    · rw [Fintype.sum_prod_type]
    · intro I0
      congr
      funext a
      fin_cases a <;> simp [finTwoArrowEquiv]
  rw [normSq0S_eq_coord (I := I) g x 2 basis gInv hinv A]
  unfold coordInner0S
  simp only [hsum_fin_two]
  simp [tensor0SComponent, Fin.prod_univ_two, apply_ite]

theorem inner0S_two_eq_coord
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (A B : TensorField.Tensor0SSpace 2 I x) :
    inner0S (I := I) g x 2 A B =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        gInv i k * gInv j l *
          A (fun a : Fin 2 => if a = 0 then basis i else basis j) *
            B (fun a : Fin 2 => if a = 0 then basis k else basis l) := by
  have hsum_fin_two : ∀ (F : (Fin 2 -> Idx) -> ℝ),
      (∑ I0 : Fin 2 -> Idx, F I0) =
        ∑ i : Idx, ∑ j : Idx, F (fun a : Fin 2 => if a = 0 then i else j) := by
    intro F
    rw [Fintype.sum_equiv (finTwoArrowEquiv Idx) F
      (fun p : Idx × Idx => F (fun a : Fin 2 => if a = 0 then p.1 else p.2))]
    · rw [Fintype.sum_prod_type]
    · intro I0
      congr
      funext a
      fin_cases a <;> simp [finTwoArrowEquiv]
  rw [inner0S_eq_coord (I := I) g x 2 basis gInv hinv A B]
  unfold coordInner0S
  simp only [hsum_fin_two]
  simp [tensor0SComponent, Fin.prod_univ_two, apply_ite]

theorem coord_normSq0S_eq_coord
    {Idx₁ Idx₂ : Type*} [Fintype Idx₁] [DecidableEq Idx₁]
    [Fintype Idx₂] [DecidableEq Idx₂]
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (basis₁ : Module.Basis Idx₁ Real (TangentSpace I x))
    (gInv₁ : Idx₁ -> Idx₁ -> Real)
    (hinv₁ : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis₁ gInv₁)
    (basis₂ : Module.Basis Idx₂ Real (TangentSpace I x))
    (gInv₂ : Idx₂ -> Idx₂ -> Real)
    (hinv₂ : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis₂ gInv₂)
    (A : TensorField.Tensor0SSpace s I x) :
    coordInner0S (I := I) (x := x) s gInv₁ A A basis₁ =
      coordInner0S (I := I) (x := x) s gInv₂ A A basis₂ := by
  rw [← normSq0S_eq_coord (I := I) g x s basis₁ gInv₁ hinv₁ A,
    ← normSq0S_eq_coord (I := I) g x s basis₂ gInv₂ hinv₂ A]

end


end DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
