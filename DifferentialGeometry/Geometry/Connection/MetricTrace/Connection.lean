module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.Covariant
public import DifferentialGeometry.Geometry.Coordinates.NablaComponents.TensorRS.ApplyInput
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Components
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.Product
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
public import DifferentialGeometry.Geometry.Metric.RiemannianMetricTensor

@[expose] public section

open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Geometry.Connection.MetricTrace

noncomputable section

open _root_.Bundle DifferentialGeometry.Geometry.TensorField.Coordinates Filter
open DifferentialGeometry.Geometry.Coordinates
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def connTraceEvalLin
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (A : TensorField.TensorRSSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 2 x) :
    TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x →ₗ[Real]
      Real where
  toFun β :=
    metricTrace0S2InBasis (I := I)
      (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis (I := I) x)
      (fun k l : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E =>
        DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x
          k l
          (extChartAt I x x))
      (A β) Fin.elim0
  map_add' β γ := by
    simp only [metricTrace0S2InBasis, map_add, add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring_nf
  map_smul' c β := by
    simp only [metricTrace0S2InBasis, map_smul, TensorField.Tensor0SSpace.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_left_comm]

def connTraceOneFormAt
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (A : TensorField.TensorRSSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 2 x) :
    TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x :=
  DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
    ((connTraceEvalLin (I := I) g A).comp
      ((DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.dualToCotangentLinear (I := I)).comp (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x)))

theorem connTraceOneFormAt_apply
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (A : TensorField.TensorRSSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 2 x)
    (V : TangentSpace I x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (connTraceOneFormAt (I := I) g A) V =
      metricTraceFirstTwo0STensor (I := I) g
        (A (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I) ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x) V)))
        Fin.elim0 := by
  unfold connTraceOneFormAt connTraceEvalLin
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_dualToCotangent]
  rw [metricTraceFirstTwo0STensor_apply]
  exact metricTrace0S2InBasis_eq_metricTrace (I := I) g
    (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis (I := I) x)
    (fun k l : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E =>
      DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x k
        l
        (extChartAt I x x))
    (MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center
      (I := I) g x)
    (A (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I) ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x) V))) Fin.elim0

theorem connTraceOneFormAt_coord
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (A : TensorField.TensorRSSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 2 x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx → Idx → Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (q : Idx) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (connTraceOneFormAt (I := I) g A) (basis q) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          (A (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I) ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x) (basis q))))
            (metricTraceInput (I := I) (basis i) (basis j) Fin.elim0) := by
  rw [connTraceOneFormAt_apply]
  rw [metricTraceFirstTwo0STensor_apply]
  rw [metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  rfl

def connTraceAt
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (A : TensorField.TensorRSSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 2 x) :
    TangentSpace I x :=
  DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentSharp (I := I) g x (connTraceOneFormAt (I := I) g A)

@[simp] theorem connTraceAt_eq
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (A : TensorField.TensorRSSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 2 x) :
    connTraceAt (I := I) g A =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentSharp (I := I) g x (connTraceOneFormAt (I := I) g A) := by
  rfl

theorem connTraceAt_coord
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (A : TensorField.TensorRSSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 2 x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx → Idx → Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv) :
    connTraceAt (I := I) g A =
      ∑ p : Idx,
        (∑ q : Idx,
          gInv p q *
            (∑ i : Idx, ∑ j : Idx,
              gInv i j *
                (A (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
                    ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x) (basis q))))
                  (metricTraceInput (I := I) (basis i) (basis j) Fin.elim0))) •
          basis p := by
  rw [connTraceAt_eq]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentSharp_eq_sum_inv (I := I) g x basis gInv hinv]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [connTraceOneFormAt_coord (I := I) g A basis gInv hinv q]

private theorem sumFinOne {Idx : Type*} [Fintype Idx]
    {α : Type*} [AddCommMonoid α]
    (F : (Fin 1 → Idx) → α) :
    (∑ r : Fin 1 → Idx, F r) =
      ∑ r : Idx, F (fun _ : Fin 1 => r) := by
  classical
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Idx)
    F (fun r : Idx => F (fun _ : Fin 1 => r))]
  intro r
  congr 1
  funext a
  simpa [Equiv.funUnique] using congrArg r (Subsingleton.elim a (0 : Fin 1))

private theorem traceFlat_apply_sum
    {Idx : Type*} [Fintype Idx]
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (A : TensorField.TensorRSSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 2 x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (q i j : Idx) :
    (A (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
        ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x) (basis q))))
      (metricTraceInput (I := I) (basis i) (basis j) Fin.elim0) =
      ∑ r : Idx,
        g.inner x (basis q) (basis r) *
          componentRSField (I := I) basis A
            (fun _ : Fin 1 => r)
            (fun a : Fin 2 => if a = 0 then i else j) := by
  classical
  have h := componentRSField_apply_input_eq_sum (I := I) basis A
    (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I) ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x) (basis q)))
    (fun a : Fin 2 => if a = 0 then i else j)
  have hslots :
      metricTraceInput (I := I) (basis i) (basis j) Fin.elim0 =
        (fun a : Fin 2 => if a = 0 then basis i else basis j) := by
    funext a
    fin_cases a <;> rfl
  calc
    (A (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
        ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x) (basis q))))
      (metricTraceInput (I := I) (basis i) (basis j) Fin.elim0) =
        ∑ r : Fin 1 → Idx,
          (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
            ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x) (basis q)))
              (fun a : Fin 1 => basis (r a)) *
            componentRSField (I := I) basis A r
              (fun a : Fin 2 => if a = 0 then i else j) := by
          rw [hslots]
          simpa only [component0S_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.fin2_apply_ite] using h
    _ =
      ∑ r : Idx,
        g.inner x (basis q) (basis r) *
          componentRSField (I := I) basis A
            (fun _ : Fin 1 => r)
            (fun a : Fin 2 => if a = 0 then i else j) := by
        rw [sumFinOne]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        congr 1

private theorem traceAlg
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (gInv G : Idx → Idx → Real)
    (C : Idx → Idx → Idx → Real)
    (hInv : ∀ a b : Idx, (∑ q : Idx, gInv a q * G q b) =
      (if a = b then 1 else 0))
    (p : Idx) :
    (∑ q : Idx,
      gInv p q *
        (∑ i : Idx, ∑ j : Idx,
          gInv i j * (∑ r : Idx, G q r * C r i j))) =
      ∑ i : Idx, ∑ j : Idx, gInv i j * C p i j := by
  classical
  calc
    (∑ q : Idx,
      gInv p q *
        (∑ i : Idx, ∑ j : Idx,
          gInv i j * (∑ r : Idx, G q r * C r i j))) =
      ∑ q : Idx,
        ∑ i : Idx,
          ∑ j : Idx,
            ∑ r : Idx,
              gInv p q * (gInv i j * (G q r * C r i j)) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        calc
          gInv p q * (gInv i j * (∑ r : Idx, G q r * C r i j)) =
              (gInv p q * gInv i j) *
                (∑ r : Idx, G q r * C r i j) := by ring
          _ = ∑ r : Idx,
              (gInv p q * gInv i j) * (G q r * C r i j) := by
            rw [Finset.mul_sum]
          _ = ∑ r : Idx,
              gInv p q * (gInv i j * (G q r * C r i j)) := by
            apply Finset.sum_congr rfl
            intro r _
            ring
      _ =
      ∑ i : Idx,
        ∑ j : Idx,
          ∑ r : Idx,
            ∑ q : Idx,
              gInv p q * (gInv i j * (G q r * C r i j)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [Finset.sum_comm]
      _ =
      ∑ i : Idx,
        ∑ j : Idx,
          ∑ r : Idx,
            (∑ q : Idx, gInv p q * G q r) *
              (gInv i j * C r i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro r _
        calc
          ∑ q : Idx, gInv p q * (gInv i j * (G q r * C r i j)) =
              ∑ q : Idx, (gInv p q * G q r) * (gInv i j * C r i j) := by
            apply Finset.sum_congr rfl
            intro q _
            ring
          _ = (∑ q : Idx, gInv p q * G q r) *
              (gInv i j * C r i j) := by
            rw [Finset.sum_mul]
      _ =
      ∑ i : Idx,
        ∑ j : Idx,
          ∑ r : Idx,
            (if p = r then 1 else 0) *
              (gInv i j * C r i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro r _
        rw [hInv p r]
      _ = ∑ i : Idx, ∑ j : Idx, gInv i j * C p i j := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_eq_single p]
        · simp
        · intro r _ hr
          have hpr : p ≠ r := fun h => hr h.symm
          simp [hpr]
        · intro hp
          exact False.elim (hp (Finset.mem_univ _))

theorem connTraceCoeff
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (A : TensorField.TensorRSSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 2 x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx → Idx → Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (p : Idx) :
    basis.repr (connTraceAt (I := I) g A) p =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          componentRSField (I := I) basis A
            (fun _ : Fin 1 => p)
            (fun q : Fin 2 => if q = 0 then i else j) := by
  classical
  let coeff : Idx → Real := fun p0 =>
    ∑ q : Idx,
      gInv p0 q *
        (∑ i : Idx, ∑ j : Idx,
          gInv i j *
            (A (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
                ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x) (basis q))))
              (metricTraceInput (I := I) (basis i) (basis j) Fin.elim0))
  have hvec :
      connTraceAt (I := I) g A =
        ∑ p0 : Idx, coeff p0 • basis p0 := by
    simpa [coeff] using connTraceAt_coord (I := I) g A basis gInv hinv
  have hcoeff :
      basis.repr (connTraceAt (I := I) g A) p = coeff p := by
    rw [hvec]
    rw [map_sum]
    simp only [map_smul, Module.Basis.repr_self]
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
    change (∑ c : Idx, Finsupp.single c (coeff c)) p = coeff p
    rw [Finsupp.finsetSum_apply
      (S := Finset.univ)
      (f := fun c : Idx => (Finsupp.single c (coeff c) : Idx →₀ Real))
      (a := p)]
    calc
      (∑ c : Idx, (Finsupp.single c (coeff c) : Idx →₀ Real) p) =
          (Finsupp.single p (coeff p) : Idx →₀ Real) p := by
        refine Finset.sum_eq_single
          (s := Finset.univ)
          (f := fun c : Idx => (Finsupp.single c (coeff c) : Idx →₀ Real) p)
          (a := p) ?_ ?_
        · intro b _ hb
          simpa using
            (Finsupp.single_eq_of_ne hb.symm :
              (Finsupp.single b (coeff b) : Idx →₀ Real) p = 0)
        · intro hp
          exact False.elim (hp (Finset.mem_univ _))
      _ = coeff p := by
        rw [Finsupp.single_eq_same]
  rw [hcoeff]
  dsimp [coeff]
  simp_rw [traceFlat_apply_sum (I := I) g A basis]
  exact traceAlg gInv (fun q r => g.inner x (basis q) (basis r))
    (fun r i j =>
      componentRSField (I := I) basis A
        (fun _ : Fin 1 => r)
        (fun q : Fin 2 => if q = 0 then i else j))
    (fun a b => (hinv a b).1) p

private theorem trace02_eventually
    (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (x₀ : M) :
    (fun y : M => metricTracePair0SAt (I := I) g (A y)) =ᶠ[nhds x₀]
      fun y : M =>
        ∑ i : CoordinateIdx (𝕜 := Real) E,
          ∑ j : CoordinateIdx (𝕜 := Real) E,
            MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀ i j
                (extChartAt I x₀ y) *
              A y
                (fun q : Fin 2 =>
                  coordinateFrameAt (I := I) x₀ (if q = 0 then i else j) y) := by
  classical
  filter_upwards
    [(coordinateFrameSet_open (I := I) x₀).mem_nhds
      (coordinateFrameAt_mem (I := I) x₀)] with y hy
  let basis := coordinateFrameAtBasis (I := I) x₀ hy
  let gInv : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real :=
    fun i j =>
      MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀ i j
        (extChartAt I x₀ y)
  have htrace :=
    metricTracePair0SAt_eq_sum_basis (I := I) g basis gInv
      (MetricCompatibility.gInvBasisAt (I := I) g x₀ hy) (A y)
  calc
    metricTracePair0SAt (I := I) g (A y) =
        ∑ i : CoordinateIdx (𝕜 := Real) E,
          ∑ j : CoordinateIdx (𝕜 := Real) E,
            gInv i j * A y (vec2 (I := I) (basis i) (basis j)) := htrace
    _ =
        ∑ i : CoordinateIdx (𝕜 := Real) E,
          ∑ j : CoordinateIdx (𝕜 := Real) E,
            MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀ i j
                (extChartAt I x₀ y) *
              A y
                (fun q : Fin 2 =>
                  coordinateFrameAt (I := I) x₀ (if q = 0 then i else j) y) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      apply congrArg
      funext q
      fin_cases q <;>
        simp [basis, coordinateFrameAt_basis_apply, DifferentialGeometry.Geometry.Curvature.vec2]

theorem trace02_smooth
    (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2) :
    ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun x : M => metricTracePair0SAt (I := I) g (A x)) := by
  classical
  intro x₀
  have hRhs :
      ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M =>
          ∑ i : CoordinateIdx (𝕜 := Real) E,
            ∑ j : CoordinateIdx (𝕜 := Real) E,
              MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀ i j
                  (extChartAt I x₀ y) *
                A y
        (fun q : Fin 2 =>
          coordinateFrameAt (I := I) x₀ (if q = 0 then i else j) y))
        x₀ := by
    refine ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ => ?_
    have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
      change IsManifold I ∞ M
      infer_instance
    exact (MetricCompatibility.gInvComp_contMDiffAt (I := I) g x₀ i j).mul
      (DifferentialGeometry.Geometry.Coordinates.NablaComponents.tensor0S_eval_coordinateFrame_contMDiffAt
        (𝕜 := Real) (I := I) (M := M) A x₀
        (fun q : Fin 2 => if q = 0 then i else j))
  exact hRhs.congr_of_eventuallyEq (trace02_eventually (I := I) g A x₀)

private theorem normSq02_eventually
    (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (x₀ : M) :
    (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y 2 (A y)) =ᶠ[nhds x₀]
      fun y : M =>
        ∑ i : CoordinateIdx (𝕜 := Real) E,
          ∑ j : CoordinateIdx (𝕜 := Real) E,
            ∑ k : CoordinateIdx (𝕜 := Real) E,
              ∑ l : CoordinateIdx (𝕜 := Real) E,
                MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀ i k
                    (extChartAt I x₀ y) *
                  MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀ j l
                    (extChartAt I x₀ y) *
                  A y (fun q : Fin 2 =>
                    coordinateFrameAt (I := I) x₀ (if q = 0 then i else j) y) *
                  A y (fun q : Fin 2 =>
                    coordinateFrameAt (I := I) x₀ (if q = 0 then k else l) y) := by
  classical
  filter_upwards
    [(coordinateFrameSet_open (I := I) x₀).mem_nhds
      (coordinateFrameAt_mem (I := I) x₀)] with y hy
  let basis := coordinateFrameAtBasis (I := I) x₀ hy
  let gInv : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real :=
    fun i j =>
      MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀ i j
        (extChartAt I x₀ y)
  have hsq :=
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_two_eq_coord (I := I) g y basis gInv
      (MetricCompatibility.gInvBasisAt (I := I) g x₀ hy) (A y)
  rw [hsq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have e1 : (fun a : Fin 2 => if a = 0 then basis i else basis j)
      = (fun q : Fin 2 => coordinateFrameAt (I := I) x₀ (if q = 0 then i else j) y) := by
    funext q; fin_cases q <;> simp [basis, coordinateFrameAt_basis_apply]
  have e2 : (fun a : Fin 2 => if a = 0 then basis k else basis l)
      = (fun q : Fin 2 => coordinateFrameAt (I := I) x₀ (if q = 0 then k else l) y) := by
    funext q; fin_cases q <;> simp [basis, coordinateFrameAt_basis_apply]
  rw [e1, e2]

theorem contMDiff_normSq_twoTensor
    (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2) :
    ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun x : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2 (A x)) := by
  classical
  intro x₀
  have hRhs :
      ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M =>
          ∑ i : CoordinateIdx (𝕜 := Real) E,
            ∑ j : CoordinateIdx (𝕜 := Real) E,
              ∑ k : CoordinateIdx (𝕜 := Real) E,
                ∑ l : CoordinateIdx (𝕜 := Real) E,
                  MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀ i k
                      (extChartAt I x₀ y) *
                    MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀ j l
                      (extChartAt I x₀ y) *
                    A y (fun q : Fin 2 =>
                      coordinateFrameAt (I := I) x₀ (if q = 0 then i else j) y) *
                    A y (fun q : Fin 2 =>
                      coordinateFrameAt (I := I) x₀ (if q = 0 then k else l) y))
        x₀ := by
    refine ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ =>
      ContMDiffAt.sum fun k _ => ContMDiffAt.sum fun l _ => ?_
    have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
      change IsManifold I ∞ M
      infer_instance
    exact (((MetricCompatibility.gInvComp_contMDiffAt (I := I) g x₀ i k).mul
        (MetricCompatibility.gInvComp_contMDiffAt (I := I) g x₀ j l)).mul
        (DifferentialGeometry.Geometry.Coordinates.NablaComponents.tensor0S_eval_coordinateFrame_contMDiffAt
          (𝕜 := Real) (I := I) (M := M) A x₀
          (fun q : Fin 2 => if q = 0 then i else j))).mul
      (DifferentialGeometry.Geometry.Coordinates.NablaComponents.tensor0S_eval_coordinateFrame_contMDiffAt
        (𝕜 := Real) (I := I) (M := M) A x₀
        (fun q : Fin 2 => if q = 0 then k else l))
  exact hRhs.congr_of_eventuallyEq (normSq02_eventually (I := I) g A x₀)

private theorem normSq0S_eventually
    (g : SmoothRiemannianMetric I M) {s : Nat}
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x₀ : M) :
    (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g y s (A y)) =ᶠ[nhds x₀]
      fun y : M =>
        ∑ I0 : Fin s → CoordinateIdx (𝕜 := Real) E,
          ∑ J0 : Fin s → CoordinateIdx (𝕜 := Real) E,
            (∏ a : Fin s,
                MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀
                  (I0 a) (J0 a) (extChartAt I x₀ y)) *
              A y (fun a : Fin s => coordinateFrameAt (I := I) x₀ (I0 a) y) *
              A y (fun a : Fin s => coordinateFrameAt (I := I) x₀ (J0 a) y) := by
  classical
  filter_upwards
    [(coordinateFrameSet_open (I := I) x₀).mem_nhds
      (coordinateFrameAt_mem (I := I) x₀)] with y hy
  let basis := coordinateFrameAtBasis (I := I) x₀ hy
  let gInv : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real :=
    fun i j =>
      MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀ i j
        (extChartAt I x₀ y)
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_coord (I := I) g y s basis gInv
    (MetricCompatibility.gInvBasisAt (I := I) g x₀ hy) (A y)]
  unfold DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.coordInner0S DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent
  refine Finset.sum_congr rfl fun I0 _ => Finset.sum_congr rfl fun J0 _ => ?_
  have hI : (fun a : Fin s => basis (I0 a)) =
      (fun a : Fin s => coordinateFrameAt (I := I) x₀ (I0 a) y) := by
    funext a
    simp [basis, coordinateFrameAt_basis_apply]
  have hJ : (fun a : Fin s => basis (J0 a)) =
      (fun a : Fin s => coordinateFrameAt (I := I) x₀ (J0 a) y) := by
    funext a
    simp [basis, coordinateFrameAt_basis_apply]
  rw [hI, hJ]

theorem normSq0S_smooth {s : Nat}
    (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun x : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x s (A x)) := by
  classical
  intro x₀
  have hRhs :
      ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M =>
          ∑ I0 : Fin s → CoordinateIdx (𝕜 := Real) E,
            ∑ J0 : Fin s → CoordinateIdx (𝕜 := Real) E,
              (∏ a : Fin s,
                  MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀
                    (I0 a) (J0 a) (extChartAt I x₀ y)) *
                A y (fun a : Fin s => coordinateFrameAt (I := I) x₀ (I0 a) y) *
                A y (fun a : Fin s => coordinateFrameAt (I := I) x₀ (J0 a) y))
        x₀ := by
    refine ContMDiffAt.sum fun I0 _ => ContMDiffAt.sum fun J0 _ => ?_
    have hInv :
        ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (fun y : M =>
            ∏ a : Fin s,
              MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀
                (I0 a) (J0 a) (extChartAt I x₀ y)) x₀ := by
      exact ContMDiffAt.prod fun a _ =>
        MetricCompatibility.gInvComp_contMDiffAt (I := I) g x₀ (I0 a) (J0 a)
    exact ((hInv.mul
      (DifferentialGeometry.Geometry.Coordinates.NablaComponents.tensor0S_eval_coordinateFrame_contMDiffAt
        (𝕜 := Real) (I := I) (M := M) A x₀ I0)).mul
      (DifferentialGeometry.Geometry.Coordinates.NablaComponents.tensor0S_eval_coordinateFrame_contMDiffAt
        (𝕜 := Real) (I := I) (M := M) A x₀ J0))
  exact hRhs.congr_of_eventuallyEq (normSq0S_eventually (I := I) g A x₀)

theorem connTraceCoeff_eventually
    (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.TensorRSField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 2)
    (x₀ : M) (p : CoordinateIdx (𝕜 := Real) E) :
    (fun y : M =>
        (coordinateFrameAt_isLocalFrame (I := I) x₀).coeff p y
          (connTraceAt (I := I) g (A y))) =ᶠ[nhds x₀]
      fun y : M =>
        ∑ i : CoordinateIdx (𝕜 := Real) E,
          ∑ j : CoordinateIdx (𝕜 := Real) E,
            MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀ i j
                (extChartAt I x₀ y) *
              (A y
                (TensorField.Tensor0SSpace.constInChart (𝕜 := Real) (E := E) (H := H)
                  (I := I) (M := M) 1 x₀
                  ((continuousMultilinearMapBasis
                    (𝕜 := Real) (F := E) (Module.finBasis Real E) 1)
                    (fun _ : Fin 1 => p)) y))
                (fun q : Fin 2 =>
                  coordinateFrameAt (I := I) x₀ (if q = 0 then i else j) y) := by
  classical
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    change IsManifold I ∞ M
    infer_instance
  filter_upwards
    [(coordinateFrameSet_open (I := I) x₀).mem_nhds
      (coordinateFrameAt_mem (I := I) x₀)] with y hy
  let basis := coordinateFrameAtBasis (I := I) x₀ hy
  let gInv : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real :=
    fun i j =>
      MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀ i j
        (extChartAt I x₀ y)
  have hcoeff :=
    connTraceCoeff (I := I) g (A y) basis gInv
      (MetricCompatibility.gInvBasisAt (I := I) g x₀ hy) p
  calc
    (coordinateFrameAt_isLocalFrame (I := I) x₀).coeff p y
        (connTraceAt (I := I) g (A y))
        =
          basis.repr (connTraceAt (I := I) g (A y)) p := by
            simp [basis, coordinateFrameAtBasis, IsLocalFrameOn.coeff, hy]
    _ =
        ∑ i : CoordinateIdx (𝕜 := Real) E,
          ∑ j : CoordinateIdx (𝕜 := Real) E,
            gInv i j *
              componentRSField (I := I) basis (A y)
                (fun _ : Fin 1 => p)
                (fun q : Fin 2 => if q = 0 then i else j) := hcoeff
    _ =
        ∑ i : CoordinateIdx (𝕜 := Real) E,
          ∑ j : CoordinateIdx (𝕜 := Real) E,
            MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀ i j
                (extChartAt I x₀ y) *
              (A y
                (TensorField.Tensor0SSpace.constInChart (𝕜 := Real) (E := E) (H := H)
                  (I := I) (M := M) 1 x₀
                  ((continuousMultilinearMapBasis
                    (𝕜 := Real) (F := E) (Module.finBasis Real E) 1)
                    (fun _ : Fin 1 => p)) y))
                (fun q : Fin 2 =>
                  coordinateFrameAt (I := I) x₀ (if q = 0 then i else j) y) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          congr 1
          have hconst :=
            NablaComponents.TensorRS.constInChart_basisTensor0S_coordFrame (𝕜 := Real) (I := I)
              (M := M) (r := 1) x₀ hy (fun _ : Fin 1 => p)
          simp [basis, componentRSField_apply, coordinateFrameAt_basis_apply,
            hconst]

theorem connTraceCoeff_contMDiffAt
    (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.TensorRSField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 2)
    (x₀ : M) (p : CoordinateIdx (𝕜 := Real) E) :
    ContMDiffAt I 𝓘(Real, Real) ∞
      (fun y : M =>
        (coordinateFrameAt_isLocalFrame (I := I) x₀).coeff p y
          (connTraceAt (I := I) g (A y))) x₀ := by
  classical
  have hRhs :
      ContMDiffAt I 𝓘(Real, Real) ∞
        (fun y : M =>
          ∑ i : CoordinateIdx (𝕜 := Real) E,
            ∑ j : CoordinateIdx (𝕜 := Real) E,
              MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀ i j
                  (extChartAt I x₀ y) *
                (A y
                  (TensorField.Tensor0SSpace.constInChart (𝕜 := Real) (E := E) (H := H)
                    (I := I) (M := M) 1 x₀
                    ((continuousMultilinearMapBasis
                      (𝕜 := Real) (F := E) (Module.finBasis Real E) 1)
                      (fun _ : Fin 1 => p)) y))
                  (fun q : Fin 2 =>
                    coordinateFrameAt (I := I) x₀ (if q = 0 then i else j) y))
        x₀ := by
    refine ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ => ?_
    have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
      change IsManifold I ∞ M
      infer_instance
    exact (MetricCompatibility.gInvComp_contMDiffAt (I := I) g x₀ i j).mul
      (NablaComponents.TensorRS.tensorRS_eval_constInChart_coordinateFrame_contMDiffAt
        (𝕜 := Real) (I := I) (M := M) A x₀
        (fun _ : Fin 1 => p)
        (fun q : Fin 2 => if q = 0 then i else j))
  exact hRhs.congr_of_eventuallyEq
    (connTraceCoeff_eventually (I := I) g A x₀ p)

def connTraceField
    (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.TensorRSField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 2) :
    ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) := by
  refine ⟨fun x : M => connTraceAt (I := I) g (A x), ?_⟩
  intro x₀
  exact (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt_of_coeff
    (fun p => connTraceCoeff_contMDiffAt (I := I) g A x₀ p)
    ((coordinateFrameSet_open (I := I) x₀).mem_nhds
      (coordinateFrameAt_mem (I := I) x₀))

@[simp] theorem connTraceField_apply
    (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.TensorRSField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 2)
    (x : M) :
    connTraceField (I := I) g A x = connTraceAt (I := I) g (A x) := rfl

theorem connTraceField_coord
    (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.TensorRSField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 2)
    (x₀ : M) {x : M} (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (p : CoordinateIdx (𝕜 := Real) E) :
    (coordinateFrameAt_isLocalFrame (I := I) x₀).coeff p x
        (connTraceField (I := I) g A x) =
      ∑ i : CoordinateIdx (𝕜 := Real) E,
        ∑ j : CoordinateIdx (𝕜 := Real) E,
          MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀ i j
              (extChartAt I x₀ x) *
            componentRSField (I := I) (coordinateFrameAtBasis (I := I) x₀ hx)
              (A x) (fun _ : Fin 1 => p)
              (fun q : Fin 2 => if q = 0 then i else j) := by
  classical
  let basis := coordinateFrameAtBasis (I := I) x₀ hx
  let gInv : CoordinateIdx (𝕜 := Real) E → CoordinateIdx (𝕜 := Real) E → Real :=
    fun i j =>
      MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀ i j
        (extChartAt I x₀ x)
  have hcoeff :=
    connTraceCoeff (I := I) g (A x) basis gInv
      (MetricCompatibility.gInvBasisAt (I := I) g x₀ hx) p
  calc
    (coordinateFrameAt_isLocalFrame (I := I) x₀).coeff p x
        (connTraceField (I := I) g A x)
        =
          basis.repr (connTraceAt (I := I) g (A x)) p := by
            simp [basis, coordinateFrameAtBasis, IsLocalFrameOn.coeff, hx]
    _ =
      ∑ i : CoordinateIdx (𝕜 := Real) E,
        ∑ j : CoordinateIdx (𝕜 := Real) E,
          gInv i j *
            componentRSField (I := I) basis (A x) (fun _ : Fin 1 => p)
              (fun q : Fin 2 => if q = 0 then i else j) := hcoeff
    _ =
      ∑ i : CoordinateIdx (𝕜 := Real) E,
        ∑ j : CoordinateIdx (𝕜 := Real) E,
          MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x₀ i j
              (extChartAt I x₀ x) *
            componentRSField (I := I) (coordinateFrameAtBasis (I := I) x₀ hx)
              (A x) (fun _ : Fin 1 => p)
              (fun q : Fin 2 => if q = 0 then i else j) := rfl

private theorem coordinateFrameAt_coeff_one_eq
    (x₀ : M) {x : M} (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (v : TangentSpace I x) (p : CoordinateIdx (𝕜 := Real) E) :
    (coordinateFrameAt_isLocalFrame_one (I := I) x₀).coeff p x v =
      (coordinateFrameAt_isLocalFrame (I := I) x₀).coeff p x v := by
  classical
  have hbasis :
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀).toBasisAt hx =
        (coordinateFrameAt_isLocalFrame (I := I) x₀).toBasisAt hx := by
    unfold IsLocalFrameOn.toBasisAt
    congr 1
  unfold IsLocalFrameOn.coeff
  rw [dite_eq_left hx, dite_eq_left hx, hbasis]

def gInvFun
    (g : SmoothRiemannianMetric I M)
    (x : M) (i j : CoordinateIdx (𝕜 := Real) E) : M -> Real :=
  fun y : M =>
    MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x i j (extChartAt I x y)

def compFun
    (A : TensorField.Coordinates.Field.TensorRSField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 1 2)
    (x : M) (p i j : CoordinateIdx (𝕜 := Real) E) : M -> Real :=
  fun y : M =>
    (A y
      (TensorField.Tensor0SSpace.constInChart (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 1 x
        ((continuousMultilinearMapBasis
          (𝕜 := Real) (F := E) (Module.finBasis Real E) 1)
          (fun _ : Fin 1 => p)) y))
      (fun q : Fin 2 =>
        coordinateFrameAt (I := I) x (if q = 0 then i else j) y)

theorem connTraceCoeff_one_eventually
    (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.TensorRSField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 1 2)
    (x₀ : M) (p : CoordinateIdx (𝕜 := Real) E) :
    (fun y : M =>
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀).coeff p y
          ((connTraceField (I := I) g A).toFun y))
      =ᶠ[nhds x₀]
      fun y : M =>
        ∑ i : CoordinateIdx (𝕜 := Real) E,
          ∑ j : CoordinateIdx (𝕜 := Real) E,
            gInvFun (I := I) g x₀ i j y * compFun (I := I) A x₀ p i j y := by
  classical
  have hcoeff := connTraceCoeff_eventually (I := I) g A x₀ p
  filter_upwards
    [(coordinateFrameSet_open (I := I) x₀).mem_nhds
      (coordinateFrameAt_mem (I := I) x₀), hcoeff] with y hy hcoeff_y
  rw [coordinateFrameAt_coeff_one_eq (I := I) x₀ hy _ p]
  rw [show ((connTraceField (I := I) g A).toFun y) = connTraceAt (I := I) g (A y) from rfl]
  exact hcoeff_y

private theorem traceCancelAlg_aux
    {ι : Type*} [Fintype ι]
    (G V DU : ι → ι → Real)
    (Γ : ι → ι → Real)
    (hDU : ∀ p l : ι,
      DU p l =
        -((∑ a : ι, Γ a p * G a l) +
          (∑ a : ι, Γ a l * G p a))) :
    (∑ p : ι, ∑ l : ι, DU p l * V p l) =
      -∑ p : ι, ∑ l : ι,
        G p l *
          ((∑ a : ι, Γ p a * V a l) +
           (∑ a : ι, Γ l a * V p a)) := by
  classical
  have hfirst :
      (∑ p : ι, ∑ l : ι,
        (∑ a : ι, Γ a p * G a l) * V p l) =
        ∑ p : ι, ∑ l : ι,
          G p l * (∑ a : ι, Γ p a * V a l) := by
    calc
      (∑ p : ι, ∑ l : ι,
        (∑ a : ι, Γ a p * G a l) * V p l)
          =
        ∑ p : ι, ∑ l : ι, ∑ a : ι,
          Γ a p * G a l * V p l := by
            refine Finset.sum_congr rfl fun p _ => ?_
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ a : ι, ∑ l : ι, ∑ p : ι,
          Γ a p * G a l * V p l := by
            calc
              (∑ p : ι, ∑ l : ι, ∑ a : ι,
                Γ a p * G a l * V p l)
                  =
                ∑ p : ι, ∑ a : ι, ∑ l : ι,
                  Γ a p * G a l * V p l := by
                    refine Finset.sum_congr rfl fun p _ => ?_
                    rw [Finset.sum_comm]
              _ = ∑ a : ι, ∑ p : ι, ∑ l : ι,
                  Γ a p * G a l * V p l := by
                    rw [Finset.sum_comm]
              _ = ∑ a : ι, ∑ l : ι, ∑ p : ι,
                  Γ a p * G a l * V p l := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.sum_comm]
      _ = ∑ p : ι, ∑ l : ι, ∑ a : ι,
          Γ p a * G p l * V a l := by
            simp
      _ = ∑ p : ι, ∑ l : ι,
          G p l * (∑ a : ι, Γ p a * V a l) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            ring_nf
  have hsecond :
      (∑ p : ι, ∑ l : ι,
        (∑ a : ι, Γ a l * G p a) * V p l) =
        ∑ p : ι, ∑ l : ι,
          G p l * (∑ a : ι, Γ l a * V p a) := by
    calc
      (∑ p : ι, ∑ l : ι,
        (∑ a : ι, Γ a l * G p a) * V p l)
          =
        ∑ p : ι, ∑ l : ι, ∑ a : ι,
          Γ a l * G p a * V p l := by
            refine Finset.sum_congr rfl fun p _ => ?_
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ p : ι, ∑ a : ι, ∑ l : ι,
          Γ a l * G p a * V p l := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ p : ι, ∑ l : ι, ∑ a : ι,
          Γ l a * G p l * V p a := by
            simp
      _ = ∑ p : ι, ∑ l : ι,
          G p l * (∑ a : ι, Γ l a * V p a) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            ring_nf
  calc
    (∑ p : ι, ∑ l : ι, DU p l * V p l)
        =
      ∑ p : ι, ∑ l : ι,
        -((∑ a : ι, Γ a p * G a l) +
          (∑ a : ι, Γ a l * G p a)) * V p l := by
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hDU p l]
    _ =
      -((∑ p : ι, ∑ l : ι,
          (∑ a : ι, Γ a p * G a l) * V p l) +
        (∑ p : ι, ∑ l : ι,
          (∑ a : ι, Γ a l * G p a) * V p l)) := by
        simp [add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    _ =
      -((∑ p : ι, ∑ l : ι,
          G p l * (∑ a : ι, Γ p a * V a l)) +
        (∑ p : ι, ∑ l : ι,
          G p l * (∑ a : ι, Γ l a * V p a))) := by
        rw [hfirst, hsecond]
    _ =
      -∑ p : ι, ∑ l : ι,
        G p l *
          ((∑ a : ι, Γ p a * V a l) +
           (∑ a : ι, Γ l a * V p a)) := by
        simp [Finset.sum_add_distrib, mul_add]

private theorem traceUpperAlg_aux
    {Idx : Type*} [Fintype Idx]
    (A : Idx -> Idx -> Idx -> Real)
    (Gamma : Idx -> Idx -> Idx -> Real)
    (hGamma : ∀ d a k : Idx, Gamma d a k = Gamma a d k)
    (i j : Idx) :
    (∑ d : Idx, ∑ a : Idx, Gamma d a d * A a i j) =
      ∑ d : Idx, A d i j * (∑ a : Idx, Gamma d a a) := by
  classical
  calc
    (∑ d : Idx, ∑ a : Idx, Gamma d a d * A a i j)
        =
      ∑ a : Idx, ∑ d : Idx, Gamma d a d * A a i j := by
      rw [Finset.sum_comm]
    _ =
      ∑ a : Idx, ∑ d : Idx, Gamma a d d * A a i j := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hGamma d a d]
    _ =
      ∑ a : Idx, A a i j * (∑ d : Idx, Gamma a d d) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    _ =
      ∑ d : Idx, A d i j * (∑ a : Idx, Gamma d a a) := rfl

private theorem traceNablaAlg_aux
    {Idx : Type*} [Fintype Idx]
    (A : Idx -> Idx -> Idx -> Real)
    (dA nablaA : Idx -> Idx -> Idx -> Idx -> Real)
    (Gamma : Idx -> Idx -> Idx -> Real)
    (hA : ∀ d k i j : Idx,
      nablaA d k i j =
        dA d k i j +
          (∑ a : Idx, Gamma d a k * A a i j) -
          (∑ a : Idx, Gamma d i a * A k a j) -
          (∑ a : Idx, Gamma d j a * A k i a))
    (hGamma : ∀ d a k : Idx, Gamma d a k = Gamma a d k)
    (i j : Idx) :
    (∑ d : Idx, nablaA d d i j) =
      (∑ d : Idx, dA d d i j) +
        (∑ d : Idx, A d i j * (∑ a : Idx, Gamma d a a)) -
        (∑ d : Idx,
          ((∑ a : Idx, Gamma d i a * A d a j) +
           (∑ a : Idx, Gamma d j a * A d i a))) := by
  classical
  calc
    (∑ d : Idx, nablaA d d i j)
        =
      ∑ d : Idx,
        (dA d d i j +
          (∑ a : Idx, Gamma d a d * A a i j) -
          (∑ a : Idx, Gamma d i a * A d a j) -
          (∑ a : Idx, Gamma d j a * A d i a)) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hA d d i j]
    _ =
      (∑ d : Idx, dA d d i j) +
        (∑ d : Idx, ∑ a : Idx, Gamma d a d * A a i j) -
        (∑ d : Idx,
          ((∑ a : Idx, Gamma d i a * A d a j) +
           (∑ a : Idx, Gamma d j a * A d i a))) := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    _ =
      (∑ d : Idx, dA d d i j) +
        (∑ d : Idx, A d i j * (∑ a : Idx, Gamma d a a)) -
        (∑ d : Idx,
          ((∑ a : Idx, Gamma d i a * A d a j) +
           (∑ a : Idx, Gamma d j a * A d i a))) := by
      rw [traceUpperAlg_aux A Gamma hGamma i j]

theorem connTraceUTrace
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (g : SmoothRiemannianMetric I M)
    (A : TensorField.Coordinates.Field.TensorRSField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 1 2)
    (gInvDeriv :
      CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real)
    (x : M)
    (hginvDeriv :
      ∀ d i j : CoordinateIdx (𝕜 := Real) E,
        gInvDeriv d i j =
          mvfderiv (I := I)
            (fun y : M =>
              MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x i j
                (extChartAt I x y))
            x (coordinateFrameAt (I := I) x d x))
    (hzero :
      ∀ d i j : CoordinateIdx (𝕜 := Real) E,
        MetricCompatibility.inverseMetricCovDerivForMetricCompInFrame
          (I := I)
          (fun y : M => fun a b : CoordinateIdx (𝕜 := Real) E =>
            MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x a b
              (extChartAt I x y))
          cov (coordinateFrameAt (I := I) x)
          (coordinateFrameAt_isLocalFrame_one (I := I) x)
          x d i j = 0) :
    ∀ d : CoordinateIdx (𝕜 := Real) E,
      (∑ i : CoordinateIdx (𝕜 := Real) E,
        ∑ j : CoordinateIdx (𝕜 := Real) E,
          gInvDeriv d i j *
            componentRS (I := I)
              (coordinateFrameAtBasis (I := I) x
                (coordinateFrameAt_mem (I := I) x))
              (A x) (fun _ : Fin 1 => d)
              (fun q : Fin 2 => if q = 0 then i else j)) =
        -∑ i : CoordinateIdx (𝕜 := Real) E,
          ∑ j : CoordinateIdx (𝕜 := Real) E,
            MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x i j
                (extChartAt I x x) *
              ((∑ a : CoordinateIdx (𝕜 := Real) E,
                Connection.christoffelSymbolInFrame cov
                  (coordinateFrameAt (I := I) x)
                  (coordinateFrameAt_isLocalFrame_one (I := I) x) x d i a *
                  componentRS (I := I)
                    (coordinateFrameAtBasis (I := I) x
                      (coordinateFrameAt_mem (I := I) x))
                    (A x) (fun _ : Fin 1 => d)
                    (fun q : Fin 2 => if q = 0 then a else j)) +
               (∑ a : CoordinateIdx (𝕜 := Real) E,
                Connection.christoffelSymbolInFrame cov
                  (coordinateFrameAt (I := I) x)
                  (coordinateFrameAt_isLocalFrame_one (I := I) x) x d j a *
                  componentRS (I := I)
                    (coordinateFrameAtBasis (I := I) x
                      (coordinateFrameAt_mem (I := I) x))
                    (A x) (fun _ : Fin 1 => d)
                    (fun q : Fin 2 => if q = 0 then i else a))) := by
  classical
  intro d
  let Acomp : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun i j =>
      componentRS (I := I)
        (coordinateFrameAtBasis (I := I) x (coordinateFrameAt_mem (I := I) x))
        (A x) (fun _ : Fin 1 => d) (fun q : Fin 2 => if q = 0 then i else j)
  let DU : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun p l =>
      mvfderiv (I := I)
        (fun y : M =>
          MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x p l
            (extChartAt I x y))
        x (coordinateFrameAt (I := I) x d x)
  let G : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun p l => MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x p l (extChartAt I x x)
  let Γ : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun a c =>
      Connection.christoffelSymbolInFrame cov (coordinateFrameAt (I := I) x)
        (coordinateFrameAt_isLocalFrame_one (I := I) x) x d a c
  have hDU : ∀ p l : CoordinateIdx (𝕜 := Real) E,
      DU p l =
        -((∑ a : CoordinateIdx (𝕜 := Real) E, Γ a p * G a l) +
          (∑ a : CoordinateIdx (𝕜 := Real) E, Γ a l * G p a)) := by
    intro p l
    have hz := hzero d p l
    unfold MetricCompatibility.inverseMetricCovDerivForMetricCompInFrame at hz
    change DU p l +
        (∑ a : CoordinateIdx (𝕜 := Real) E, Γ a p * G a l) +
        (∑ a : CoordinateIdx (𝕜 := Real) E, Γ a l * G p a) = 0 at hz
    linarith
  have hcancel := traceCancelAlg_aux G Acomp DU Γ hDU
  simpa only [hginvDeriv, Acomp, DU, G, Γ] using hcancel

theorem connTraceATrace
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (A : TensorField.Coordinates.Field.TensorRSField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 1 2)
    (nablaChristoffelVariation :
      M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (componentDeriv :
      CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (x : M)
    (hNabla : ∀ d k i j : CoordinateIdx (𝕜 := Real) E,
      nablaChristoffelVariation x d k i j =
        componentDeriv d k i j +
          (∑ a : CoordinateIdx (𝕜 := Real) E,
            Connection.christoffelSymbolInFrame cov
              (coordinateFrameAt (I := I) x)
              (coordinateFrameAt_isLocalFrame_one (I := I) x) x d a k *
              componentRS (I := I)
                (coordinateFrameAtBasis (I := I) x
                  (coordinateFrameAt_mem (I := I) x))
                (A x) (fun _ : Fin 1 => a)
                (fun q : Fin 2 => if q = 0 then i else j)) -
          (∑ a : CoordinateIdx (𝕜 := Real) E,
            Connection.christoffelSymbolInFrame cov
              (coordinateFrameAt (I := I) x)
              (coordinateFrameAt_isLocalFrame_one (I := I) x) x d i a *
              componentRS (I := I)
                (coordinateFrameAtBasis (I := I) x
                  (coordinateFrameAt_mem (I := I) x))
                (A x) (fun _ : Fin 1 => k)
                (fun q : Fin 2 => if q = 0 then a else j)) -
          (∑ a : CoordinateIdx (𝕜 := Real) E,
            Connection.christoffelSymbolInFrame cov
              (coordinateFrameAt (I := I) x)
              (coordinateFrameAt_isLocalFrame_one (I := I) x) x d j a *
              componentRS (I := I)
                (coordinateFrameAtBasis (I := I) x
                  (coordinateFrameAt_mem (I := I) x))
                (A x) (fun _ : Fin 1 => k)
                (fun q : Fin 2 => if q = 0 then i else a)))
    (hGamma : ∀ d a k : CoordinateIdx (𝕜 := Real) E,
      Connection.christoffelSymbolInFrame cov
        (coordinateFrameAt (I := I) x)
        (coordinateFrameAt_isLocalFrame_one (I := I) x) x d a k =
      Connection.christoffelSymbolInFrame cov
        (coordinateFrameAt (I := I) x)
        (coordinateFrameAt_isLocalFrame_one (I := I) x) x a d k) :
    ∀ i j : CoordinateIdx (𝕜 := Real) E,
      (∑ d : CoordinateIdx (𝕜 := Real) E,
        nablaChristoffelVariation x d d i j) =
        (∑ d : CoordinateIdx (𝕜 := Real) E, componentDeriv d d i j) +
          (∑ d : CoordinateIdx (𝕜 := Real) E,
            componentRS (I := I)
              (coordinateFrameAtBasis (I := I) x
                (coordinateFrameAt_mem (I := I) x))
              (A x) (fun _ : Fin 1 => d)
              (fun q : Fin 2 => if q = 0 then i else j) *
              (∑ a : CoordinateIdx (𝕜 := Real) E,
                Connection.christoffelSymbolInFrame cov
                  (coordinateFrameAt (I := I) x)
                  (coordinateFrameAt_isLocalFrame_one (I := I) x) x d a a)) -
          (∑ d : CoordinateIdx (𝕜 := Real) E,
            ((∑ a : CoordinateIdx (𝕜 := Real) E,
              Connection.christoffelSymbolInFrame cov
                (coordinateFrameAt (I := I) x)
                (coordinateFrameAt_isLocalFrame_one (I := I) x) x d i a *
                componentRS (I := I)
                  (coordinateFrameAtBasis (I := I) x
                    (coordinateFrameAt_mem (I := I) x))
                  (A x) (fun _ : Fin 1 => d)
                  (fun q : Fin 2 => if q = 0 then a else j)) +
             (∑ a : CoordinateIdx (𝕜 := Real) E,
              Connection.christoffelSymbolInFrame cov
                (coordinateFrameAt (I := I) x)
                (coordinateFrameAt_isLocalFrame_one (I := I) x) x d j a *
                componentRS (I := I)
                  (coordinateFrameAtBasis (I := I) x
                    (coordinateFrameAt_mem (I := I) x))
                  (A x) (fun _ : Fin 1 => d)
                  (fun q : Fin 2 => if q = 0 then i else a)))) := by
  classical
  intro i j
  let Acomp :
      CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real := fun p i j =>
    componentRS (I := I)
      (coordinateFrameAtBasis (I := I) x (coordinateFrameAt_mem (I := I) x))
      (A x) (fun _ : Fin 1 => p) (fun q : Fin 2 => if q = 0 then i else j)
  let Gamma :
      CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E ->
        CoordinateIdx (𝕜 := Real) E -> Real := fun d a k =>
    Connection.christoffelSymbolInFrame cov
      (coordinateFrameAt (I := I) x)
      (coordinateFrameAt_isLocalFrame_one (I := I) x) x d a k
  exact traceNablaAlg_aux (A := Acomp) (dA := componentDeriv)
    (nablaA := fun d k i j => nablaChristoffelVariation x d k i j)
    (Gamma := Gamma)
    hNabla hGamma i j

end

end DifferentialGeometry.Geometry.Connection.MetricTrace
