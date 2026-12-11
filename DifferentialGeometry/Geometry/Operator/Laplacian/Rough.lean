module

public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough.Defs
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.Inverse
public import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Operator

noncomputable section

open _root_.Bundle DifferentialGeometry.Geometry.TensorField
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

@[simp]
theorem metricTensor0S_apply
    (g : SmoothRiemannianMetric I M) (x : M)
    (v : Fin 2 -> TangentSpace I x) :
    metricTensor0S (I := I) g x v = g.inner x (v 0) (v 1) := by
  unfold metricTensor0S
  change
    ((continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).symm
      (g.inner x (v 0))) (fun i : Fin 1 => v i.succ) =
      g.inner x (v 0) (v 1)
  have htail : (fun i : Fin 1 => v i.succ) = fun _ : Fin 1 => v 1 := by
    funext i
    fin_cases i
    rfl
  rw [htail]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem tensor0SSpace_sum_apply {ι : Type*} [Fintype ι] {x : M} {s : ℕ}
    (T : ι -> Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (v : Fin s -> TangentSpace I x) :
    ((∑ i : ι, T i) v) = ∑ i : ι, (T i) v := by
  classical
  let S : Finset ι := Finset.univ
  change ((∑ i ∈ S, T i) v) = ∑ i ∈ S, (T i) v
  induction S using Finset.induction_on with
  | empty =>
      change
        (0 : ContinuousMultilinearMap Real
          (fun _ : Fin s => TangentSpace I x) Real) v = 0
      simp
  | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change T a v + (∑ i ∈ S, T i) v = T a v + ∑ i ∈ S, T i v
      rw [ih]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem tensor0SSpace_smul_apply {x : M} {s : ℕ}
    (c : Real)
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (v : Fin s -> TangentSpace I x) :
    (c • T) v = c * T v := by
  rfl

theorem freezeFirstTwo0S_neg {x : M} {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) :
    freezeFirstTwo0S (I := I) (-T) tail = -(freezeFirstTwo0S (I := I) T tail) := by
  classical
  let basis : Module.Basis (Fin (Module.finrank Real (TangentSpace I x))) Real
      (TangentSpace I x) :=
    Module.finBasis Real (TangentSpace I x)
  apply Coordinates.ext0S_basis (I := I) basis
  intro slots
  simp only [Coordinates.component0S_apply]
  have hslots :
      (fun a : Fin 2 => basis (slots a)) =
        vec2 (I := I) (basis (slots 0)) (basis (slots 1)) := by
    funext a
    fin_cases a <;> rfl
  rw [hslots, freezeFirstTwo0S_apply]
  change (-T) (metricTraceInput (I := I) (basis (slots 0)) (basis (slots 1)) tail) =
    -((freezeFirstTwo0S (I := I) T tail) (vec2 (I := I) (basis (slots 0)) (basis (slots 1))))
  have h2 :
      (freezeFirstTwo0S (I := I) T tail) (vec2 (I := I) (basis (slots 0)) (basis (slots 1))) =
        T (metricTraceInput (I := I) (basis (slots 0)) (basis (slots 1)) tail) :=
    freezeFirstTwo0S_apply (I := I) T tail (basis (slots 0)) (basis (slots 1))
  calc
    (-T) (metricTraceInput (I := I) (basis (slots 0)) (basis (slots 1)) tail)
        = -(T (metricTraceInput (I := I) (basis (slots 0)) (basis (slots 1)) tail)) := by rfl
    _ = -((freezeFirstTwo0S (I := I) T tail) (vec2 (I := I) (basis (slots 0)) (basis
      (slots 1)))) := by
          congr 1
          exact h2.symm
    _ = (-freezeFirstTwo0S (I := I) T tail) (vec2 (I := I) (basis (slots 0)) (basis
      (slots 1))) := by rfl

theorem freezeFirstTwo0S_add {x : M} {s : ℕ}
    (A B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) :
    freezeFirstTwo0S (I := I) (A + B) tail =
      freezeFirstTwo0S (I := I) A tail + freezeFirstTwo0S (I := I) B tail := by
  classical
  let basis : Module.Basis (Fin (Module.finrank Real (TangentSpace I x))) Real
      (TangentSpace I x) :=
    Module.finBasis Real (TangentSpace I x)
  apply Coordinates.ext0S_basis (I := I) basis
  intro slots
  simp only [Coordinates.component0S_apply]
  have hslots :
      (fun a : Fin 2 => basis (slots a)) =
        vec2 (I := I) (basis (slots 0)) (basis (slots 1)) := by
    funext a
    fin_cases a <;> rfl
  rw [hslots, freezeFirstTwo0S_apply]
  change (A + B) (metricTraceInput (I := I) (basis (slots 0)) (basis (slots 1)) tail) =
    (freezeFirstTwo0S (I := I) A tail) (vec2 (I := I) (basis (slots 0)) (basis (slots 1))) +
      (freezeFirstTwo0S (I := I) B tail) (vec2 (I := I) (basis (slots 0)) (basis (slots 1)))
  have hA :
      (freezeFirstTwo0S (I := I) A tail) (vec2 (I := I) (basis (slots 0)) (basis (slots 1))) =
        A (metricTraceInput (I := I) (basis (slots 0)) (basis (slots 1)) tail) :=
    freezeFirstTwo0S_apply (I := I) A tail (basis (slots 0)) (basis (slots 1))
  have hB :
      (freezeFirstTwo0S (I := I) B tail) (vec2 (I := I) (basis (slots 0)) (basis (slots 1))) =
        B (metricTraceInput (I := I) (basis (slots 0)) (basis (slots 1)) tail) :=
    freezeFirstTwo0S_apply (I := I) B tail (basis (slots 0)) (basis (slots 1))
  calc
    (A + B) (metricTraceInput (I := I) (basis (slots 0)) (basis (slots 1)) tail)
        = A (metricTraceInput (I := I) (basis (slots 0)) (basis (slots 1)) tail) +
            B (metricTraceInput (I := I) (basis (slots 0)) (basis (slots 1)) tail) := by rfl
    _ = (freezeFirstTwo0S (I := I) A tail) (vec2 (I := I) (basis (slots 0)) (basis (slots 1))) +
          (freezeFirstTwo0S (I := I) B tail) (vec2 (I := I) (basis (slots 0)) (basis
            (slots 1))) := by
          rw [hA, hB]

theorem freezeFirstTwo0S_smul {x : M} {s : ℕ} (c : Real)
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) :
    freezeFirstTwo0S (I := I) (c • T) tail = c • freezeFirstTwo0S (I := I) T tail := by
  classical
  let basis : Module.Basis (Fin (Module.finrank Real (TangentSpace I x))) Real
      (TangentSpace I x) :=
    Module.finBasis Real (TangentSpace I x)
  apply Coordinates.ext0S_basis (I := I) basis
  intro slots
  simp only [Coordinates.component0S_apply]
  have hslots :
      (fun a : Fin 2 => basis (slots a)) =
        vec2 (I := I) (basis (slots 0)) (basis (slots 1)) := by
    funext a
    fin_cases a <;> rfl
  rw [hslots, freezeFirstTwo0S_apply]
  change (c • T) (metricTraceInput (I := I) (basis (slots 0)) (basis (slots 1)) tail) =
    c • (freezeFirstTwo0S (I := I) T tail) (vec2 (I := I) (basis (slots 0)) (basis (slots 1)))
  have hT :
      (freezeFirstTwo0S (I := I) T tail) (vec2 (I := I) (basis (slots 0)) (basis (slots 1))) =
        T (metricTraceInput (I := I) (basis (slots 0)) (basis (slots 1)) tail) :=
    freezeFirstTwo0S_apply (I := I) T tail (basis (slots 0)) (basis (slots 1))
  calc
    (c • T) (metricTraceInput (I := I) (basis (slots 0)) (basis (slots 1)) tail)
        = c • T (metricTraceInput (I := I) (basis (slots 0)) (basis (slots 1)) tail) := by rfl
    _ = c • (freezeFirstTwo0S (I := I) T tail) (vec2 (I := I) (basis (slots 0)) (basis
      (slots 1))) := by
          rw [hT]

theorem metricTracePair0SAt_neg (g : SmoothRiemannianMetric I M) {x : M}
    (B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    metricTracePair0SAt (I := I) g (-B) = -metricTracePair0SAt (I := I) g B := by
  unfold metricTracePair0SAt
  exact (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SMetricData (I := I) g x 2).flat (metricTensor0S (I := I) g x) |>.map_neg B

theorem metricTracePair0SAt_add (g : SmoothRiemannianMetric I M) {x : M}
    (A B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    metricTracePair0SAt (I := I) g (A + B) =
      metricTracePair0SAt (I := I) g A + metricTracePair0SAt (I := I) g B := by
  unfold metricTracePair0SAt
  change (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SMetricData (I := I) g x 2).flat (metricTensor0S (I := I) g x) (A + B) =
    (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SMetricData (I := I) g x 2).flat (metricTensor0S (I := I) g x) A +
      (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SMetricData (I := I) g x 2).flat (metricTensor0S (I := I) g x) B
  rw [map_add]

theorem metricTracePair0SAt_smul (g : SmoothRiemannianMetric I M) {x : M} (c : Real)
    (B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    metricTracePair0SAt (I := I) g (c • B) = c * metricTracePair0SAt (I := I) g B := by
  unfold metricTracePair0SAt
  change (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SMetricData (I := I) g x 2).flat (metricTensor0S (I := I) g x) (c • B) = _
  rw [map_smul]
  rfl

theorem metricTracePair0SAt_sub (g : SmoothRiemannianMetric I M) {x : M}
    (A B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    metricTracePair0SAt (I := I) g (A - B) =
      metricTracePair0SAt (I := I) g A - metricTracePair0SAt (I := I) g B := by
  calc
    metricTracePair0SAt (I := I) g (A - B)
        = metricTracePair0SAt (I := I) g (A + -B) := by rfl
    _ = metricTracePair0SAt (I := I) g A + metricTracePair0SAt (I := I) g (-B) :=
          metricTracePair0SAt_add (I := I) g A (-B)
    _ = metricTracePair0SAt (I := I) g A - metricTracePair0SAt (I := I) g B := by
          rw [metricTracePair0SAt_neg (I := I) g B]
          rfl

theorem metricTraceFirstTwo0SAt_neg (g : SmoothRiemannianMetric I M)
    {x : M} {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) :
    metricTraceFirstTwo0SAt (I := I) g (-T) tail = -metricTraceFirstTwo0SAt (I := I) g T tail := by
  unfold metricTraceFirstTwo0SAt
  rw [freezeFirstTwo0S_neg (I := I) T tail]
  exact metricTracePair0SAt_neg (I := I) g (freezeFirstTwo0S (I := I) T tail)

theorem metricTraceFirstTwo0SAt_add (g : SmoothRiemannianMetric I M)
    {x : M} {s : ℕ}
    (A B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) :
    metricTraceFirstTwo0SAt (I := I) g (A + B) tail =
      metricTraceFirstTwo0SAt (I := I) g A tail +
        metricTraceFirstTwo0SAt (I := I) g B tail := by
  unfold metricTraceFirstTwo0SAt
  rw [freezeFirstTwo0S_add (I := I) A B tail]
  exact metricTracePair0SAt_add (I := I) g (freezeFirstTwo0S (I := I) A tail)
    (freezeFirstTwo0S (I := I) B tail)

theorem metricTraceFirstTwo0SAt_smul (g : SmoothRiemannianMetric I M)
    {x : M} {s : ℕ} (c : Real)
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) :
    metricTraceFirstTwo0SAt (I := I) g (c • T) tail = c * metricTraceFirstTwo0SAt
      (I := I) g T tail := by
  unfold metricTraceFirstTwo0SAt
  rw [freezeFirstTwo0S_smul (I := I) c T tail]
  exact metricTracePair0SAt_smul (I := I) g c (freezeFirstTwo0S (I := I) T tail)

theorem metricTraceFirstTwo0SAt_sub (g : SmoothRiemannianMetric I M)
    {x : M} {s : ℕ}
    (A B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) :
    metricTraceFirstTwo0SAt (I := I) g (A - B) tail =
      metricTraceFirstTwo0SAt (I := I) g A tail -
        metricTraceFirstTwo0SAt (I := I) g B tail := by
  calc
    metricTraceFirstTwo0SAt (I := I) g (A - B) tail
        = metricTraceFirstTwo0SAt (I := I) g (A + -B) tail := by rfl
    _ = metricTraceFirstTwo0SAt (I := I) g A tail + metricTraceFirstTwo0SAt (I := I) g (-B) tail :=
          metricTraceFirstTwo0SAt_add (I := I) g A (-B) tail
    _ = metricTraceFirstTwo0SAt (I := I) g A tail - metricTraceFirstTwo0SAt (I := I) g B tail := by
          rw [metricTraceFirstTwo0SAt_neg (I := I) g B tail]
          rfl

omit [FiniteDimensional ℝ E] in
@[simp]
theorem metricTrace0S2TensorInBasis_apply
    {Idx : Type*} [Fintype Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real) {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) :
    metricTrace0S2TensorInBasis (I := I) basis gInv T tail =
      metricTrace0S2InBasis (I := I) basis gInv T tail := by
  rw [metricTrace0S2TensorInBasis, metricTrace0S2InBasis]
  rw [tensor0SSpace_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [tensor0SSpace_sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [tensor0SSpace_smul_apply, freezeFirstTwoArgs0S_apply]

omit [FiniteDimensional ℝ E] in
private theorem metricInverseInBasis_contract_left
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (j k : Idx) :
    (∑ i : Idx, gInv i k * g.inner x (basis i) (basis j)) =
      (if j = k then 1 else 0) := by
  calc
    (∑ i : Idx, gInv i k * g.inner x (basis i) (basis j))
        = ∑ i : Idx, g.inner x (basis j) (basis i) * gInv i k := by
          apply Finset.sum_congr rfl
          intro i _
          rw [g.symm x (basis i) (basis j)]
          ring
    _ = (if j = k then 1 else 0) := (hinv j k).2

omit [FiniteDimensional ℝ E] in
private theorem metricInverseInBasis_contract_metric
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (k l : Idx) :
    (∑ i : Idx, ∑ j : Idx,
      gInv i k * gInv j l * g.inner x (basis i) (basis j)) =
        gInv k l := by
  calc
    (∑ i : Idx, ∑ j : Idx,
      gInv i k * gInv j l * g.inner x (basis i) (basis j))
        = ∑ j : Idx,
            (∑ i : Idx, gInv i k * g.inner x (basis i) (basis j)) *
              gInv j l := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = ∑ j : Idx, (if j = k then 1 else 0) * gInv j l := by
          apply Finset.sum_congr rfl
          intro j _
          rw [metricInverseInBasis_contract_left (I := I) g basis gInv hinv j k]
    _ = gInv k l := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hb
            simp [hb]
          · intro hk
            simp at hk

theorem metricTracePair0SAt_eq_sum_basis
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    metricTracePair0SAt (I := I) g B =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * B (vec2 (I := I) (basis i) (basis j)) := by
  classical
  rw [metricTracePair0SAt]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_two_eq_coord (I := I) g x basis gInv hinv
    (metricTensor0S (I := I) g x) B]
  simp only [metricTensor0S_apply]
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      gInv i k * gInv j l * g.inner x (basis i) (basis j) *
        B (fun a : Fin 2 => if a = 0 then basis k else basis l))
        =
      ∑ i : Idx, ∑ k : Idx, ∑ j : Idx, ∑ l : Idx,
        gInv i k * gInv j l * g.inner x (basis i) (basis j) *
          B (fun a : Fin 2 => if a = 0 then basis k else basis l) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
    _ =
      ∑ k : Idx, ∑ i : Idx, ∑ j : Idx, ∑ l : Idx,
        gInv i k * gInv j l * g.inner x (basis i) (basis j) *
          B (fun a : Fin 2 => if a = 0 then basis k else basis l) := by
          rw [Finset.sum_comm]
    _ =
      ∑ k : Idx, ∑ i : Idx, ∑ l : Idx, ∑ j : Idx,
        gInv i k * gInv j l * g.inner x (basis i) (basis j) *
          B (fun a : Fin 2 => if a = 0 then basis k else basis l) := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
    _ =
      ∑ k : Idx, ∑ l : Idx, ∑ i : Idx, ∑ j : Idx,
        gInv i k * gInv j l * g.inner x (basis i) (basis j) *
          B (fun a : Fin 2 => if a = 0 then basis k else basis l) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_comm]
    _ =
      ∑ k : Idx, ∑ l : Idx,
        (∑ i : Idx, ∑ j : Idx,
          gInv i k * gInv j l * g.inner x (basis i) (basis j)) *
          B (fun a : Fin 2 => if a = 0 then basis k else basis l) := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
    _ = ∑ k : Idx, ∑ l : Idx,
        gInv k l * B (fun a : Fin 2 => if a = 0 then basis k else basis l) := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          rw [metricInverseInBasis_contract_metric (I := I) g basis gInv hinv k l]
    _ = ∑ k : Idx, ∑ l : Idx,
        gInv k l * B (vec2 (I := I) (basis k) (basis l)) := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          congr 1

theorem normSq0S_metricTensor0S_eq_card
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2 (metricTensor0S (I := I) g x) =
      (Fintype.card Idx : Real) := by
  classical
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_inner]
  change metricTracePair0SAt (I := I) g (metricTensor0S (I := I) g x) =
    (Fintype.card Idx : Real)
  rw [metricTracePair0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  calc
    (∑ i : Idx, ∑ j : Idx,
        gInv i j * metricTensor0S (I := I) g x (vec2 (I := I) (basis i) (basis j)))
        =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * g.inner x (basis j) (basis i) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          simp [metricTensor0S_apply, vec2, DifferentialGeometry.Geometry.Curvature.vec2,
            g.symm x (basis i) (basis j)]
    _ = ∑ i : Idx, (if i = i then (1 : Real) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          exact (hinv i i).1
    _ = (Fintype.card Idx : Real) := by
          simp

theorem metricTracePair0SAt_metric
    (g : SmoothRiemannianMetric I M) (x : M) :
    metricTracePair0SAt (I := I) g (metricTensor0S (I := I) g x) =
      (Module.finrank Real E : Real) := by
  classical
  have h := normSq0S_metricTensor0S_eq_card (I := I) g
    (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis (I := I) x)
    (fun i j => Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent
      (I := I) g x i j (extChartAt I x x))
    (Coordinates.MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center
      (I := I) g x)
  simpa only [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_inner, metricTracePair0SAt, Fintype.card_fin] using h

theorem metricTracePair0SAt_sq_le_card_mul_normSq0S
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    (metricTracePair0SAt (I := I) g A) ^ 2 <=
      (Fintype.card Idx : Real) * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2 A := by
  let D := DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SMetricData (I := I) g x 2
  let : PreInnerProductSpace.Core Real
      (Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :=
    D.toCore.toCore
  let : Inner Real
      (Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :=
    D.toCore.toCore.toInner
  have hcs :=
    InnerProductSpace.Core.inner_mul_inner_self_le
      (𝕜 := Real)
      (F := Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
      (metricTensor0S (I := I) g x) A
  have hmetric :
      Inner.inner Real (metricTensor0S (I := I) g x)
          (metricTensor0S (I := I) g x) =
        (Fintype.card Idx : Real) := by
    change D.inner (metricTensor0S (I := I) g x)
        (metricTensor0S (I := I) g x) = (Fintype.card Idx : Real)
    exact normSq0S_metricTensor0S_eq_card (I := I) g basis gInv hinv
  have hA :
      Inner.inner Real A A = DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2 A := by
    change D.inner A A = DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2 A
    rfl
  have htrace :
      Inner.inner Real (metricTensor0S (I := I) g x) A =
        metricTracePair0SAt (I := I) g A := by
    change D.inner (metricTensor0S (I := I) g x) A =
      metricTracePair0SAt (I := I) g A
    rfl
  have htrace_comm :
      Inner.inner Real A (metricTensor0S (I := I) g x) =
        metricTracePair0SAt (I := I) g A := by
    change D.inner A (metricTensor0S (I := I) g x) =
      metricTracePair0SAt (I := I) g A
    rw [D.inner_comm]
    rfl
  have habs :
      ‖Inner.inner Real (metricTensor0S (I := I) g x) A‖ *
          ‖Inner.inner Real A (metricTensor0S (I := I) g x)‖ =
        (metricTracePair0SAt (I := I) g A) ^ 2 := by
    rw [htrace, htrace_comm]
    simp [Real.norm_eq_abs, pow_two]
  rw [habs, hmetric, hA] at hcs
  exact hcs

omit [FiniteDimensional ℝ E] in
private theorem onFrame_inv {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) := by
  intro i j
  constructor <;> simp [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hON]

theorem metricTracePair0SAt_sq_le (g : SmoothRiemannianMetric I M) (x : M)
    (Q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    (metricTracePair0SAt (I := I) g Q) ^ 2 ≤
      (Module.finrank Real E : Real) * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2 Q := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  have h := metricTracePair0SAt_sq_le_card_mul_normSq0S (I := I) g basis
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x))))
    (onFrame_inv (I := I) g basis hON) Q
  rw [show Module.finrank Real (TangentSpace I x) = Module.finrank Real E from rfl] at h
  simp only [Fintype.card_fin] at h
  exact h

theorem trace_sub_le_c0
    (g h : SmoothRiemannianMetric I M) (x : M)
    {C : Real} (hC : 1 ≤ C)
    (hequiv : ∀ v : TangentSpace I x,
      C⁻¹ * g.inner x v v ≤ h.inner x v v ∧
        h.inner x v v ≤ C * g.inner x v v)
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 x) :
    |metricTracePair0SAt (I := I) h A -
        metricTracePair0SAt (I := I) g A| ≤
      (Module.finrank Real (TangentSpace I x) : Real) * C *
        Real.sqrt
          (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2
            (metricTensor0S (I := I) h x -
              metricTensor0S (I := I) g x)) *
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2 A) := by
  classical
  obtain ⟨μ, basis, hginv, hhinv, hμ0, hμC⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_diagInv_of_equiv (I := I) g h x hC hequiv
  have hgON : ∀ i j, g.inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0 := by
    intro i j
    have hsum :
        (∑ k, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric i k * g.inner x (basis k) (basis j)) =
          g.inner x (basis i) (basis j) := by
      rw [Finset.sum_eq_single i]
      · rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric_apply_self, one_mul]
      · intro k _ hki
        rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric i k = 0 from
          DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric_eq_zero_of_ne hki.symm, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [← hsum]
    exact (hginv i j).1
  have htrace_g :
      metricTracePair0SAt (I := I) g A =
        ∑ i, A (vec2 (I := I) (basis i) (basis i)) := by
    rw [metricTracePair0SAt_eq_sum_basis
      (I := I) g basis DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric hginv]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric_apply_self, one_mul]
    · intro j _ hji
      rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric i j = 0 from
        DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric_eq_zero_of_ne hji.symm, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have htrace_h :
      metricTracePair0SAt (I := I) h A =
        ∑ i, μ i * A (vec2 (I := I) (basis i) (basis i)) := by
    rw [metricTracePair0SAt_eq_sum_basis
      (I := I) h basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric μ) hhinv]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric_apply_self]
    · intro j _ hji
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric_eq_zero_of_ne hji.symm, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hμinv (i) :
      μ i * h.inner x (basis i) (basis i) = 1 := by
    have hsum :
        (∑ k, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric μ i k *
            h.inner x (basis k) (basis i)) =
          μ i * h.inner x (basis i) (basis i) := by
      rw [Finset.sum_eq_single i]
      · rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric_apply_self]
      · intro k _ hki
        rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric_eq_zero_of_ne hki.symm, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [← hsum]
    simpa only [ite_eq_left] using (hhinv i i).1
  let c0 :=
    Real.sqrt
      (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2
        (metricTensor0S (I := I) h x -
          metricTensor0S (I := I) g x))
  let a0 := Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2 A)
  have hmetricComp (i) :
      |h.inner x (basis i) (basis i) - 1| ≤ c0 := by
    have hb := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq0S
      (I := I) g x 2 basis hgON
      (metricTensor0S (I := I) h x -
        metricTensor0S (I := I) g x)
      (vec2 (I := I) (basis i) (basis i))
    have hsub :
        (metricTensor0S (I := I) h x - metricTensor0S (I := I) g x)
            (vec2 (I := I) (basis i) (basis i)) =
          h.inner x (basis i) (basis i) - g.inner x (basis i) (basis i) := by
      rfl
    rw [hsub] at hb
    simpa [c0, metricTensor0S_apply, vec2, hgON] using hb
  have hAComp (i) :
      |A (vec2 (I := I) (basis i) (basis i))| ≤ a0 := by
    have hb := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq0S
      (I := I) g x 2 basis hgON A
      (vec2 (I := I) (basis i) (basis i))
    simpa [a0, vec2, hgON] using hb
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  have hμdiff (i) : |μ i - 1| ≤ C * c0 := by
    have hid :
        μ i - 1 =
          μ i * (1 - h.inner x (basis i) (basis i)) := by
      calc
        μ i - 1 =
            μ i - μ i * h.inner x (basis i) (basis i) := by
              rw [hμinv i]
        _ = μ i * (1 - h.inner x (basis i) (basis i)) := by
              ring
    rw [hid, abs_mul, abs_of_nonneg (hμ0 i), abs_sub_comm]
    exact mul_le_mul (hμC i) (hmetricComp i) (abs_nonneg _) hC0
  have htrace :
      metricTracePair0SAt (I := I) h A -
          metricTracePair0SAt (I := I) g A =
        ∑ i, (μ i - 1) * A (vec2 (I := I) (basis i) (basis i)) := by
    rw [htrace_h, htrace_g, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [htrace]
  calc
    |∑ i, (μ i - 1) * A (vec2 (I := I) (basis i) (basis i))|
        ≤ ∑ i, |(μ i - 1) *
            A (vec2 (I := I) (basis i) (basis i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank Real (TangentSpace I x)),
          C * c0 * a0 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hμdiff i) (hAComp i) (abs_nonneg _)
        (mul_nonneg hC0 (Real.sqrt_nonneg _))
    _ = (Module.finrank Real (TangentSpace I x) : Real) * C * c0 * a0 := by
      simp [mul_assoc]
    _ = (Module.finrank Real (TangentSpace I x) : Real) * C *
          Real.sqrt
            (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2
              (metricTensor0S (I := I) h x -
                metricTensor0S (I := I) g x)) *
          Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2 A) := by
      rfl

theorem metricTracePair_sq_div_finrank_le_normSq
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] [Nonempty Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    (1 / (Fintype.card Idx : Real)) *
        (metricTracePair0SAt (I := I) g A) ^ 2 <=
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2 A := by
  classical
  have hcard : 0 < (Fintype.card Idx : Real) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have h :=
    metricTracePair0SAt_sq_le_card_mul_normSq0S
      (I := I) g basis gInv hinv A
  have hdiv :
      (metricTracePair0SAt (I := I) g A) ^ 2 /
          (Fintype.card Idx : Real) <=
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2 A := by
    rw [div_le_iff₀ hcard]
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  simpa [div_eq_mul_inv, one_div, mul_comm, mul_left_comm, mul_assoc] using hdiv

theorem metricTraceFirstTwo0SAt_eq_sum_basis
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) :
    metricTraceFirstTwo0SAt (I := I) g T tail =
      metricTrace0S2InBasis (I := I) basis gInv T tail := by
  rw [metricTraceFirstTwo0SAt, metricTracePair0SAt_eq_sum_basis
    (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp

theorem metricTraceLastTwo0SAt3_eq_sum_basis
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (Y : TangentSpace I x) :
    metricTraceLastTwo0SAt3 (I := I) g T Y =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * T (vec3 (I := I) Y (basis i) (basis j)) := by
  rw [metricTraceLastTwo0SAt3, metricTracePair0SAt_eq_sum_basis
    (I := I) g basis gInv hinv]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp

theorem metricTrace0S2InBasis_eq_metricTrace
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) :
    metricTrace0S2InBasis (I := I) basis gInv T tail =
      metricTraceFirstTwo0SAt (I := I) g T tail :=
  (metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv T tail).symm

theorem metricTrace0S2InBasis_eq_metricTrace0S2InBasis
    (g : SmoothRiemannianMetric I M)
    {Idx₁ Idx₂ : Type*} [Fintype Idx₁] [DecidableEq Idx₁]
    [Fintype Idx₂] [DecidableEq Idx₂]
    {x : M}
    (basis₁ : Module.Basis Idx₁ Real (TangentSpace I x))
    (gInv₁ : Idx₁ -> Idx₁ -> Real)
    (hinv₁ : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis₁ gInv₁)
    (basis₂ : Module.Basis Idx₂ Real (TangentSpace I x))
    (gInv₂ : Idx₂ -> Idx₂ -> Real)
    (hinv₂ : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis₂ gInv₂)
    {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) :
    metricTrace0S2InBasis (I := I) basis₁ gInv₁ T tail =
      metricTrace0S2InBasis (I := I) basis₂ gInv₂ T tail := by
  rw [metricTrace0S2InBasis_eq_metricTrace (I := I) g basis₁ gInv₁ hinv₁ T tail,
    metricTrace0S2InBasis_eq_metricTrace (I := I) g basis₂ gInv₂ hinv₂ T tail]

@[simp]
theorem metricTraceFirstTwo0STensor_apply
    (g : SmoothRiemannianMetric I M)
    {x : M} {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) :
    metricTraceFirstTwo0STensor (I := I) g T tail =
      metricTraceFirstTwo0SAt (I := I) g T tail := by
  rw [metricTraceFirstTwo0STensor, metricTrace0S2TensorInBasis_apply]
  exact metricTrace0S2InBasis_eq_metricTrace (I := I) g
    (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis (I := I) x)
    (fun k l : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E =>
      DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x k
        l
        (extChartAt I x x))
    (Coordinates.MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center
      (I := I) g x)
    T tail

@[simp]
theorem roughLap0STensor_apply
    (g : SmoothRiemannianMetric I M)
    {x : M} {s : ℕ}
    (nabla2A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) :
    roughLap0STensor (I := I) g nabla2A tail =
      metricTraceFirstTwo0SAt (I := I) g nabla2A tail := by
  exact metricTraceFirstTwo0STensor_apply (I := I) g nabla2A tail

theorem trace_smul_leibniz
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    {s : ℕ}
    (f : Real)
    (df : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (hessF : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (nablaA : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) x)
    (nabla2A nabla2fA :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (s + 2) x)
    (tail : Fin s -> TangentSpace I x)
    (hleib :
      ∀ X Y : TangentSpace I x, ∀ tail : Fin s -> TangentSpace I x,
        nabla2fA (metricTraceInput (I := I) X Y tail) =
          hessF (metricTraceInput (I := I) X Y Fin.elim0) * A tail +
            df (fun _ : Fin 1 => X) * nablaA (Fin.cons Y tail) +
            df (fun _ : Fin 1 => Y) * nablaA (Fin.cons X tail) +
            f * nabla2A (metricTraceInput (I := I) X Y tail)) :
    metricTraceFirstTwo0SAt (I := I) g nabla2fA tail =
      metricTraceFirstTwo0SAt (I := I) g hessF Fin.elim0 * A tail +
        (∑ i : Idx, ∑ j : Idx,
          gInv i j *
            (df (fun _ : Fin 1 => basis i) *
                nablaA (Fin.cons (basis j) tail) +
              df (fun _ : Fin 1 => basis j) *
                nablaA (Fin.cons (basis i) tail))) +
        f * metricTraceFirstTwo0SAt (I := I) g nabla2A tail := by
  rw [metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv
      nabla2fA tail,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv
      hessF Fin.elim0,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv
      nabla2A tail]
  simp only [metricTrace0S2InBasis]
  simp_rw [hleib]
  simp_rw [mul_add]
  simp_rw [Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum]
  ring_nf
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  ring_nf

theorem trace_smul_parallel
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    {s : ℕ}
    (f : Real)
    (df : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (hessF : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (nablaA : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) x)
    (nabla2A nabla2fA :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (s + 2) x)
    (tail : Fin s -> TangentSpace I x)
    (hfirst : ∀ X : TangentSpace I x, ∀ tail : Fin s -> TangentSpace I x,
      nablaA (Fin.cons X tail) = 0)
    (hsecond : ∀ X Y : TangentSpace I x, ∀ tail : Fin s -> TangentSpace I x,
      nabla2A (metricTraceInput (I := I) X Y tail) = 0)
    (hleib :
      ∀ X Y : TangentSpace I x, ∀ tail : Fin s -> TangentSpace I x,
        nabla2fA (metricTraceInput (I := I) X Y tail) =
          hessF (metricTraceInput (I := I) X Y Fin.elim0) * A tail +
            df (fun _ : Fin 1 => X) * nablaA (Fin.cons Y tail) +
            df (fun _ : Fin 1 => Y) * nablaA (Fin.cons X tail) +
            f * nabla2A (metricTraceInput (I := I) X Y tail)) :
    metricTraceFirstTwo0SAt (I := I) g nabla2fA tail =
      metricTraceFirstTwo0SAt (I := I) g hessF Fin.elim0 * A tail := by
  rw [trace_smul_leibniz (I := I) g basis gInv hinv f
    df hessF A nablaA nabla2A nabla2fA tail hleib]
  simp only [hfirst, mul_zero, add_zero]
  rw [metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv
      nabla2A tail]
  simp only [metricTrace0S2InBasis, hsecond, mul_zero, Finset.sum_const_zero]
  ring

theorem roughLap_smul_leib
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    {s : ℕ}
    (f : Real)
    (df : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (hessF : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (nablaA : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) x)
    (nabla2A nabla2fA :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (s + 2) x)
    (tail : Fin s -> TangentSpace I x)
    (hleib :
      ∀ X Y : TangentSpace I x, ∀ tail : Fin s -> TangentSpace I x,
        nabla2fA (metricTraceInput (I := I) X Y tail) =
          hessF (metricTraceInput (I := I) X Y Fin.elim0) * A tail +
            df (fun _ : Fin 1 => X) * nablaA (Fin.cons Y tail) +
            df (fun _ : Fin 1 => Y) * nablaA (Fin.cons X tail) +
            f * nabla2A (metricTraceInput (I := I) X Y tail)) :
    roughLap0STensor (I := I) g nabla2fA tail =
      metricTraceFirstTwo0SAt (I := I) g hessF Fin.elim0 * A tail +
        (∑ i : Idx, ∑ j : Idx,
          gInv i j *
            (df (fun _ : Fin 1 => basis i) *
                nablaA (Fin.cons (basis j) tail) +
              df (fun _ : Fin 1 => basis j) *
                nablaA (Fin.cons (basis i) tail))) +
        f * roughLap0STensor (I := I) g nabla2A tail := by
  rw [roughLap0STensor_apply, roughLap0STensor_apply]
  exact trace_smul_leibniz (I := I) g basis gInv hinv
    f df hessF A nablaA nabla2A nabla2fA tail hleib

theorem roughLap_smul_par
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    {s : ℕ}
    (f : Real)
    (df : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (hessF : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (nablaA : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) x)
    (nabla2A nabla2fA :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (s + 2) x)
    (tail : Fin s -> TangentSpace I x)
    (hfirst : ∀ X : TangentSpace I x, ∀ tail : Fin s -> TangentSpace I x,
      nablaA (Fin.cons X tail) = 0)
    (hsecond : ∀ X Y : TangentSpace I x, ∀ tail : Fin s -> TangentSpace I x,
      nabla2A (metricTraceInput (I := I) X Y tail) = 0)
    (hleib :
      ∀ X Y : TangentSpace I x, ∀ tail : Fin s -> TangentSpace I x,
        nabla2fA (metricTraceInput (I := I) X Y tail) =
          hessF (metricTraceInput (I := I) X Y Fin.elim0) * A tail +
            df (fun _ : Fin 1 => X) * nablaA (Fin.cons Y tail) +
            df (fun _ : Fin 1 => Y) * nablaA (Fin.cons X tail) +
            f * nabla2A (metricTraceInput (I := I) X Y tail)) :
    roughLap0STensor (I := I) g nabla2fA tail =
      metricTraceFirstTwo0SAt (I := I) g hessF Fin.elim0 * A tail := by
  rw [roughLap0STensor_apply]
  exact trace_smul_parallel (I := I) g basis gInv hinv
    f df hessF A nablaA nabla2A nabla2fA tail hfirst hsecond hleib

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem roughLap0SAt_eq_of_realizes
    {Idx : Type*} [Fintype Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real) {s : ℕ}
    (roughA : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (nabla2A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (h : RoughLap0SRealizesMetricTraceInBasis (I := I) basis gInv roughA nabla2A)
    (tail : Fin s -> TangentSpace I x) :
    roughA tail = roughLap0SAt (I := I) basis gInv nabla2A tail :=
  h tail

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem roughLap1FormAt_eq_of_realizes
    {Idx : Type*} [Fintype Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (roughα : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (nabla2α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (h : RoughLap0SRealizesMetricTraceInBasis (I := I) basis gInv (s := 1) roughα nabla2α)
    (Y : TangentSpace I x) :
    roughα (fun _ : Fin 1 => Y) =
      roughLap1FormAt (I := I) basis gInv nabla2α Y :=
  h (fun _ : Fin 1 => Y)

theorem metric_trace_0s_iff_eq_tensor
    (g : SmoothRiemannianMetric I M)
    {x : M} {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (traceT : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s x) :
    metricTrace0s (I := I) g T traceT ↔
      traceT = metricTraceFirstTwo0STensor (I := I) g T := by
  constructor
  · intro htrace
    ext tail
    rw [htrace tail, metricTraceFirstTwo0STensor_apply]
  · intro htrace tail
    rw [htrace, metricTraceFirstTwo0STensor_apply]

theorem rough_lap_0s_iff_eq_tensor
    (g : SmoothRiemannianMetric I M)
    {x : M} {s : ℕ}
    (nabla2A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (roughA : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s x) :
    roughLap0s (I := I) g nabla2A roughA ↔
      roughA = roughLap0STensor (I := I) g nabla2A := by
  simpa [roughLap0s, RoughLap0SRealizesMetricTrace, roughLap0STensor] using
    metric_trace_0s_iff_eq_tensor (I := I) g nabla2A roughA

theorem roughLap0STensor_realizes
    (g : SmoothRiemannianMetric I M)
    {x : M} {s : ℕ}
    (nabla2A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x) :
    roughLap0s (I := I) g nabla2A
      (roughLap0STensor (I := I) g nabla2A) := by
  rw [rough_lap_0s_iff_eq_tensor]

theorem metric_trace_0s_apply_basis
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} {s : ℕ}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (traceT : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s x)
    (htrace : metricTrace0s (I := I) g T traceT)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (tail : Fin s -> TangentSpace I x) :
    traceT tail = metricTrace0S2InBasis (I := I) basis gInv T tail :=
  by
    rw [htrace tail]
    exact (metricTrace0S2InBasis_eq_metricTrace (I := I) g basis gInv hinv T tail).symm

theorem rough_lap_0s_apply_basis
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} {s : ℕ}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (nabla2A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (roughA : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s x)
    (hrough : roughLap0s (I := I) g nabla2A roughA)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (tail : Fin s -> TangentSpace I x) :
    roughA tail = roughLap0SAt (I := I) basis gInv nabla2A tail :=
  by
    simpa [roughLap0s, roughLap0SAt] using
      metric_trace_0s_apply_basis (I := I) g basis gInv nabla2A roughA hrough hinv tail

theorem rough_lap_one_form_apply_basis
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (nabla2α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      3 x)
    (roughα : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      1 x)
    (hrough : roughLapOneForm (I := I) g nabla2α roughα)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv)
    (Y : TangentSpace I x) :
    roughα (fun _ : Fin 1 => Y) =
      roughLap1FormAt (I := I) basis gInv nabla2α Y :=
  by
    simpa [roughLapOneForm, roughLap0s, roughLap1FormAt, roughLap0SAt] using
      rough_lap_0s_apply_basis (I := I) g basis gInv nabla2α roughα hrough hinv
        (fun _ : Fin 1 => Y)

theorem rough_lap_one_form_realizes_metric_trace
    (g : SmoothRiemannianMetric I M)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (nabla2α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      3 x)
    (roughα : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      1 x)
    (hrough : roughLapOneForm (I := I) g nabla2α roughα)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv) :
    RoughLap0SRealizesMetricTraceInBasis (I := I) basis gInv
      (s := 1) roughα nabla2α := by
  intro tail
  simpa [roughLapOneForm, roughLap0s, roughLap0SAt] using
    rough_lap_0s_apply_basis (I := I) g basis gInv nabla2α roughα hrough hinv tail

end

end DifferentialGeometry.Geometry.Operator
