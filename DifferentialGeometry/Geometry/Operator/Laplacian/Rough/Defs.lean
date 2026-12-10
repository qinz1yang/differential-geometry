module

public import DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.Inverse
public import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap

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

@[expose] def metricTraceInput {x : M} {s : ℕ}
    (X Y : TangentSpace I x) (tail : Fin s -> TangentSpace I x) :
    Fin (s + 2) -> TangentSpace I x :=
  Fin.cases X (Fin.cases Y tail)

@[expose] def metricTensor0S (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x :=
  (((continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).symm.toContinuousLinearMap).comp
    (g.inner x)).uncurryLeft

@[expose] def metricTracePair0SAt (g : SmoothRiemannianMetric I M)
    {x : M}
    (B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    Real :=
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 (metricTensor0S (I := I) g x) B

omit [FiniteDimensional ℝ E] in
private theorem tensor0S_curry_apply_cons_local
    {x : M} (s : ℕ)
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) x)
    (X : TangentSpace I x) (tail : Fin s -> TangentSpace I x) :
    (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x A X) tail =
      A (Fin.cons X tail) := by
  change
    (((continuousMultilinearCurryLeftEquiv Real
        (fun _ : Fin (s + 1) => TangentSpace I x) Real)
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) (s + 1) x) A)
        X)
        tail) =
      ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) (s + 1) x) A)
        (Fin.cons X tail)
  rw [continuousMultilinearCurryLeftEquiv_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem metricTraceInput_update_first {x : M} {s : ℕ}
    (v : Fin 2 -> TangentSpace I x) (tail : Fin s -> TangentSpace I x)
    (X : TangentSpace I x) :
    metricTraceInput (I := I) X (v 1) tail =
      Function.update (metricTraceInput (I := I) (v 0) (v 1) tail)
        (0 : Fin (s + 2)) X := by
  funext a
  rcases Fin.eq_zero_or_eq_succ a with h | ⟨b, rfl⟩
  · subst h
    simp [metricTraceInput, Function.update]
  · simp [metricTraceInput, Function.update]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem metricTraceInput_update_second {x : M} {s : ℕ}
    (v : Fin 2 -> TangentSpace I x) (tail : Fin s -> TangentSpace I x)
    (Y : TangentSpace I x) :
    metricTraceInput (I := I) (v 0) Y tail =
      Function.update (metricTraceInput (I := I) (v 0) (v 1) tail)
        (1 : Fin (s + 2)) Y := by
  funext a
  rcases Fin.eq_zero_or_eq_succ a with h | ⟨b, rfl⟩
  · subst h
    simp [metricTraceInput, Function.update]
  · rcases Fin.eq_zero_or_eq_succ b with hb | ⟨c, rfl⟩
    · subst hb
      exact rfl
    · have hne : (c.succ.succ : Fin (s + 2)) ≠ (1 : Fin (s + 2)) := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      simp [metricTraceInput, Function.update, hne]

omit [FiniteDimensional ℝ E] in
theorem exists_freezeFirstTwo0S {x : M} {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) :
    ∃ B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x,
      ∀ X Y : TangentSpace I x,
        B (vec2 (I := I) X Y) = T (metricTraceInput (I := I) X Y tail) := by
  classical
  let Traw :
      ContinuousMultilinearMap Real (fun _ : Fin (s + 2) => TangentSpace I x) Real :=
    (tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) (s + 2) x) T
  let L : MultilinearMap (RingHom.id Real) (fun _ : Fin 2 => TangentSpace I x) Real :=
    { toFun := fun v => Traw (metricTraceInput (I := I) (v 0) (v 1) tail)
      map_update_add' := by
        intro _ v i X Y
        fin_cases i
        · have h :=
            Traw.map_update_add (metricTraceInput (I := I) (v 0) (v 1) tail)
              (0 : Fin (s + 2)) X Y
          rw [← metricTraceInput_update_first (I := I) v tail (X + Y),
            ← metricTraceInput_update_first (I := I) v tail X,
            ← metricTraceInput_update_first (I := I) v tail Y] at h
          simpa [Function.update] using h
        · have h :=
            Traw.map_update_add (metricTraceInput (I := I) (v 0) (v 1) tail)
              (1 : Fin (s + 2)) X Y
          rw [← metricTraceInput_update_second (I := I) v tail (X + Y),
            ← metricTraceInput_update_second (I := I) v tail X,
            ← metricTraceInput_update_second (I := I) v tail Y] at h
          simpa [Function.update] using h
      map_update_smul' := by
        intro _ v i c X
        fin_cases i
        · have h :=
            Traw.map_update_smul (metricTraceInput (I := I) (v 0) (v 1) tail)
              (0 : Fin (s + 2)) c X
          rw [← metricTraceInput_update_first (I := I) v tail (c • X),
            ← metricTraceInput_update_first (I := I) v tail X] at h
          simpa [Function.update] using h
        · have h :=
            Traw.map_update_smul (metricTraceInput (I := I) (v 0) (v 1) tail)
              (1 : Fin (s + 2)) c X
          rw [← metricTraceInput_update_second (I := I) v tail (c • X),
            ← metricTraceInput_update_second (I := I) v tail X] at h
          simpa [Function.update] using h }
  let C : Real := ‖Traw‖ * ∏ a : Fin s, ‖tail a‖
  have hbound :
      ∀ v : Fin 2 -> TangentSpace I x, ‖L v‖ ≤ C * ∏ i : Fin 2, ‖v i‖ := by
    intro v
    have hT := Traw.le_opNorm (metricTraceInput (I := I) (v 0) (v 1) tail)
    have hprod :
        (∏ a : Fin (s + 2), ‖metricTraceInput (I := I) (v 0) (v 1) tail a‖)
          = ‖v 0‖ * ‖v 1‖ * ∏ a : Fin s, ‖tail a‖ := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [metricTraceInput, Fin.cases_zero, Fin.cases_succ]
      ring
    have hprod2 : (∏ i : Fin 2, ‖v i‖) = ‖v 0‖ * ‖v 1‖ := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp
    calc
      ‖L v‖
          ≤ ‖Traw‖ * (∏ a : Fin (s + 2),
              ‖metricTraceInput (I := I) (v 0) (v 1) tail a‖) := hT
      _ = C * ∏ i : Fin 2, ‖v i‖ := by
        rw [hprod, hprod2]
        simp [C]
        ring
  let Braw : ContinuousMultilinearMap Real (fun _ : Fin 2 => TangentSpace I x) Real :=
    L.mkContinuous C hbound
  refine ⟨(tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) 2 x).symm
    Braw, ?_⟩
  intro X Y
  change Braw (vec2 (I := I) X Y) =
    Traw (metricTraceInput (I := I) X Y tail)
  change L (vec2 (I := I) X Y) =
    Traw (metricTraceInput (I := I) X Y tail)
  simp [L, DifferentialGeometry.Geometry.Curvature.vec2]

@[expose] def freezeFirstTwo0S {x : M} {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x :=
  Classical.choose (exists_freezeFirstTwo0S (I := I) T tail)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem freezeFirstTwo0S_apply {x : M} {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) (X Y : TangentSpace I x) :
    freezeFirstTwo0S (I := I) T tail (vec2 (I := I) X Y) =
      T (metricTraceInput (I := I) X Y tail) := by
  exact Classical.choose_spec (exists_freezeFirstTwo0S (I := I) T tail) X Y

@[expose] def freezeFirstTwoArgs0S {x : M} {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (X Y : TangentSpace I x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x :=
  tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
    (tensor0SCurry (I := I) (𝕜 := Real) (M := M) (s + 1) x T X) Y

omit [FiniteDimensional ℝ E] in
@[simp]
theorem freezeFirstTwoArgs0S_apply {x : M} {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (X Y : TangentSpace I x) (tail : Fin s -> TangentSpace I x) :
    freezeFirstTwoArgs0S (I := I) T X Y tail =
      T (metricTraceInput (I := I) X Y tail) := by
  unfold freezeFirstTwoArgs0S
  rw [tensor0S_curry_apply_cons_local, tensor0S_curry_apply_cons_local]
  rfl

omit [FiniteDimensional ℝ E] in
theorem exists_freezeLastTwo0S3 {x : M}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (Y : TangentSpace I x) :
    ∃ B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x,
      ∀ X Z : TangentSpace I x,
        B (vec2 (I := I) X Z) = T (vec3 (I := I) Y X Z) := by
  refine ⟨tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x T Y, ?_⟩
  intro X Z
  rw [tensor0S_curry_apply_cons_local]
  congr 1
  funext a
  fin_cases a
  · norm_num [DifferentialGeometry.Geometry.Curvature.vec2,
    DifferentialGeometry.Geometry.Curvature.vec3]
  · norm_num [DifferentialGeometry.Geometry.Curvature.vec2,
    DifferentialGeometry.Geometry.Curvature.vec3]
  · change (vec2 (I := I) X Z) 1 = Z
    norm_num [DifferentialGeometry.Geometry.Curvature.vec2]

@[expose] def freezeLastTwo0S3 {x : M}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (Y : TangentSpace I x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x :=
  Classical.choose (exists_freezeLastTwo0S3 (I := I) T Y)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem freezeLastTwo0S3_apply {x : M}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (Y X Z : TangentSpace I x) :
    freezeLastTwo0S3 (I := I) T Y (vec2 (I := I) X Z) =
      T (vec3 (I := I) Y X Z) := by
  exact Classical.choose_spec (exists_freezeLastTwo0S3 (I := I) T Y) X Z

@[expose] def metricTraceFirstTwo0SAt (g : SmoothRiemannianMetric I M)
    {x : M} {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) : Real :=
  metricTracePair0SAt (I := I) g (freezeFirstTwo0S (I := I) T tail)

@[expose] def metricTraceLastTwo0SAt3 (g : SmoothRiemannianMetric I M)
    {x : M}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (Y : TangentSpace I x) : Real :=
  metricTracePair0SAt (I := I) g (freezeLastTwo0S3 (I := I) T Y)

@[expose] def metricTrace0S2InBasis
    {Idx : Type*} [Fintype Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real) {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) : Real :=
  ∑ i : Idx, ∑ j : Idx,
    gInv i j * T (metricTraceInput (I := I) (basis i) (basis j) tail)

@[expose] def metricTrace0S2TensorInBasis
    {Idx : Type*} [Fintype Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real) {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x :=
  ∑ i : Idx, ∑ j : Idx,
    gInv i j • freezeFirstTwoArgs0S (I := I) T (basis i) (basis j)

@[expose] def metricTraceFirstTwo0STensor
    (g : SmoothRiemannianMetric I M)
    {x : M} {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x :=
  metricTrace0S2TensorInBasis (I := I)
    (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis (I := I) x)
    (fun k l : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E =>
      DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x k
        l
        (extChartAt I x x))
    T

@[expose] def roughLap0STensor
    (g : SmoothRiemannianMetric I M)
    {x : M} {s : ℕ}
    (nabla2A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x :=
  metricTraceFirstTwo0STensor (I := I) g nabla2A

@[expose] def roughLap0SAt
    {Idx : Type*} [Fintype Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real) {s : ℕ}
    (nabla2A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x) : Real :=
  metricTrace0S2InBasis (I := I) basis gInv nabla2A tail

@[expose] def roughLap1FormAt
    {Idx : Type*} [Fintype Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (nabla2α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      3 x)
    (Y : TangentSpace I x) : Real :=
  roughLap0SAt (I := I) basis gInv (s := 1) nabla2α (fun _ : Fin 1 => Y)

@[expose] def RoughLap0SRealizesMetricTraceInBasis
    {Idx : Type*} [Fintype Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real) {s : ℕ}
    (roughA : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (nabla2A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x) : Prop :=
  ∀ tail : Fin s -> TangentSpace I x,
    roughA tail = roughLap0SAt (I := I) basis gInv nabla2A tail

@[expose] def metricTrace0s
    (g : SmoothRiemannianMetric I M)
    {x : M} {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (traceT : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s x) : Prop :=
  ∀ tail : Fin s -> TangentSpace I x,
    traceT tail = metricTraceFirstTwo0SAt (I := I) g T tail

@[expose] def RoughLap0SRealizesMetricTrace
    (g : SmoothRiemannianMetric I M)
    {x : M} {s : ℕ}
    (roughA : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s x)
    (nabla2A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x) : Prop :=
  metricTrace0s (I := I) g nabla2A roughA

@[expose] def roughLap0s
    (g : SmoothRiemannianMetric I M)
    {x : M} {s : ℕ}
    (nabla2A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (roughA : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s x) : Prop :=
  RoughLap0SRealizesMetricTrace (I := I) g roughA nabla2A

@[expose] def roughLapOneForm
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (nabla2α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      3 x)
    (roughα : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      1 x) : Prop :=
  roughLap0s (I := I) g (s := 1) nabla2α roughα

end

end DifferentialGeometry.Geometry.Operator
