module

public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
public import DifferentialGeometry.Geometry.Metric.Comparison.DerivativeDistance
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.Manifold.LocalCompactness

@[expose] public section

set_option autoImplicit false
open Bundle DifferentialGeometry Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem riemannianDistance_toReal_lipschitz
    [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∀ x y : M,
      edist ((riemannianEDistOf g p x).toReal)
        ((riemannianEDistOf g p y).toReal) ≤ riemannianEDistOf g x y := by
  intro x y
  have hpx := riemannianEDistOf_ne_top (I := I) g p x
  have hpy := riemannianEDistOf_ne_top (I := I) g p y
  have hxy := riemannianEDistOf_ne_top (I := I) g x y
  have hyx := riemannianEDistOf_ne_top (I := I) g y x
  have h1 := riemannianEDistOf_toReal_triangle (I := I) g p x y hpx hxy
  have h2 := riemannianEDistOf_toReal_triangle (I := I) g p y x hpy hyx
  have habs : |(riemannianEDistOf g p x).toReal -
      (riemannianEDistOf g p y).toReal| ≤
      (riemannianEDistOf g x y).toReal := by
    rw [abs_le]
    rw [riemannianEDistOf_comm (I := I) g y x] at h2
    constructor <;> linarith
  rw [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_toReal hxy]
  exact ENNReal.ofReal_le_ofReal habs


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem edist_le_mul_edist_of_mfderiv_norm_le
    {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
    [PreconnectedSpace M]
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric J N} {f : M → N}
    (hf : ContMDiff I J ∞ f) {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ x (v : TangentSpace I x),
      Real.sqrt (h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v)) ≤
        L * Real.sqrt (g.inner x v v)) :
    ∀ x y, riemannianEDistOf h (f x) (f y) ≤
      ENNReal.ofReal L * riemannianEDistOf g x y := by
  intro x y
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have : RegularSpace M :=
    DifferentialGeometry.Topology.Manifold.regularSpace_of_chartedSpace I
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let : RiemannianBundle (TangentSpace J : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle F (TangentSpace J : N → Type _) :=
    ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
  have : RegularSpace N :=
    DifferentialGeometry.Topology.Manifold.regularSpace_of_chartedSpace J
  let : PseudoEMetricSpace N := PseudoEMetricSpace.ofRiemannianMetric J N
  let C : ℝ≥0 := ⟨L, hL⟩
  have hCcoe : (C : ENNReal) = ENNReal.ofReal L :=
    (ENNReal.ofReal_eq_coe_nnreal hL).symm
  have hfinite : riemannianEDistOf g x y ≠ ⊤ :=
    riemannianEDistOf_ne_top (I := I) g x y
  let R : ℝ := (riemannianEDistOf g x y).toReal + 1
  have hRpos : 0 < R := by positivity
  have hxy : edist x y < ENNReal.ofReal R := by
    change riemannianEDistOf g x y < ENNReal.ofReal R
    rw [← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff hRpos).mpr (by dsimp [R]; linarith)
  have hspeed : ∀ z : M, ∀ v : TangentSpace I z,
      ‖mfderiv I J f z v‖ₑ ≤ (C : ENNReal) * ‖v‖ₑ := by
    intro z v
    have hcod : ‖mfderiv I J f z v‖ₑ =
        ENNReal.ofReal (Real.sqrt (h.inner (f z)
          (mfderiv I J f z v) (mfderiv I J f z v))) := by
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      rfl
    have hdom : ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner z v v)) := by
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      rfl
    rw [hcod, hdom, hCcoe, ← ENNReal.ofReal_mul hL]
    exact ENNReal.ofReal_le_ofReal (hbound z v)
  have hmain := Manifold.edist_map_le_mul_of_enorm_mfderiv_le_on_closedEBall
    (f := f) (U := Set.univ) isOpen_univ (hf.of_le (by simp)).contMDiffOn
    (R := R) (C := C) (subset_univ _) (fun z _ => hspeed z) hxy
  calc
    riemannianEDistOf h (f x) (f y) = edist (f x) (f y) := rfl
    _ ≤ (C : ENNReal) * edist x y := hmain
    _ = ENNReal.ofReal L * riemannianEDistOf g x y := by
      rw [hCcoe]
      rfl

end DifferentialGeometry.Geometry.Metric
