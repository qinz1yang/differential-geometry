module

public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.Connection.MetricTrace.IteratedCovariantCalculus

public section


set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {T : ℝ} {hT : 0 < T}

local notation "TF " k => TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
  (n := (∞ : WithTop ℕ∞)) k

namespace IterCovCtl

variable {g : ℝ → SmoothRiemannianMetric I M} {ρ : ℝ → ℝ} {J : Set ℝ} {U : ℕ → ℝ → M → ℝ}

omit [I.Boundaryless] in
theorem congr_w {w w' m k : ℕ} {A : ℝ → TF k} (h : w = w') (hA : IterCovCtl g ρ J U w m A) :
    IterCovCtl g ρ J U w' m A := h ▸ hA

omit [I.Boundaryless] in
theorem iter {w m k : ℕ} {A : ℝ → TF k} (hA : IterCovCtl g ρ J U w m A) :
    ∀ q : ℕ, IterCovCtl g ρ J U (w + q) (m + q)
      (fun t => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (g t) k (A t) q)
  | 0 => hA
  | q + 1 => (iter hA q).cov

omit [I.Boundaryless] [T2Space M] in
theorem normSq0S_metricTensorField_le (g : SmoothRiemannianMetric I M) (x : M) :
    normSq0S g x 2 (MetricCompatibility.Tensor.metricTensorField g x) ≤ (Module.finrank ℝ E : ℝ) ^ 2 := by
  classical
  obtain ⟨b, hb⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis g x
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq g x 2 b (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal g b hb)]
  calc ∑ w : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)), TensorField.Coordinates.component0S b
        (MetricCompatibility.Tensor.metricTensorField g x) w ^ 2
      ≤ ∑ _w : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)), (1 : ℝ) := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [TensorField.Coordinates.component0S_apply, MetricCompatibility.Tensor.metricTensorField_apply, hb]
        split_ifs <;> norm_num
    _ = (Module.finrank ℝ E : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]
        simp only [nsmul_eq_mul, mul_one, Nat.cast_pow]
        rfl

omit [I.Boundaryless] in
theorem metricTensorField_ctl :
    IterCovCtl g ρ J (fun _ _ _ => (1 : ℝ)) 0 0 (fun t => MetricCompatibility.Tensor.metricTensorField (g t)) := by
  intro p
  refine ⟨(Module.finrank ℝ E : ℝ) ^ 2, fun t _ x => ?_⟩
  rcases p with _ | p
  · change ρ t ^ (0 + 0) * normSq0S (g t) x (2 + 0) (MetricCompatibility.Tensor.metricTensorField (g t) x) ≤ _ * 1
    simpa using normSq0S_metricTensorField_le (g t) x
  · rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov_metric_zero]
    have h0 : normSq0S (g t) x (2 + (p + 1)) ((0 : TF (2 + (p + 1))) x) = 0 := by
      rw [normSq0S_eq_zero_iff]; rfl
    rw [h0]
    simp only [mul_zero, mul_one]
    positivity

omit [I.Boundaryless] in
theorem ctl {Tst : ℝ} (hJ : ∀ t ∈ J, 0 < Tst - t)
    (hshi : ∀ p : ℕ, ∃ B : ℝ, ∀ t ∈ J, ∀ x,
      normSq0S (g t) x (4 + p)
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (g t) 4 (metricRm04 (g t)) p x) ≤
        B * (Tst - t) ^ (-(2 + p : ℝ))) :
    IterCovCtl g (fun t => 2 * (Tst - t)) J (fun _ _ _ => (1 : ℝ)) 2 0
      (fun t => metricRm04 (g t)) := by
  intro p
  obtain ⟨B, hB⟩ := hshi p
  refine ⟨2 ^ (2 + p) * B, fun t ht x => ?_⟩
  have hτ := hJ t ht
  have hpow : (Tst - t) ^ (2 + p) * (Tst - t) ^ (-(2 + p : ℝ)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hτ]
    push_cast
    simp
  have hb := hB t ht x
  calc (2 * (Tst - t)) ^ (2 + p) * normSq0S (g t) x (4 + p)
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (g t) 4 (metricRm04 (g t)) p x)
      = 2 ^ (2 + p) * ((Tst - t) ^ (2 + p) * normSq0S (g t) x (4 + p)
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (g t) 4 (metricRm04 (g t)) p x)) := by
        rw [mul_pow]; ring
    _ ≤ 2 ^ (2 + p) * ((Tst - t) ^ (2 + p) * (B * (Tst - t) ^ (-(2 + p : ℝ)))) := by
        gcongr
    _ = 2 ^ (2 + p) * B * 1 := by rw [← hpow]; ring

section Flow

end Flow

end IterCovCtl

end DifferentialGeometry.Geometry
