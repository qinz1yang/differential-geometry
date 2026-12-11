module

public import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.ManifoldC0
public import DifferentialGeometry.Geometry.Connection.CovariantGradient.Defs
public import DifferentialGeometry.Geometry.Connection.CovariantGradient.Iterated

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology Metric DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

section InnerProductSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

local instance Embedding.CovariantDerivative.tensorRSRiemannianNormedAddCommGroup
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M ↦ DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b)]
    (b : M) : NormedAddCommGroup (DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

noncomputable def iteratedCovGradSobolevNorm
    (g : SmoothRiemannianMetric I M) (r s k j : ℕ) (T : SmoothCcTensor g r s) : ℝ :=
  ‖TensorHilbert.Hilbert.toHs (g := g) (r := r) (s := s + j) (2 * (k - j))
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g r s j T)‖

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [BoundarylessManifold I M] in
theorem iteratedCovGrad_toSobolev_embedding_Cm
    (g : SmoothRiemannianMetric I M) (r s k m : ℕ)
    (h_super : 2 * k > Module.finrank ℝ E + 2 * m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : SmoothCcTensor g r s) (x : M),
        (∑ j ∈ Finset.range (m + 1),
            (letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r (s + j) I b) :=
              DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r (s + j)
            ‖(DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g r s j T).toSection x‖)) ≤
          C * ∑ j ∈ Finset.range (m + 1),
            iteratedCovGradSobolevNorm g r s k j T := by
  classical
  have h_perdeg : ∀ j : ℕ,
      ∃ Cj : ℝ, 0 < Cj ∧ (j ≤ m → ∀ (T : SmoothCcTensor g r s) (x : M),
        (letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r (s + j) I b) :=
          DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r (s + j)
        ‖(DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g r s j T).toSection x‖) ≤
          Cj * iteratedCovGradSobolevNorm g r s k j T) := by
    intro j
    by_cases hjm : j ≤ m
    · have h_super_j : 2 * (k - j) > Module.finrank ℝ E + 2 * 0 := by omega
      obtain ⟨Cj, hCj_pos, hCj⟩ :=
        tensorPouSobolevHilbert_embedding_Ck_gNorm (I := I) (M := M)
          g r (s + j) (k - j) 0 h_super_j
      exact ⟨Cj, hCj_pos,
        fun _ T x => hCj (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g r s j T) x⟩
    · exact ⟨1, one_pos, fun h => absurd h hjm⟩
  choose Cfun hCfun_pos hCfun using h_perdeg
  have hne : (Finset.range (m + 1)).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m)
  set j₀ : ℕ := hne.choose with hj₀_def
  have hj₀ : j₀ ∈ Finset.range (m + 1) := hne.choose_spec
  refine ⟨(Finset.range (m + 1)).sup' hne Cfun + 1, ?_, ?_⟩
  · have hpos : 0 < Cfun j₀ := hCfun_pos j₀
    have hle : Cfun j₀ ≤ (Finset.range (m + 1)).sup' hne Cfun :=
      Finset.le_sup' Cfun hj₀
    linarith
  · intro T x
    set Cmax : ℝ := (Finset.range (m + 1)).sup' hne Cfun with hCmax_def
    have hCmax_nn : 0 ≤ Cmax :=
      le_trans (le_of_lt (hCfun_pos j₀)) (Finset.le_sup' Cfun hj₀)
    calc (∑ j ∈ Finset.range (m + 1),
            (letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r (s + j) I b) :=
              DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r (s + j)
            ‖(DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g r s j T).toSection x‖))
        ≤ ∑ j ∈ Finset.range (m + 1),
            Cmax * iteratedCovGradSobolevNorm g r s k j T := by
          refine Finset.sum_le_sum ?_
          intro j hj
          have hjm : j ≤ m := by have := Finset.mem_range.mp hj; omega
          refine le_trans (hCfun j hjm T x) ?_
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact Finset.le_sup' Cfun hj
      _ = Cmax * ∑ j ∈ Finset.range (m + 1),
            iteratedCovGradSobolevNorm g r s k j T := by
          rw [Finset.mul_sum]
      _ ≤ (Cmax + 1) * ∑ j ∈ Finset.range (m + 1),
            iteratedCovGradSobolevNorm g r s k j T := by
          refine mul_le_mul_of_nonneg_right (by linarith) ?_
          refine Finset.sum_nonneg (fun j _ => ?_)
          unfold iteratedCovGradSobolevNorm
          exact norm_nonneg _

end InnerProductSpaceModel

end DifferentialGeometry.Analysis.Sobolev

end
