module

public import DifferentialGeometry.Geometry.Metric.Construction.SmoothMetricFromCoefficients

@[expose] public section

noncomputable section
open Bundle Manifold Set ContinuousLinearMap
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace SmoothRiemannianMetric

private def coframeBilin {ι : Type*} [Fintype ι]
    (θ : (x : M) → ι → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ∑ i, (θ x i).smulRight (θ x i)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem coframeBilin_apply {ι : Type*} [Fintype ι]
    (θ : (x : M) → ι → TangentSpace I x →L[ℝ] ℝ) (x : M) (v w : TangentSpace I x) :
    coframeBilin (I := I) θ x v w = ∑ i, θ x i v * θ x i w := by
  have h : coframeBilin (I := I) θ x = ∑ i, (θ x i).smulRight (θ x i) := rfl
  rw [h]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem coframeBilin_symm {ι : Type*} [Fintype ι]
    (θ : (x : M) → ι → TangentSpace I x →L[ℝ] ℝ) (x : M)
    (v w : TangentSpace I x) : coframeBilin (I := I) θ x v w = coframeBilin (I := I) θ x w v := by
  rw [coframeBilin_apply, coframeBilin_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm (θ x i v) (θ x i w)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem coframeBilin_pos {ι : Type*} [Fintype ι]
    (θ : (x : M) → ι → TangentSpace I x →L[ℝ] ℝ)
    (hpos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < ∑ i, (θ x i v) ^ 2)
    (x : M) (v : TangentSpace I x) (hv : v ≠ 0) : 0 < coframeBilin (I := I) θ x v v := by
  rw [coframeBilin_apply]
  simpa only [pow_two] using hpos x v hv

private theorem coframeBilin_coeff {ι : Type*} [Fintype ι]
    (θ : (x : M) → ι → TangentSpace I x →L[ℝ] ℝ)
    (hθ : ∀ (x₀ : M) (k : Fin (Module.finrank ℝ E)) (i : ι),
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun x => θ x i (DifferentialGeometry.Geometry.frameVec (I := I) x₀ k x))
        (trivializationAt E (TangentSpace I) x₀).baseSet)
    (x₀ : M) (k l : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => coframeBilin (I := I) θ x (DifferentialGeometry.Geometry.frameVec (I := I) x₀ k x)
        (DifferentialGeometry.Geometry.frameVec (I := I) x₀ l x))
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  have hs : ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => ∑ i, θ x i (DifferentialGeometry.Geometry.frameVec (I := I) x₀ k x) *
        θ x i (DifferentialGeometry.Geometry.frameVec (I := I) x₀ l x))
      (trivializationAt E (TangentSpace I) x₀).baseSet :=
    contMDiffOn_finsetSum fun i _ => (hθ x₀ k i).mul (hθ x₀ l i)
  refine hs.congr ?_
  intro x _
  exact coframeBilin_apply (I := I) θ x _ _

theorem exists_ofTrivializedCoframe {ι : Type*} [Fintype ι]
    (θ : (x : M) → ι → TangentSpace I x →L[ℝ] ℝ)
    (hθ : ∀ (x₀ : M) (k : Fin (Module.finrank ℝ E)) (i : ι),
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun x => θ x i (DifferentialGeometry.Geometry.frameVec (I := I) x₀ k x))
        (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hpos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < ∑ i, (θ x i v) ^ 2) :
    ∃ g : SmoothRiemannianMetric I M,
      ∀ (x : M) (v w : TangentSpace I x), g.inner x v w = ∑ i, θ x i v * θ x i w := by
  refine ⟨(DifferentialGeometry.Geometry.smoothMetric_of_localCoeff (coframeBilin (I := I) θ)
    (coframeBilin_symm (I := I) θ) (coframeBilin_pos (I := I) θ hpos) (coframeBilin_coeff (I := I) θ hθ)).choose, ?_⟩
  intro x v w
  have h := (DifferentialGeometry.Geometry.smoothMetric_of_localCoeff (coframeBilin (I := I) θ)
    (coframeBilin_symm (I := I) θ) (coframeBilin_pos (I := I) θ hpos) (coframeBilin_coeff (I := I) θ hθ)).choose_spec x v w
  rw [h]
  exact coframeBilin_apply (I := I) θ x v w

noncomputable def ofTrivializedCoframe {ι : Type*} [Fintype ι]
    (θ : (x : M) → ι → TangentSpace I x →L[ℝ] ℝ)
    (hθ : ∀ (x₀ : M) (k : Fin (Module.finrank ℝ E)) (i : ι),
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun x => θ x i (DifferentialGeometry.Geometry.frameVec (I := I) x₀ k x))
        (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hpos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < ∑ i, (θ x i v) ^ 2) :
    SmoothRiemannianMetric I M :=
  (exists_ofTrivializedCoframe θ hθ hpos).choose

theorem ofTrivializedCoframe_inner {ι : Type*} [Fintype ι]
    (θ : (x : M) → ι → TangentSpace I x →L[ℝ] ℝ)
    (hθ : ∀ (x₀ : M) (k : Fin (Module.finrank ℝ E)) (i : ι),
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun x => θ x i (DifferentialGeometry.Geometry.frameVec (I := I) x₀ k x))
        (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hpos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < ∑ i, (θ x i v) ^ 2)
    (x : M) (v w : TangentSpace I x) :
    (ofTrivializedCoframe θ hθ hpos).inner x v w = ∑ i, θ x i v * θ x i w :=
  (exists_ofTrivializedCoframe θ hθ hpos).choose_spec x v w

end SmoothRiemannianMetric

end DifferentialGeometry
