module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Defs

@[expose] public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale


namespace Embedding.Inclusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorSobolevWeight_mono {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : TensorEigenIdx (I := I) (M := M) g r s) {τ σ : ℝ} (hτσ : τ ≤ σ) :
    tensorSobolevWeight (I := I) (M := M) i τ ≤
      tensorSobolevWeight (I := I) (M := M) i σ := by
  unfold tensorSobolevWeight
  exact Real.rpow_le_rpow_of_exponent_le
    (one_le_one_add_lambda (I := I) (M := M) i) hτσ

namespace TensorHs

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

omit [NeZero (Module.finrank ℝ E)] in
lemma _root_.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs.weighted_summable_of_le {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    Summable (fun i : TensorEigenIdx (I := I) (M := M) g r s =>
      tensorSobolevWeight (I := I) (M := M) i τ * (T.coeff i) ^ 2) := by
  refine Summable.of_nonneg_of_le ?_ ?_ T.weighted_summable
  · intro i
    have hw : 0 ≤ tensorSobolevWeight (I := I) (M := M) i τ :=
      tensorSobolevWeight_nonneg (I := I) (M := M) i τ
    positivity
  · intro i
    have hmono : tensorSobolevWeight (I := I) (M := M) i τ ≤
        tensorSobolevWeight (I := I) (M := M) i σ :=
      tensorSobolevWeight_mono (I := I) (M := M) i hτσ
    exact mul_le_mul_of_nonneg_right hmono (sq_nonneg _)

def _root_.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs.inclusionFun {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    TensorHs (I := I) (M := M) g r s τ where
  coeff := T.coeff
  weighted_summable := TensorHs.weighted_summable_of_le (I := I) (M := M) hτσ T

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma _root_.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs.inclusionFun_coeff {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    (TensorHs.inclusionFun (I := I) (M := M) hτσ T).coeff = T.coeff := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma _root_.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs.inclusionFun_add {τ σ : ℝ} (hτσ : τ ≤ σ)
    (S T : TensorHs (I := I) (M := M) g r s σ) :
    TensorHs.inclusionFun (I := I) (M := M) hτσ (S + T) =
      TensorHs.inclusionFun (I := I) (M := M) hτσ S +
        TensorHs.inclusionFun (I := I) (M := M) hτσ T := by
  ext i
  simp only [TensorHs.inclusionFun_coeff, TensorHs.add_coeff]

omit [NeZero (Module.finrank ℝ E)] in
lemma _root_.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs.inclusionFun_smul {τ σ : ℝ} (hτσ : τ ≤ σ) (c : ℝ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    TensorHs.inclusionFun (I := I) (M := M) hτσ (c • T) =
      c • TensorHs.inclusionFun (I := I) (M := M) hτσ T := by
  ext i
  simp only [TensorHs.inclusionFun_coeff, TensorHs.smul_coeff]

omit [NeZero (Module.finrank ℝ E)] in
lemma _root_.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs.norm_inclusionFun_le {τ σ : ℝ} (hτσ : τ ≤ σ)
    (T : TensorHs (I := I) (M := M) g r s σ) :
    ‖TensorHs.inclusionFun (I := I) (M := M) hτσ T‖ ≤ ‖T‖ := by
  have h_t_sq : ‖TensorHs.inclusionFun (I := I) (M := M) hτσ T‖ ^ 2 =
      ∑' i, tensorSobolevWeight (I := I) (M := M) i τ * (T.coeff i) ^ 2 := by
    have h := TensorHs.norm_sq_eq_tsum (I := I) (M := M)
      (TensorHs.inclusionFun (I := I) (M := M) hτσ T)
    rwa [TensorHs.inclusionFun_coeff] at h
  have h_s_sq : ‖T‖ ^ 2 =
      ∑' i, tensorSobolevWeight (I := I) (M := M) i σ * (T.coeff i) ^ 2 :=
    TensorHs.norm_sq_eq_tsum (I := I) (M := M) T
  have h_le_terms : ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      tensorSobolevWeight (I := I) (M := M) i τ * (T.coeff i) ^ 2 ≤
        tensorSobolevWeight (I := I) (M := M) i σ * (T.coeff i) ^ 2 := by
    intro i
    exact mul_le_mul_of_nonneg_right
      (tensorSobolevWeight_mono (I := I) (M := M) i hτσ) (sq_nonneg _)
  have h_tsum_le :
      ∑' i, tensorSobolevWeight (I := I) (M := M) i τ * (T.coeff i) ^ 2 ≤
        ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
          (T.coeff i) ^ 2 :=
    Summable.tsum_le_tsum h_le_terms
      (TensorHs.weighted_summable_of_le (I := I) (M := M) hτσ T) T.weighted_summable
  have h_sq_le : ‖TensorHs.inclusionFun (I := I) (M := M) hτσ T‖ ^ 2 ≤ ‖T‖ ^ 2 := by
    rw [h_t_sq, h_s_sq]; exact h_tsum_le
  have h1 : 0 ≤ ‖TensorHs.inclusionFun (I := I) (M := M) hτσ T‖ := norm_nonneg _
  have h2 : 0 ≤ ‖T‖ := norm_nonneg T
  exact (sq_le_sq₀ h1 h2).mp h_sq_le

end TensorHs

def tensorHsInclusion {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {τ σ : ℝ} (hτσ : τ ≤ σ) :
    TensorHs (I := I) (M := M) g r s σ →L[ℝ]
      TensorHs (I := I) (M := M) g r s τ :=
  LinearMap.mkContinuous
    { toFun := TensorHs.inclusionFun (I := I) (M := M) hτσ
      map_add' := TensorHs.inclusionFun_add (I := I) (M := M) hτσ
      map_smul' := fun c T =>
        TensorHs.inclusionFun_smul (I := I) (M := M) hτσ c T }
    1
    (fun T => by
      change ‖TensorHs.inclusionFun (I := I) (M := M) hτσ T‖ ≤ 1 * ‖T‖
      rw [one_mul]
      exact TensorHs.norm_inclusionFun_le (I := I) (M := M) hτσ T)

namespace TensorHs

variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ}

def _root_.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs.finiteSupportSubmodule (σ : ℝ) :
    Submodule ℝ (TensorHs (I := I) (M := M) g r s σ) where
  carrier := {T | (Function.support T.coeff).Finite}
  add_mem' := by
    intro S T hS hT
    refine Set.Finite.subset (hS.union hT) ?_
    intro i hi
    simp only [Function.mem_support, TensorHs.add_coeff, ne_eq] at hi
    by_contra hcon
    simp only [Set.mem_union, Function.mem_support, ne_eq, not_or,
      not_not] at hcon
    exact hi (by rw [hcon.1, hcon.2, add_zero])
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, TensorHs.zero_coeff]
    refine Set.finite_empty.subset ?_
    intro i hi
    simp only [Function.mem_support, ne_eq, not_true_eq_false] at hi
  smul_mem' := by
    intro c T hT
    refine Set.Finite.subset hT ?_
    intro i hi
    simp only [Function.mem_support, TensorHs.smul_coeff, ne_eq] at hi
    simp only [Function.mem_support, ne_eq]
    intro hcon
    exact hi (by rw [hcon, mul_zero])

end TensorHs

namespace TensorHs

variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ}

end TensorHs

def tensorHsHilbertBasis {g : SmoothRiemannianMetric I M} {r s : ℕ} (σ : ℝ) :
    HilbertBasis (TensorEigenIdx (I := I) (M := M) g r s) ℝ
      (TensorHs (I := I) (M := M) g r s σ) :=
  HilbertBasis.ofRepr
    (TensorHs.rescaleEquivL2 (I := I) (M := M)
      (g := g) (r := r) (s := s) (σ := σ))

end Embedding.Inclusion


end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale

end
