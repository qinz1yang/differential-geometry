module

public import Mathlib.Analysis.Normed.Group.Tannery
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Defs
public import DifferentialGeometry.Analysis.Integration.L2.WeightedConvergence

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open Manifold Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorHs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ}

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

theorem tendsto_of_coeff_of_summable_bound {α : Type*} {l : Filter α}
    {f : α → TensorHs (I := I) (M := M) g r s σ}
    {v : TensorHs (I := I) (M := M) g r s σ}
    (hcoeff : ∀ i, Tendsto (fun x => (f x).coeff i) l (𝓝 (v.coeff i)))
    {B : TensorEigenIdx (I := I) (M := M) g r s → ℝ} (hB : Summable B)
    (hbound : ∀ᶠ x in l, ∀ i,
      tensorSobolevWeight (I := I) (M := M) i σ * ((f x).coeff i) ^ 2 ≤ B i) :
    Tendsto f l (𝓝 v) := by
  have hlim : Tendsto
      (fun x => ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
        ((f x).coeff i - v.coeff i) ^ 2) l (𝓝 (0 : ℝ)) :=
    DifferentialGeometry.Analysis.tendsto_tsum_weighted_sq_of_coeff_of_summable_bound
      (fun i => tensorSobolevWeight_nonneg (I := I) (M := M) i σ) hcoeff hB hbound
      v.weighted_summable
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hroot := (Real.continuous_sqrt.tendsto 0).comp hlim
  have hsub : ∀ x i, (f x - v).coeff i = (f x).coeff i - v.coeff i := by
    intro x i
    simp only [sub_eq_add_neg, add_coeff, neg_coeff]
  simpa only [Real.sqrt_zero, Function.comp_def, norm_eq_sqrt_tsum, hsub] using hroot

theorem continuousOn_of_coeff_of_summable_bound {α : Type*} [TopologicalSpace α]
    {K : Set α} {f : α → TensorHs (I := I) (M := M) g r s σ}
    (hcoeff : ∀ i, ContinuousOn (fun x => (f x).coeff i) K)
    {B : TensorEigenIdx (I := I) (M := M) g r s → ℝ} (hB : Summable B)
    (hbound : ∀ x ∈ K, ∀ i,
      tensorSobolevWeight (I := I) (M := M) i σ * ((f x).coeff i) ^ 2 ≤ B i) :
    ContinuousOn f K := by
  intro x hx
  exact tendsto_of_coeff_of_summable_bound (fun i => hcoeff i x hx) hB
    (mem_of_superset self_mem_nhdsWithin fun y hy => hbound y hy)

end DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorHs
