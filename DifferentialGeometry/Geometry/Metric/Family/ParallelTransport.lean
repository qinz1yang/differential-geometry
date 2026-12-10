module

public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NeZero (Module.finrank ℝ E)]

omit [NeZero (Module.finrank ℝ E)] in
theorem hasDerivAt_inner_of_metric_derivative_eq_neg_two_mul
    {α : ℝ → M} {V W : (s : ℝ) → TangentSpace I (α s)}
    (g : ℝ → SmoothRiemannianMetric I M)
    (A : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x)
    (c : ℝ → ℝ) (s : ℝ)
    (hderiv : HasDerivAt
      (fun r : ℝ => (g r).inner (α r) (V r) (W r))
      ((g s).inner (α s) (covDerivAlong (I := I) (g s) α V s) (W s) +
        (g s).inner (α s) (V s) (covDerivAlong (I := I) (g s) α W s) +
        ((-2 : ℝ) * c s) * (g s).inner (α s) (A s (α s) (V s)) (W s)) s)
    (hV : covDerivAlong (I := I) (g s) α V s = c s • A s (α s) (V s))
    (hW : covDerivAlong (I := I) (g s) α W s = c s • A s (α s) (W s))
    (hsym : (g s).inner (α s) (A s (α s) (V s)) (W s) =
      (g s).inner (α s) (V s) (A s (α s) (W s))) :
    HasDerivAt (fun r : ℝ => (g r).inner (α r) (V r) (W r)) 0 s := by
  refine hderiv.congr_deriv ?_
  rw [hV, hW]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [hsym]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem inner_eq_of_metric_derivative_eq_neg_two_mul
    {α : ℝ → M} {V W : (s : ℝ) → TangentSpace I (α s)}
    (g : ℝ → SmoothRiemannianMetric I M)
    (A : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x)
    (c : ℝ → ℝ) {K : Set ℝ} (hK : IsPreconnected K)
    (hderiv : ∀ s ∈ K, HasDerivAt
      (fun r : ℝ => (g r).inner (α r) (V r) (W r))
      ((g s).inner (α s) (covDerivAlong (I := I) (g s) α V s) (W s) +
        (g s).inner (α s) (V s) (covDerivAlong (I := I) (g s) α W s) +
        ((-2 : ℝ) * c s) * (g s).inner (α s) (A s (α s) (V s)) (W s)) s)
    (hV : ∀ s ∈ K,
      covDerivAlong (I := I) (g s) α V s = c s • A s (α s) (V s))
    (hW : ∀ s ∈ K,
      covDerivAlong (I := I) (g s) α W s = c s • A s (α s) (W s))
    (hsym : ∀ s ∈ K,
      (g s).inner (α s) (A s (α s) (V s)) (W s) =
        (g s).inner (α s) (V s) (A s (α s) (W s)))
    {s t : ℝ} (hs : s ∈ K) (ht : t ∈ K) :
    (g s).inner (α s) (V s) (W s) = (g t).inner (α t) (V t) (W t) := by
  let F : ℝ → ℝ := fun r => (g r).inner (α r) (V r) (W r)
  have hzero : ∀ u ∈ K, HasDerivAt F 0 u := by
    intro u hu
    exact hasDerivAt_inner_of_metric_derivative_eq_neg_two_mul
      g A c u (hderiv u hu) (hV u hu) (hW u hu) (hsym u hu)
  have hconst {u v : ℝ} (hu : u ∈ K) (hv : v ∈ K) (huv : u ≤ v) : F v = F u := by
    have hsub : Icc u v ⊆ K := hK.ordConnected.out hu hv
    have hbound : ‖F v - F u‖ ≤ (0 : ℝ) * ‖v - u‖ :=
      (convex_Icc u v).norm_image_sub_le_of_norm_deriv_le
        (f := F) (s := Icc u v)
        (fun r hr => (hzero r (hsub hr)).differentiableAt)
        (fun r hr => by rw [(hzero r (hsub hr)).deriv, norm_zero])
        ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩
    have hnorm : ‖F v - F u‖ ≤ 0 := by simpa only [zero_mul] using hbound
    have hsub0 : F v - F u = 0 :=
      norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
    exact sub_eq_zero.mp hsub0
  rcases le_total s t with hst | hts
  · exact (hconst hs ht hst).symm
  · exact hconst ht hs hts

end DifferentialGeometry.Geometry.Metric
