module

public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

theorem metricPathELength_comp_le_of_metric_le
    (g : SmoothRiemannianMetric J N) (h : SmoothRiemannianMetric I M)
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (hle : ∀ x, ∀ v : TangentSpace I x,
      g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ h.inner x v v)
    {γ : ℝ → M} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    metricPathELength (I := J) g (f ∘ γ) a b ≤
      metricPathELength (I := I) h γ a b := by
  rw [metricPathELength_eq, metricPathELength_eq]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  have htd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt (by norm_num)
  have hfd : MDifferentiableAt I J f (γ t) := hf.mdifferentiableAt (by simp)
  rw [mfderiv_comp_apply t hfd htd]
  exact ENNReal.ofReal_le_ofReal
    (Real.sqrt_le_sqrt (hle (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)))

theorem riemannianEDistOf_map_le_of_metric_le
    (g : SmoothRiemannianMetric J N) (h : SmoothRiemannianMetric I M)
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (hle : ∀ x, ∀ v : TangentSpace I x,
      g.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ h.inner x v v)
    (x y : M) :
    riemannianEDistOf (I := J) g (f x) (f y) ≤
      riemannianEDistOf (I := I) h x y := by
  by_contra hnot
  have hlt : riemannianEDistOf (I := I) h x y <
      riemannianEDistOf (I := J) g (f x) (f y) := not_le.mp hnot
  obtain ⟨r, hr1, hr2⟩ := exists_between hlt
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_edistOf_lt (I := I) h hr1
  have hmap : ContMDiffOn 𝓘(ℝ, ℝ) J 1 (f ∘ γ) (Icc 0 1) :=
    (hf.of_le (by simp)).comp_contMDiffOn hγ
  have hlen' := metricPathELength_comp_le_of_metric_le g h f hf hle hγ
  have hbound := edistOf_le_metricPathELength (I := J) g
    (by norm_num : (0 : ℝ) ≤ 1) hmap
  simp only [Function.comp_apply, hγ0, hγ1] at hbound
  exact (not_lt_of_ge hbound) (lt_of_le_of_lt hlen' (lt_trans hlen hr2))

end DifferentialGeometry
