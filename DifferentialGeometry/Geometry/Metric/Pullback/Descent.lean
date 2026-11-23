module

public import DifferentialGeometry.Geometry.Metric.Pullback.Local.Defs
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E F G H H' H'' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {K : ModelWithCorners ℝ G H''}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]

omit [FiniteDimensional ℝ F] [IsManifold K ∞ P] in
theorem exists_descended_chart [T2Space M] {g : SmoothRiemannianMetric I M}
    {gQ : SmoothRiemannianMetric J N} {π : M → N} (hπ : IsLocalDiffeomorph I J ∞ π)
    (hpull : localPullMetric gQ π hπ = g) (e : PartialDiffeomorph K I P M ∞) {y : M}
    (hy : y ∈ e.target) :
    ∃ d : PartialDiffeomorph K J P N ∞, π y ∈ d.target ∧ d.source ⊆ e.source ∧
      ∀ p ∈ d.source, ∀ v w : TangentSpace K p,
        gQ.inner (d p) (mfderiv K J d p v) (mfderiv K J d p w) =
          g.inner (e p) (mfderiv K I e p v) (mfderiv K I e p w) := by
  obtain ⟨Φ, hyΦ, hΦ⟩ := hπ y
  let d := e.trans Φ
  refine ⟨d, ?_, fun p hp => hp.1, ?_⟩
  · change π y ∈ Φ.target ∩ Φ.symm ⁻¹' e.target
    rw [hΦ hyΦ]
    refine ⟨Φ.map_source hyΦ, ?_⟩
    rw [Set.mem_preimage, PartialDiffeomorph.symm_toPartialEquiv,
      Φ.toPartialEquiv.left_inv hyΦ]
    exact hy
  · intro p hp v w
    have hpe : p ∈ e.source := hp.1
    have hpΦ : e p ∈ Φ.source := hp.2
    have hdp : d p = π (e p) := (hΦ hpΦ).symm
    have hloc : (d : P → N) =ᶠ[𝓝 p] π ∘ e := by
      filter_upwards [d.open_source.mem_nhds hp] with z hz
      exact (hΦ hz.2).symm
    have he : MDifferentiableAt K I e p := e.mdifferentiableAt (by decide) hpe
    have hπd : MDifferentiableAt I J π (e p) :=
      (hπ.contMDiff.mdifferentiableAt (by decide))
    have hder (u : TangentSpace K p) :
        mfderiv K J d p u = mfderiv I J π (e p) (mfderiv K I e p u) := by
      rw [hloc.mfderiv_eq]
      exact mfderiv_comp_apply p hπd he u
    rw [hder, hder, hdp, ← hpull, localPullMetric_inner]

end DifferentialGeometry.Geometry
