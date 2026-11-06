module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.TimeSingularRicci

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Extinction.Families
open scoped ENNReal Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

theorem upperRightDiniLE_of_hasDerivAt {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) :
    UpperRightDiniLE f x d := by
  intro ε hε
  have ht : Tendsto (slope f x) (𝓝[≠] x) (𝓝 d) := hasDerivAt_iff_tendsto_slope.mp h
  have ht' : Tendsto (slope f x) (𝓝[>] x) (𝓝 d) :=
    ht.mono_left (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
  exact ht'.eventually (Iic_mem_nhds (by linarith : d < d + ε))

theorem upperRightDiniLE_comp_add {g : ℝ → ℝ} {x c d : ℝ}
    (h : UpperRightDiniLE g (x + c) d) : UpperRightDiniLE (fun y => g (y + c)) x d := by
  intro ε hε
  have hmap : Tendsto (fun y => y + c) (𝓝[>] x) (𝓝[>] (x + c)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : Continuous fun y : ℝ => y + c := continuous_id.add continuous_const
      exact (hcont.tendsto x).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [mem_Ioi] at hy ⊢
      linarith
  filter_upwards [hmap.eventually (h ε hε)] with y hy
  have hs : slope (fun y => g (y + c)) x y = slope g (x + c) (y + c) := by
    simp only [slope_def_field]
    congr 1
    ring
  rw [hs]
  exact hy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
  {D : RealTimeInterval}

end DifferentialGeometry.RicciFlow.LongTime
