module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.ComparisonOnWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientExtension.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalBackwardExtension

@[expose] public section
section x_descaf_design_111_13

open DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem eventually_window_of_depth_tendsto {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi}
    {sigma' : ℕ → ℕ} (hσ : Filter.Tendsto (fun i => X.depth (sigma' i))
      Filter.atTop Filter.atTop) :
    ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ ancientTimeInterval.carrier →
      ∀ᶠ i in Filter.atTop, Set.Icc a b ⊆ (X.interval (sigma' i)).carrier := by
  intro a b hab hsub
  have hb : b ≤ 0 := by
    simpa only [ancientTimeInterval_carrier, Set.mem_Iic] using
      hsub (Set.right_mem_Icc.mpr hab)
  filter_upwards [hσ.eventually (Filter.eventually_ge_atTop (|a| + 1))] with i hi
  rw [X.carrier_eq (sigma' i)]
  intro s hs
  exact ⟨by nlinarith [neg_le_abs a, hi, X.depth_pos (sigma' i), hs.1], hs.2.trans hb⟩

theorem isHalfLineExtension_of_eventually_metricComparisonOn
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : RealTimeInterval} (B : BackwardExtension L J)
    {g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel L.space.M} {diagonal : ℕ → ℕ}
    (hdiag : StrictMono diagonal)
    (hg0 : g 0 = L.space.metric)
    (hagree : ∀ s ∈ J.carrier, g s = B.solution.base.metric s)
    (hcomparison : ∀ K : Set L.space.M, IsCompact K → ∀ a b : ℝ, a ≤ b → b ≤ 0 →
      ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in Filter.atTop,
        Nonempty (Geometry.Metric.Comparison.MetricComparisonOn (fun s => g s)
          (fun s => (X.term (L.subseq (B.subseq (diagonal i)))).S.base.metric s)
          (L.maps.partialDiffeomorph (B.subseq (diagonal i)))
          K (Set.Icc a b) order eps)) :
    IsHalfLineExtension B g := by
  have hσ : Filter.Tendsto (fun i => X.depth (L.subseq (B.subseq (diagonal i))))
      Filter.atTop Filter.atTop :=
    X.depth_tendsto.comp (L.strictMono.tendsto_atTop.comp
      (B.strictMono.tendsto_atTop.comp hdiag.tendsto_atTop))
  refine ⟨hg0, hagree, diagonal, hdiag, ?_⟩
  refine convergesOn_of_eventually_metricComparisonOn (X := X.toFlowSequence) (P := L.space)
    (F := subsequenceMaps L.maps (B.subseq ∘ diagonal) (B.strictMono.comp hdiag))
    (S := ({ base := { metric := g } } :
      SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := L.space.M) ancientTimeInterval))
    (eventually_window_of_depth_tendsto hσ) ?_
  intro K hK a b hab hsub order eps heps
  filter_upwards [hcomparison K hK a b hab (by
    simpa only [ancientTimeInterval_carrier, Set.mem_Iic] using
      hsub (Set.right_mem_Icc.mpr hab)) order eps heps] with i hi
  simpa only [subsequenceMaps, Function.comp_apply] using hi

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end x_descaf_design_111_13

open DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem convergesOn_subsequence {X : FlowSequence.{u}}
    {P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel} {f : ℕ → ℕ}
    {F : PointedRiemannianConvergenceMaps (I := Topology.Manifold.ThreeSpaceModel) (X.atTime 0) P f}
    {D : RealTimeInterval} {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M) D}
    (hconv : ConvergesOn F S) {k : ℕ → ℕ} (hk : StrictMono k) :
    ConvergesOn (subsequenceMaps F k hk) S := by
  intro K hK a b hab hsub order eps heps
  simpa only [subsequenceMaps, Function.comp_apply] using
    hk.tendsto_atTop.eventually (hconv K hK a b hab hsub order eps heps)

theorem slabComparison_subsequence {X : FlowSequence.{u}} {depthBound : ℝ}
    (L : StaticTerminalLimit X depthBound) {delta : ℝ} {k : ℕ → ℕ}
    {g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) {e : ℕ → ℕ} (he : StrictMono e) :
    SlabComparison L delta (k ∘ e) g := by
  intro K hK a b hab hsub order eps heps
  simpa only [Function.comp_apply] using
    he.tendsto_atTop.eventually (hcomp K hK a b hab hsub order eps heps)

theorem isHalfLineExtension_of_eventually_metricComparisonOn_subsequence
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : RealTimeInterval} (B : BackwardExtension L J)
    {g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel L.space.M} {diagonal : ℕ → ℕ}
    (hdiag : StrictMono diagonal)
    (hg0 : g 0 = L.space.metric)
    (hagree : ∀ s ∈ J.carrier, g s = B.solution.base.metric s)
    (hcomparison : ∀ K : Set L.space.M, IsCompact K → ∀ a b : ℝ, a ≤ b → b ≤ 0 →
      ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in Filter.atTop,
        Nonempty (Geometry.Metric.Comparison.MetricComparisonOn (fun s => g s)
          (fun s => (X.term (L.subseq (B.subseq (diagonal i)))).S.base.metric s)
          (L.maps.partialDiffeomorph (B.subseq (diagonal i)))
          K (Set.Icc a b) order eps))
    {e : ℕ → ℕ} (he : StrictMono e) :
    IsHalfLineExtension B g :=
  isHalfLineExtension_of_eventually_metricComparisonOn B (hdiag.comp he) hg0 hagree
    (fun K hK a b hab hb order eps heps =>
      by
        simpa only [Function.comp_apply] using
          he.tendsto_atTop.eventually (hcomparison K hK a b hab hb order eps heps))

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
