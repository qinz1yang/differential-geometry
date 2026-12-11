module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.ComparisonOnWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientExtension.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalBackwardExtension

public section
section x_descaf_design_111_13


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem eventually_window_of_depth_tendsto {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi}
    {sigma' : ℕ → ℕ} (hσ : Filter.Tendsto (fun i => X.depth (sigma' i))
      Filter.atTop Filter.atTop) :
    ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier →
      ∀ᶠ i in Filter.atTop, Set.Icc a b ⊆ (X.interval (sigma' i)).carrier := by
  intro a b hab hsub
  have hb : b ≤ 0 := by
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, Set.mem_Iic] using
      hsub (Set.right_mem_Icc.mpr hab)
  filter_upwards [hσ.eventually (Filter.eventually_ge_atTop (|a| + 1))] with i hi
  rw [X.carrier_eq (sigma' i)]
  intro s hs
  exact ⟨by nlinarith [neg_le_abs a, hi, X.depth_pos (sigma' i), hs.1], hs.2.trans hb⟩

theorem isHalfLineExtension_of_eventually_metricComparisonOn
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : Analysis.TimeInterval.RealTimeInterval} (B : BackwardExtension L J)
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M} {diagonal : ℕ → ℕ}
    (hdiag : StrictMono diagonal)
    (hg0 : g 0 = L.space.metric)
    (hagree : ∀ s ∈ J.carrier, g s = B.solution.metric s)
    (hcomparison : ∀ K : Set L.space.M, IsCompact K → ∀ a b : ℝ, a ≤ b → b ≤ 0 →
      ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in Filter.atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun s => g s)
          (fun s => (X.term (L.subseq (B.subseq (diagonal i)))).S.metric s)
          (L.maps.partialDiffeomorph (B.subseq (diagonal i)))
          K (Set.Icc a b) order eps)) :
    IsHalfLineExtension B g := by
  have hσ : Filter.Tendsto (fun i => X.depth (L.subseq (B.subseq (diagonal i))))
      Filter.atTop Filter.atTop :=
    X.depth_tendsto.comp (L.strictMono.tendsto_atTop.comp
      (B.strictMono.tendsto_atTop.comp hdiag.tendsto_atTop))
  refine ⟨hg0, hagree, diagonal, hdiag, ?_⟩
  refine Compactness.Limits.convergesOn_of_eventually_metricComparisonOn (X := X.toFlowSequence) (P := L.space)
    (F := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps L.maps (B.subseq ∘ diagonal) (B.strictMono.comp hdiag))
    (S := ({ metric := g } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M)))
    (eventually_window_of_depth_tendsto hσ) ?_
  intro K hK a b hab hsub order eps heps
  filter_upwards [hcomparison K hK a b hab (by
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, Set.mem_Iic] using
      hsub (Set.right_mem_Icc.mpr hab)) order eps heps] with i hi
  simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps, Function.comp_apply] using hi

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end x_descaf_design_111_13


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem convergesOn_subsequence {X : Compactness.Foundations.FlowSequence.{u}}
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {f : ℕ → ℕ}
    {F : Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.atTime 0) P f}
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)}
    (hconv : Compactness.Limits.ConvergesOn F S D) {k : ℕ → ℕ} (hk : StrictMono k) :
    Compactness.Limits.ConvergesOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps F k hk) S D := by
  intro K hK a b hab hsub order eps heps
  simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps, Function.comp_apply] using
    hk.tendsto_atTop.eventually (hconv K hK a b hab hsub order eps heps)

theorem slabComparison_subsequence {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta : ℝ} {k : ℕ → ℕ}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) {e : ℕ → ℕ} (he : StrictMono e) :
    SlabComparison L delta (k ∘ e) g := by
  intro K hK a b hab hsub order eps heps
  simpa only [Function.comp_apply] using
    he.tendsto_atTop.eventually (hcomp K hK a b hab hsub order eps heps)

theorem isHalfLineExtension_of_eventually_metricComparisonOn_subsequence
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : Analysis.TimeInterval.RealTimeInterval} (B : BackwardExtension L J)
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M} {diagonal : ℕ → ℕ}
    (hdiag : StrictMono diagonal)
    (hg0 : g 0 = L.space.metric)
    (hagree : ∀ s ∈ J.carrier, g s = B.solution.metric s)
    (hcomparison : ∀ K : Set L.space.M, IsCompact K → ∀ a b : ℝ, a ≤ b → b ≤ 0 →
      ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in Filter.atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun s => g s)
          (fun s => (X.term (L.subseq (B.subseq (diagonal i)))).S.metric s)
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
