module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsOfExports
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CornerRankDescent

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

def JunctionRimExitWithCharts.ofCornerData {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {choice : ClosedCutChoice S B} {zero : ZeroDomainExit S}
    {P : ClosedStageGeometry choice zero} {slim : SlimCutExitWithCharts P}
    {edge : EdgeCutExitWithCharts P} {final : CircleCutExitWithCharts P}
    (faces : JunctionFaceExitWithCharts P slim edge final)
    (rims : JunctionRimFacts P.A P.cut (P.rows slim edge final))
    (hdesc : ∀ e, CornerDescent faces.facts rims e)
    (hrank : ∀ e, ∃ K : CornerRank faces.facts rims e, Nonempty (CornerDescended K)) :
    JunctionRimExitWithCharts P slim edge final faces :=
  ⟨rims, (exists_cornerCutFacts hdesc hrank).some⟩

theorem closed_strongCertificate_of_corner_data {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (choice : ClosedCutChoice S B) (zero : ZeroDomainExit S)
    (P : ClosedStageGeometry choice zero) (slim : SlimCutExitWithCharts P)
    (edge : EdgeCutExitWithCharts P) (final : CircleCutExitWithCharts P)
    (faces : JunctionFaceExitWithCharts P slim edge final)
    (rims : JunctionRimFacts P.A P.cut (P.rows slim edge final))
    (hdesc : ∀ e, CornerDescent faces.facts rims e)
    (hrank : ∀ e, ∃ K : CornerRank faces.facts rims e, Nonempty (CornerDescended K)) :
    Nonempty (StrongCertificate W (BoundaryTori.empty W)) :=
  closed_strongCertificate_of_exports S B
    ⟨choice, zero, P, slim, edge, final, faces,
      JunctionRimExitWithCharts.ofCornerData faces rims hdesc hrank⟩

end DifferentialGeometry.Geometry.Collapse
