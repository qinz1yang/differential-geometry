import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainRowsOfExportsU74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39StageCornerRank74

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

def EDP06CircleAgreementU74.ofCornerData {K : ℕ}
    {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {B : ClosedBases74 S}
    {choice : ClosedCutChoice74 S B} {zero : ZSP02SmoothExit74 S}
    {P : ClosedStageGeometryU74 choice zero} {slim : ZSP04SmoothExitU74 P}
    {edge : EDP04WholeDiskExitU74 P} {final : FDC03ActualRemainderU74 P}
    (faces : EDP05HorizontalExitU74 P slim edge final)
    (rims : JunctionRimFacts74 P.A P.cut (P.rows slim edge final))
    (hdesc : ∀ e, CornerDescent74 faces.facts rims e)
    (hrank : ∀ e, ∃ K : CornerRank74 faces.facts rims e, Nonempty (CornerDescended74 K)) :
    EDP06CircleAgreementU74 P slim edge final faces :=
  ⟨rims, (exists_cornerCutFacts_JN74 hdesc hrank).some⟩

theorem closed_strongCertificate_of_corner_data74 {K : ℕ}
    {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
    (choice : ClosedCutChoice74 S B) (zero : ZSP02SmoothExit74 S)
    (P : ClosedStageGeometryU74 choice zero) (slim : ZSP04SmoothExitU74 P)
    (edge : EDP04WholeDiskExitU74 P) (final : FDC03ActualRemainderU74 P)
    (faces : EDP05HorizontalExitU74 P slim edge final)
    (rims : JunctionRimFacts74 P.A P.cut (P.rows slim edge final))
    (hdesc : ∀ e, CornerDescent74 faces.facts rims e)
    (hrank : ∀ e, ∃ K : CornerRank74 faces.facts rims e, Nonempty (CornerDescended74 K)) :
    Nonempty (StrongCertificate W (BoundaryTori.empty W)) :=
  closed_strongCertificate_of_exportsU74 S B
    ⟨choice, zero, P, slim, edge, final, faces,
      EDP06CircleAgreementU74.ofCornerData faces rims hdesc hrank⟩

end DifferentialGeometry.Geometry.Collapse
