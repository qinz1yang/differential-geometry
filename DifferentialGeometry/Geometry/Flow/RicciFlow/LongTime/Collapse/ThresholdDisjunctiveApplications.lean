import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateDecomposition
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ThresholdDisjunctive
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.OrientedReconstruction

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem components_geometrize_of_late_sequence_tests_of_static_disj
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (static : ∀ A : ℝ → ℝ, (∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
        ∀ (V : CompactCarrier.{u}) [ConnectedSpace V.Carrier]
          (h : SmoothRiemannianMetric V.model V.Carrier),
          staticCollapseHypotheses V h K A w₀ →
            Nonempty (RawGraphPresentation V) ∨
              (V.model.boundary V.Carrier = ∅ ∧
                ∃ G : DifferentialGeometry.Geometry.GeometricStructure V.model V.Carrier,
                  G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean))
    (hregions : hasLateSequenceTests F K) :
    ∃ B : ℝ, ∀ s : RegularSlice F.observation,
      B < s.time → Nonempty s.stage.Carrier →
        ComponentsGeometrize s.stage.toClosedOrientedManifold := by
  classical
  by_contra h
  push Not at h
  have bad : ∀ j : ℕ, ∃ s : RegularSlice F.observation,
      (j : ℝ) < s.time ∧ Nonempty s.stage.Carrier ∧
        ¬ ComponentsGeometrize s.stage.toClosedOrientedManifold := fun j => h (j : ℝ)
  choose slices htimes hnonempty hbad using bad
  obtain ⟨A, hA, tests⟩ := hregions slices htimes hnonempty
  obtain ⟨w₀, hw₀, hwupper, collapse⟩ := static A hA
  obtain ⟨N, hN⟩ := tests w₀ hw₀ hwupper
  apply hbad N
  intro C
  obtain ⟨D, ⟨pieces⟩, area⟩ := hN N le_rfl C
  apply geometrizes_of_hyperbolicOrCollapsed_disj _ ((slices N).componentMetric C)
    D K A w₀ collapse _ pieces
  exact hasExteriorAreaObstructionAfter_iff.mp area.toObstruction

end DifferentialGeometry.RicciFlow.LongTime
