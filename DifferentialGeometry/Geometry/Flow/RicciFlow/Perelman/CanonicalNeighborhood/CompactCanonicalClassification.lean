module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactCanonicalCover
public import DifferentialGeometry.Geometry.Curvature.Metric.PoincareStandardGeometricFrontier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCurvatureBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckLocalTransport
public import DifferentialGeometry.Geometry.Neck.CompactCapClassification
public import DifferentialGeometry.Geometry.Neck.CompactClassification
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import DifferentialGeometry.Topology.ThreeManifold.SphereTwoTimesCircleLift
public import DifferentialGeometry.Topology.ThreeManifold.CircleFactorTopology

public section

noncomputable section

open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis.TimeInterval (RealTimeInterval)
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

theorem exists_compact_canonical_poincareStandard_tolerance :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ (M : ConnectedClosedOrientedManifold.{u} 3) {D : RealTimeInterval}
        (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeManifold.CapCore.ThreeSpaceModel) (M := M.Carrier)) (C1 C2 t : ℝ)
        (W : ∀ x : M.Carrier, CanonicalWitness S D eps C1 C2 x t),
        (∀ x, (W x).capTubeHasNeckChart eps) → isPoincareStandard M.Carrier := by
  obtain ⟨eta, heta, hclass⟩ := Geometry.Neck.exists_compact_spatial_poincareStandard_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M D S C1 C2 t W hchart
  apply hclass eps heps M (S.metric t)
  intro x hx
  rcases (W x).spatial_cap_or_whole_of_not_spatial_neck (hchart x) hx with hp | hr | hc
  · exact Or.inl hp
  · obtain ⟨z, hr⟩ := hr
    exact Or.inr (Or.inl (admitsConstantPositiveSectionalCurvature_of_roundComponent M hr.some))
  · exact Or.inr (Or.inr hc)

theorem exists_compact_component_canonical_poincareStandard_tolerance :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ (M : ClosedOrientedManifold.{u} 3) {D : RealTimeInterval}
        (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeManifold.CapCore.ThreeSpaceModel) (M := M.Carrier))
        (c : ConnectedComponents M.Carrier) (C1 C2 t : ℝ)
        (W : ∀ x : (M.component c).Carrier, CanonicalWitness S D eps C1 C2 x.val t),
        (∀ x, (W x).capTubeHasNeckChart eps) →
          isPoincareStandard (M.component c).Carrier := by
  obtain ⟨eta, heta, hclass⟩ := Geometry.Neck.exists_compact_spatial_poincareStandard_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M D S c C1 C2 t W hchart
  let U := M.componentOpen c
  apply hclass eps heps (M.component c) ((S.metric t).restrictOpen U)
  intro x hx
  let xU : U := ⟨x.val, x.property⟩
  let _ : CompactSpace U := (M.component c).compact
  let _ : SigmaCompactSpace U := inferInstance
  have hU : (U : Set M.Carrier) = connectedComponent (xU : M.Carrier) := by
    change M.componentSet c = connectedComponent (xU : M.Carrier)
    rw [← xU.property, ClosedOrientedManifold.componentSet_mk]
  rcases (W x).spatial_cap_or_whole_on_connectedComponent_of_not_spatial_neck
      U xU hU (hchart x) hx with hp | hr | hc
  · exact Or.inl hp
  · obtain ⟨z, hr⟩ := hr
    exact Or.inr (Or.inl
      (admitsConstantPositiveSectionalCurvature_of_roundComponent (M.component c) hr.some))
  · exact Or.inr (Or.inr hc)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Curvature

universe u

theorem exists_cap_or_positive_or_round_canonicalWitness_tolerance_of_simply_connected :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
        {D : RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (C1 C2 t : ℝ)
        (W : ∀ x : M, CanonicalWitness S D eps C1 C2 x t),
        ∃ x : M,
          (∃ cap : LocalCap S D eps x t (W x).domain.carrier,
            ∃ depth : ∀ z ∈ cap.tube,
              10000 / Real.sqrt (S.scalar t x) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x z,
              (W x).alternative = CanonicalAlternative.cap cap depth) ∨
          (∃ whole : (W x).domain.carrier = connectedComponent x,
            ∃ data : Geometry.Neck.PositiveComponent (W x).domain.carrier,
              ∃ sec : SecLower (S.metric t) (C2⁻¹ * S.scalar t x) (W x).domain.carrier,
                (W x).alternative = CanonicalAlternative.positive whole data sec) ∨
          ∃ whole : (W x).domain.carrier = connectedComponent x,
            ∃ data : RoundComponent S eps x t (W x).domain.carrier,
              (W x).alternative = CanonicalAlternative.round whole data := by
  obtain ⟨eta, heta, hall⟩ := Geometry.Neck.exists_spatial_neck_sphereTwoTimesCircle_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ _ _ D S C1 C2 t W
  have hnot : ¬ ∀ x : M, Nonempty (Geometry.Neck.SpatialNeck (S.metric t) eps x) := by
    intro hnecks
    obtain ⟨o⟩ :=
      DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_of_simply_connected
      (E := ThreeSpace) (M := M) (n := 3) (by simp [ThreeSpace])
    let orientation := DifferentialGeometry.Topology.Manifold.smoothOrientationOfManifoldOrientation
      ThreeManifold.CapCore.ThreeSpaceModel (by simpa using o)
    obtain ⟨F⟩ := hall eps heps M (S.metric t) orientation hnecks
    exact DifferentialGeometry.Topology.not_simplyConnectedSpace_sphereTwoTimesCircle
      (F.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance)
  push Not at hnot
  obtain ⟨x, hx⟩ := hnot
  refine ⟨x, ?_⟩
  cases htag : (W x).alternative with
  | neck data => exact (hx.false data.strong.toSpatialNeck).elim
  | cap data deep => exact Or.inl ⟨data, deep, rfl⟩
  | positive whole data sec => exact Or.inr (Or.inl ⟨whole, data, sec, rfl⟩)
  | round whole data => exact Or.inr (Or.inr ⟨whole, data, rfl⟩)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
