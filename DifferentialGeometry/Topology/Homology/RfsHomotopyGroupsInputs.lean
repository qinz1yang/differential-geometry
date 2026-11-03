module

public import DifferentialGeometry.Topology.Homology.RfsHomotopyGroupsHypothesis
public import DifferentialGeometry.Topology.Homology.SecondHomologyVanishingClosedThreeManifold

@[expose] public section

noncomputable section

universe u

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology (integralSingularHomology noncompactPoincareDualityTwoOne
  noncompactPoincareDualityTwoOne_iff_subsingleton_integralSingularHomology_two_compl_singleton
  subsingleton_integralSingularHomology_two_of_noncompactPoincareDuality_punctured)

open scoped ContDiff

theorem rfsHomotopyGroupsHypothesis_iff_inputs {M : Type u} [TopologicalSpace M] :
    RfsHomotopyGroupsHypothesis M ↔
      Subsingleton (integralSingularHomology 2 M) ∧
        DifferentialGeometry.Topology.IsSphereHomologyGenerator.{u} 2
            DifferentialGeometry.Topology.cubeSphereFundamentalClass ∧
          DifferentialGeometry.Topology.HurewiczLowDegreeHypothesis M :=
  ⟨fun h => ⟨h.subsingleton_homology_two, h.isSphereHomologyGenerator,
      h.hurewiczLowDegree⟩,
    fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem rfsHomotopyGroupsHypothesis_of_inputs {M : Type u} [TopologicalSpace M]
    (hH₂ : Subsingleton (integralSingularHomology 2 M))
    (hgen : DifferentialGeometry.Topology.IsSphereHomologyGenerator.{u} 2
      DifferentialGeometry.Topology.cubeSphereFundamentalClass)
    (hHLD : DifferentialGeometry.Topology.HurewiczLowDegreeHypothesis M) :
    RfsHomotopyGroupsHypothesis M :=
  ⟨hH₂, hgen, hHLD⟩

theorem rfsHomotopyGroupsHypothesis_of_subsingleton_punctured_homology_two {M : Type u}
    [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] (x : M)
    (hH₂ : Subsingleton (integralSingularHomology 2 ({x}ᶜ : Set M)))
    (hgen : DifferentialGeometry.Topology.IsSphereHomologyGenerator.{u} 2
      DifferentialGeometry.Topology.cubeSphereFundamentalClass)
    (hHLD : DifferentialGeometry.Topology.HurewiczLowDegreeHypothesis M) :
    RfsHomotopyGroupsHypothesis M :=
  rfsHomotopyGroupsHypothesis_of_inputs
    (DifferentialGeometry.Topology.subsingleton_integralSingularHomology_two_of_subsingleton_compl_singleton x hH₂)
    hgen hHLD

end DifferentialGeometry.RicciFlow.Surgery.Topology
