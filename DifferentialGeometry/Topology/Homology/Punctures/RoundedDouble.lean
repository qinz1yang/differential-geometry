module

public import DifferentialGeometry.Topology.Double.Rounded.RoundedDouble
public import DifferentialGeometry.Topology.Homology.Punctures.PuncturedFilling
public import DifferentialGeometry.Topology.Manifold.GeneralPosition.ChartDiskComplement

public section

namespace DifferentialGeometry.Topology.Homology.Punctures

open Set
open scoped ContinuousMap

universe u

variable {X : Type u} [TopologicalSpace X]

theorem simplyConnectedSpace_filling (g : X → ℝ) [SimplyConnectedSpace (Double.Rounded.base g)] :
    SimplyConnectedSpace (Double.Rounded.filling g) :=
  (Double.Rounded.homotopyEquivBase g).simplyConnectedSpace

theorem acyclic_filling (R : ModuleCat.{u} ℤ) (g : X → ℝ)
    (h : Punctures.acyclic R (TopCat.of (Double.Rounded.base g))) :
    Punctures.acyclic R (TopCat.of (Double.Rounded.filling g)) :=
  Punctures.acyclic.of_homotopyEquiv R (Double.Rounded.homotopyEquivBase g) h

theorem punctured_filling_hcobordism_input [T2Space X] {d : ℕ} (hd : 3 ≤ d)
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) (X × ℝ)]
    (g : X → ℝ) [SimplyConnectedSpace (Double.Rounded.base g)]
    (hacyclic : Punctures.acyclic Homology.integerCoefficients.{u} (TopCat.of (Double.Rounded.base g)))
    {e : Disk d → X × ℝ} (he : isChartDisk e) (hD : range e ⊆ Double.Rounded.filling g) :
    SimplyConnectedSpace (Double.Rounded.filling g \ e '' diskInterior d : Set (X × ℝ)) ∧
      relHomologyVanishes (Double.Rounded.filling g \ e '' diskInterior d : Set (X × ℝ))
        (Subtype.val ⁻¹' (e '' diskSphere d)) := by
  have hB : IsSimplyConnected (Double.Rounded.filling g) := simplyConnectedSpace_filling g
  exact ⟨isSimplyConnected_sdiff_chartDisk hd he hD hB,
    Punctures.relHomologyVanishes_puncturedFilling he hD
      (acyclic_filling Homology.integerCoefficients g hacyclic)⟩

end DifferentialGeometry.Topology.Homology.Punctures
