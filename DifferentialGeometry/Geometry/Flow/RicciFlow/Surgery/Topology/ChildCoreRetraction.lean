module

public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.TubeSystemDeformationRetract
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutCapTransitionSkeleton
public import DifferentialGeometry.Topology.Connected.LocallyPathConnected
public import DifferentialGeometry.Topology.VanKampen.HomotopyRetract

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology Manifold
open scoped Manifold ContDiff ContinuousMap unitInterval

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

private def productNeckTubeSystem : TubeSystem TubeDomain where
  Index := PUnit
  finiteIndex := inferInstance
  tube := fun _ => ContinuousMap.id TubeDomain
  embedding := fun _ => Topology.IsEmbedding.id
  disjoint := fun a b hab => (hab (Subsingleton.elim a b)).elim

private theorem mem_puncturedCore_productNeckTubeSystem (z : TubeDomain) :
    z ∈ productNeckTubeSystem.puncturedCore ↔ z.2.1 ≠ 0 := by
  rw [TubeSystem.mem_puncturedCore_iff]
  constructor
  · intro h h0
    exact h PUnit.unit ⟨z, h0, rfl⟩
  · intro h a
    rintro ⟨w, hw, hwz⟩
    have hwz' : w = z := hwz
    exact h (hwz' ▸ hw)

private theorem not_pathConnectedSpace_productNeckTubeSystem :
    ¬ PathConnectedSpace ↥productNeckTubeSystem.puncturedCore := by
  intro h
  let x₀ : Sphere 2 := ⟨EuclideanSpace.single 0 1, by simp [Sphere, PiLp.norm_single]⟩
  let zpos : ↥productNeckTubeSystem.puncturedCore :=
    ⟨(x₀, ⟨1, by norm_num, by norm_num⟩), by
      rw [mem_puncturedCore_productNeckTubeSystem]
      norm_num⟩
  let zneg : ↥productNeckTubeSystem.puncturedCore :=
    ⟨(x₀, ⟨-1, by norm_num, by norm_num⟩), by
      rw [mem_puncturedCore_productNeckTubeSystem]
      norm_num⟩
  have hzpos : ((zpos : TubeDomain).2.1 : ℝ) = 1 := rfl
  have hzneg : ((zneg : TubeDomain).2.1 : ℝ) = -1 := rfl
  have hcoord : Continuous fun z : ↥productNeckTubeSystem.puncturedCore =>
      ((z : TubeDomain).2.1 : ℝ) :=
    (continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val
  have hs : IsOpen {z : ↥productNeckTubeSystem.puncturedCore | 0 < (z : TubeDomain).2.1} :=
    isOpen_lt continuous_const hcoord
  have ht : IsOpen {z : ↥productNeckTubeSystem.puncturedCore | (z : TubeDomain).2.1 < 0} :=
    isOpen_lt hcoord continuous_const
  have hdisj : Disjoint {z : ↥productNeckTubeSystem.puncturedCore |
        0 < (z : TubeDomain).2.1}
      {z : ↥productNeckTubeSystem.puncturedCore | (z : TubeDomain).2.1 < 0} :=
    Set.disjoint_left.mpr fun z h1 h2 => by
      simp only [Set.mem_ofPred_eq] at h1 h2
      linarith
  have hcover : (univ : Set ↥productNeckTubeSystem.puncturedCore) ⊆
      {z : ↥productNeckTubeSystem.puncturedCore | 0 < (z : TubeDomain).2.1} ∪
        {z : ↥productNeckTubeSystem.puncturedCore | (z : TubeDomain).2.1 < 0} := by
    intro z _
    have hz : (z : TubeDomain).2.1 ≠ 0 :=
      (mem_puncturedCore_productNeckTubeSystem z.1).mp z.2
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · exact Or.inr hlt
    · exact Or.inl hgt
  have hne : (univ ∩ {z : ↥productNeckTubeSystem.puncturedCore |
      0 < (z : TubeDomain).2.1}).Nonempty :=
    ⟨zpos, mem_univ zpos, by
      change (0 : ℝ) < ((zpos : TubeDomain).2.1)
      rw [hzpos]
      norm_num⟩
  have hsub := isPreconnected_univ.subset_left_of_subset_union hs ht hdisj hcover hne
  have hbad := hsub (mem_univ zneg)
  simp only [Set.mem_ofPred_eq] at hbad
  rw [hzneg] at hbad
  norm_num at hbad

theorem exists_tubeSystem_nonemptyIndex_not_simplyConnectedSpace_puncturedCore :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : TubeSystem M),
      Nonempty T.Index ∧ ¬ SimplyConnectedSpace ↥T.puncturedCore :=
  ⟨TubeDomain, inferInstance, productNeckTubeSystem, ⟨⟨PUnit.unit⟩,
    fun _ => not_pathConnectedSpace_productNeckTubeSystem inferInstance⟩⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
