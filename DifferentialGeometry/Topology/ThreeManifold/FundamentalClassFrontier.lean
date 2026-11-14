module

public import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassRealization
public import DifferentialGeometry.Topology.Manifold.PuncturedConnected

@[expose] public section

noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

def noncompactThreeManifoldTopHomologyVanishing : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace X] [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ X]
    [ConnectedSpace X] [NoncompactSpace X], Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology X 3)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M] [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M]

omit [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M] in
theorem not_isOpen_singleton_of_chartedSpace (x : M) : ¬ IsOpen ({x} : Set M) :=
  ChartedSpace.not_isOpen_singleton (E := DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) x

omit [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M] in
theorem not_isCompact_compl_singleton [T2Space M] (x : M) : ¬ IsCompact ({x}ᶜ : Set M) :=
  fun hK => not_isOpen_singleton_of_chartedSpace x (isClosed_compl_iff.mp hK.isClosed)

omit [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M] in
theorem noncompactSpace_compl_singleton [T2Space M] (x : M) :
    NoncompactSpace ({x}ᶜ : Set M) := by
  refine ⟨fun hc => ?_⟩
  have hrange : Subtype.val '' (univ : Set ↥({x}ᶜ : Set M)) = ({x}ᶜ : Set M) := by
    ext y
    constructor
    · rintro ⟨z, -, rfl⟩
      exact z.property
    · intro hy
      exact ⟨⟨y, hy⟩, trivial, rfl⟩
  have hK : IsCompact ({x}ᶜ : Set M) := by
    rw [← hrange]
    exact hc.image continuous_subtype_val
  exact not_isCompact_compl_singleton x hK

omit [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M] in
theorem connectedSpace_compl_singleton [ConnectedSpace M] (x : M) :
    ConnectedSpace ({x}ᶜ : Set M) := by
  have hdim : 1 < Module.rank ℝ DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace := by
    rw [← Module.finrank_eq_rank (R := ℝ) (M := DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace)]
    norm_num
  exact isConnected_iff_connectedSpace.mp
    (ChartedSpace.isPathConnected_compl_singleton (E := DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) hdim x).isConnected

theorem subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
    [ConnectedSpace M] [T2Space M] (h : noncompactThreeManifoldTopHomologyVanishing.{u})
    (x : M) : Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology ({x}ᶜ : Set M) 3) := by
  let U : TopologicalSpace.Opens M := ⟨({x}ᶜ : Set M), isClosed_singleton.isOpen_compl⟩
  have hconn : ConnectedSpace U := connectedSpace_compl_singleton (M := M) x
  have hnonc : NoncompactSpace U := noncompactSpace_compl_singleton (M := M) x
  exact h U

theorem exists_unique_fundamentalClass_of_surjective_and_injective
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M)
    [ConnectedSpace M] (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (hsurj : Function.Surjective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x₀}ᶜ) 3))
    (hinj : Function.Injective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x₀}ᶜ) 3)) :
    ∃! z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  exists_unique_fundamentalClass_of_local_realization o hprop x₀
    (hsurj (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x₀)) hinj

theorem exists_unique_fundamentalClass_of_noncompactThreeManifoldTopHomologyVanishing
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) [ConnectedSpace M] [T2Space M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (hsurj : Function.Surjective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x₀}ᶜ) 3))
    (h : noncompactThreeManifoldTopHomologyVanishing.{u}) :
    ∃! z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  exists_unique_fundamentalClass_of_surjective_and_injective o hprop x₀ hsurj
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_compl_singleton_injective_of_subsingleton x₀
      (subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
        h x₀))

theorem exists_fundamentalClass_generator_of_surjective_and_injective
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) [ConnectedSpace M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (hlocal : Function.Bijective (fun z : ℤ => z • DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x₀))
    (hsurj : Function.Surjective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x₀}ᶜ) 3))
    (hinj : Function.Injective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x₀}ᶜ) 3)) :
    ∃ z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3,
      (∀ y : M, DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o y) ∧
        Function.Bijective (fun k : ℤ => k • z) := by
  obtain ⟨z, hz, -⟩ :=
    exists_unique_fundamentalClass_of_surjective_and_injective o hprop x₀ hsurj hinj
  refine ⟨z, hz, ?_, ?_⟩
  · intro a b hab
    refine hlocal.injective ?_
    have h := congrArg (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x₀}ᶜ) 3) hab
    simpa only [map_zsmul, hz x₀] using h
  · intro w
    obtain ⟨k, hk⟩ := hlocal.surjective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x₀}ᶜ) 3 w)
    exact ⟨k, hinj (by rw [map_zsmul, hz x₀]; exact hk)⟩

theorem exists_fundamentalClass_generator_of_noncompactThreeManifoldTopHomologyVanishing
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) [ConnectedSpace M] [T2Space M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (hlocal : Function.Bijective (fun z : ℤ => z • DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x₀))
    (hsurj : Function.Surjective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x₀}ᶜ) 3))
    (h : noncompactThreeManifoldTopHomologyVanishing.{u}) :
    ∃ z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3,
      (∀ y : M, DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o y) ∧
        Function.Bijective (fun k : ℤ => k • z) :=
  exists_fundamentalClass_generator_of_surjective_and_injective o hprop x₀ hlocal hsurj
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_compl_singleton_injective_of_subsingleton x₀
      (subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
        h x₀))

end DifferentialGeometry.Topology.ThreeManifold
