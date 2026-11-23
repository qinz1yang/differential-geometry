module

public import DifferentialGeometry.Topology.Manifold.PuncturedConnected
public import DifferentialGeometry.Topology.ThreeManifold.Homology
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Bundle Manifold Set
open scoped Simplicial Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
    [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M]

def existsFundamentalClassAt (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M) : Prop :=
  ∃ z : Topology.IntegralHomology M 3, DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x

def localClassRealizationLocallyConstant (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) : Prop :=
  ∀ (z : Topology.IntegralHomology M 3) (x : M), ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U, (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o y ↔
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x)

theorem existsFundamentalClassAt_iff_mem_range (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M) :
    existsFundamentalClassAt o x ↔
      DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x ∈ Set.range (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3) :=
  Iff.rfl

theorem exists_fundamentalClassAt_iff_surjective (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M)
    (hgen : Function.Surjective (fun z : ℤ => z • DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x)) :
    existsFundamentalClassAt o x ↔ Function.Surjective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3) := by
  constructor
  · rintro ⟨z, hz⟩ w
    obtain ⟨m, hm⟩ := hgen w
    exact ⟨m • z, by rw [map_zsmul, hz]; exact hm⟩
  · intro h
    exact h (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x)

theorem existsFundamentalClassAt_of_forall (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M)
    (h : ∃ z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x) (x : M) :
    existsFundamentalClassAt o x :=
  ⟨h.choose, h.choose_spec x⟩

theorem finite_realization_of_forall (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M)
    (h : ∃ z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x) (F : Finset M) :
    ∃ z : Topology.IntegralHomology M 3, ∀ x ∈ F,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  ⟨h.choose, fun x _ => h.choose_spec x⟩

variable [ConnectedSpace M]

theorem exists_fundamentalClass_of_local_realization_at (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M)
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M) (h : existsFundamentalClassAt o x₀) :
    ∃ z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x := by
  obtain ⟨z, hz⟩ := h
  let P : M → Prop := fun x => DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x
  have hP : IsLocallyConstant P := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨U, hU, hxU, hconst⟩ := hprop z x
    exact ⟨U, hU, hxU, fun y hy => propext (hconst y hy)⟩
  refine ⟨z, fun x => ?_⟩
  change P x
  rw [hP.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ x₀)]
  exact hz

theorem exists_fundamentalClass_of_local_realization (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M)
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (h : ∀ x : M, existsFundamentalClassAt o x) :
    ∃ z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  exists_fundamentalClass_of_local_realization_at o hprop x₀ (h x₀)

theorem exists_fundamentalClass_of_finite_realization (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M)
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (h : ∀ F : Finset M, ∃ z : Topology.IntegralHomology M 3, ∀ x ∈ F,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x) :
    ∃ z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x := by
  obtain ⟨z, hz⟩ := h {x₀}
  exact exists_fundamentalClass_of_local_realization_at o hprop x₀
    ⟨z, hz x₀ (Finset.mem_singleton_self x₀)⟩

theorem finite_realization_iff_existsFundamentalClassAt (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M)
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M) :
    (∀ F : Finset M, ∃ z : Topology.IntegralHomology M 3, ∀ x ∈ F,
        DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x) ↔
      existsFundamentalClassAt o x₀ := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := h {x₀}
    exact ⟨z, hz x₀ (Finset.mem_singleton_self x₀)⟩
  · intro h
    exact finite_realization_of_forall o
      (exists_fundamentalClass_of_local_realization_at o hprop x₀ h)

theorem exists_unique_fundamentalClass_of_local_realization (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M)
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M) (h : existsFundamentalClassAt o x₀)
    (hinj : Function.Injective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x₀}ᶜ) 3)) :
    ∃! z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  exists_unique_fundamentalClass_of_exists o
    (exists_fundamentalClass_of_local_realization_at o hprop x₀ h) ⟨x₀, hinj⟩

omit [ConnectedSpace M] in
theorem exists_unique_fundamentalClass_of_exists_of_subsingleton
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M)
    (h : ∃ z : Topology.IntegralHomology M 3, ∀ y : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o y)
    (hsub : Subsingleton (Topology.IntegralHomology ({x}ᶜ : Set M) 3)) :
    ∃! z : Topology.IntegralHomology M 3, ∀ y : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o y :=
  exists_unique_fundamentalClass_of_exists o h
    ⟨x, DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_compl_singleton_injective_of_subsingleton x hsub⟩

omit [ConnectedSpace M] in
theorem fundamentalClass_generator_of_subsingleton [T2Space M] [CompactSpace M]
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M)
    (hlocal : Function.Bijective (fun z : ℤ => z • DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x))
    (hsub : Subsingleton (Topology.IntegralHomology ({x}ᶜ : Set M) 3)) :
    Function.Bijective (fun z : ℤ => z • fundamentalClass o) :=
  fundamentalClass_generator_of o x hlocal
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_compl_singleton_injective_of_subsingleton x hsub)

end DifferentialGeometry.Topology.ThreeManifold

end

end

noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

def noncompactThreeManifoldTopHomologyVanishing : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace X] [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ X]
    [ConnectedSpace X] [NoncompactSpace X], Subsingleton (Topology.IntegralHomology X 3)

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
    (x : M) : Subsingleton (Topology.IntegralHomology ({x}ᶜ : Set M) 3) := by
  let U : TopologicalSpace.Opens M := ⟨({x}ᶜ : Set M), isClosed_singleton.isOpen_compl⟩
  have hconn : ConnectedSpace U := connectedSpace_compl_singleton (M := M) x
  have hnonc : NoncompactSpace U := noncompactSpace_compl_singleton (M := M) x
  exact h U

theorem exists_unique_fundamentalClass_of_surjective_and_injective
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M)
    [ConnectedSpace M] (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (hsurj : Function.Surjective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x₀}ᶜ) 3))
    (hinj : Function.Injective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x₀}ᶜ) 3)) :
    ∃! z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  exists_unique_fundamentalClass_of_local_realization o hprop x₀
    (hsurj (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x₀)) hinj

theorem exists_unique_fundamentalClass_of_noncompactThreeManifoldTopHomologyVanishing
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) [ConnectedSpace M] [T2Space M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (hsurj : Function.Surjective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x₀}ᶜ) 3))
    (h : noncompactThreeManifoldTopHomologyVanishing.{u}) :
    ∃! z : Topology.IntegralHomology M 3, ∀ x : M,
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
    ∃ z : Topology.IntegralHomology M 3,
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
    ∃ z : Topology.IntegralHomology M 3,
      (∀ y : M, DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o y) ∧
        Function.Bijective (fun k : ℤ => k • z) :=
  exists_fundamentalClass_generator_of_surjective_and_injective o hprop x₀ hlocal hsurj
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_compl_singleton_injective_of_subsingleton x₀
      (subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
        h x₀))

end DifferentialGeometry.Topology.ThreeManifold
