module

public import DifferentialGeometry.Topology.ThreeManifold.Homology
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Bundle Manifold Set
open scoped Simplicial Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
    [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M]

def existsFundamentalClassAt (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M) : Prop :=
  ∃ z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x

def localClassRealizationLocallyConstant (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) : Prop :=
  ∀ (z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3) (x : M), ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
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
    (h : ∃ z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x) (x : M) :
    existsFundamentalClassAt o x :=
  ⟨h.choose, h.choose_spec x⟩

theorem finite_realization_of_forall (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M)
    (h : ∃ z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x) (F : Finset M) :
    ∃ z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x ∈ F,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  ⟨h.choose, fun x _ => h.choose_spec x⟩

variable [ConnectedSpace M]

theorem exists_fundamentalClass_of_local_realization_at (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M)
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M) (h : existsFundamentalClassAt o x₀) :
    ∃ z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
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
    ∃ z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  exists_fundamentalClass_of_local_realization_at o hprop x₀ (h x₀)

theorem exists_fundamentalClass_of_finite_realization (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M)
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (h : ∀ F : Finset M, ∃ z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x ∈ F,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x) :
    ∃ z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x := by
  obtain ⟨z, hz⟩ := h {x₀}
  exact exists_fundamentalClass_of_local_realization_at o hprop x₀
    ⟨z, hz x₀ (Finset.mem_singleton_self x₀)⟩

theorem finite_realization_iff_existsFundamentalClassAt (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M)
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M) :
    (∀ F : Finset M, ∃ z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x ∈ F,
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
    ∃! z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  exists_unique_fundamentalClass_of_exists o
    (exists_fundamentalClass_of_local_realization_at o hprop x₀ h) ⟨x₀, hinj⟩

omit [ConnectedSpace M] in
theorem exists_unique_fundamentalClass_of_exists_of_subsingleton
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M)
    (h : ∃ z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ y : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o y)
    (hsub : Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology ({x}ᶜ : Set M) 3)) :
    ∃! z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ y : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o y :=
  exists_unique_fundamentalClass_of_exists o h
    ⟨x, DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_compl_singleton_injective_of_subsingleton x hsub⟩

omit [ConnectedSpace M] in
theorem fundamentalClass_generator_of_subsingleton [T2Space M] [CompactSpace M]
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M)
    (hlocal : Function.Bijective (fun z : ℤ => z • DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x))
    (hsub : Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology ({x}ᶜ : Set M) 3)) :
    Function.Bijective (fun z : ℤ => z • fundamentalClass o) :=
  fundamentalClass_generator_of o x hlocal
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_compl_singleton_injective_of_subsingleton x hsub)

end DifferentialGeometry.Topology.ThreeManifold
