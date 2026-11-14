module

public import DifferentialGeometry.Topology.ThreeManifold.LocalClassRealizationLocality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Bundle Manifold Set
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
    [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M]

def localClassTransport (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U,
    ∃ e : M ≃ₘ⟮DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel, DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel⟯ M, e x = y ∧
      (⟨e, e.continuous⟩ : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      DifferentialGeometry.RicciFlow.Surgery.Topology.relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ) ({e x}ᶜ)
        (fun _ hp hp' => hp (e.injective hp')) (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x) =
          DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o (e x)

theorem localClassRealizationLocallyConstant_of_localClassTransport
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (h : localClassTransport o) :
    localClassRealizationLocallyConstant o := by
  intro z x
  obtain ⟨U, hU, hxU, hloc⟩ := h x
  refine ⟨U, hU, hxU, ?_⟩
  intro y hy
  obtain ⟨e, hex, hhom, hcrux⟩ := hloc y hy
  subst hex
  have hmapsTo : Set.MapsTo (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ : Set M) ({e x}ᶜ : Set M) :=
    fun p hp hp' => hp (e.injective hp')
  have hmapsTo' : Set.MapsTo e.symm ({e x}ᶜ : Set M) ({x}ᶜ : Set M) :=
    fun p hp hp' => hp (by
      have h1 : e.symm p = x := hp'
      calc p = e (e.symm p) := (e.apply_symm_apply p).symm
        _ = e x := by rw [h1])
  have hinj : Function.Injective
      (DifferentialGeometry.RicciFlow.Surgery.Topology.relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ) ({e x}ᶜ) hmapsTo).hom :=
    DifferentialGeometry.Topology.injective_integralRelativeHomologyMap_of_homeomorph 3
      e.toHomeomorph hmapsTo hmapsTo'
  have hA : (DifferentialGeometry.RicciFlow.Surgery.Topology.relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ) ({e x}ᶜ) hmapsTo)
      (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z) = DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({e x}ᶜ) 3 z := by
    have hnat := DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_naturality 3 (⟨e, e.continuous⟩ : C(M, M))
      ({x}ᶜ) ({e x}ᶜ) hmapsTo
    have happ := congrArg
      (fun k : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3 ⟶ DifferentialGeometry.RicciFlow.Surgery.Topology.LocalIntegralHomology M (e x) 3 => k z) hnat
    simp only [ModuleCat.comp_apply] at happ
    rw [happ, integralHomologyMap_self_eq_of_homotopic_id (⟨e, e.continuous⟩ : C(M, M)) hhom z]
  have hlc : (DifferentialGeometry.RicciFlow.Surgery.Topology.relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ) ({e x}ᶜ) hmapsTo)
      (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x) = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o (e x) := hcrux
  constructor
  · intro hyz
    exact hinj (by rw [hA, hlc]; exact hyz)
  · intro hxz
    rw [← hA, hxz, hlc]

theorem localClassTransport_of_localOrientationPreservingSelfDiffeomorphismTransitive
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M)
    (h : localOrientationPreservingSelfDiffeomorphismTransitive o) :
    localClassTransport o := by
  intro x
  obtain ⟨U, hU, hxU, hloc⟩ := h x
  exact ⟨U, hU, hxU, fun y hy => by
    obtain ⟨e, hex, heo, hhom⟩ := hloc y hy
    exact ⟨e, hex, hhom, DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass_natural_diffeomorph o o e heo x⟩⟩

def realizationSet (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3) : Set M :=
  fun x => DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x

theorem localClassRealizationLocallyConstant_iff_forall_isClopen
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) :
    localClassRealizationLocallyConstant o ↔
      ∀ z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, IsClopen (realizationSet o z) := by
  classical
  constructor
  · intro h z
    have hf : IsLocallyConstant (fun x => realizationSet o z x) :=
      (IsLocallyConstant.iff_exists_open (fun x => realizationSet o z x)).2 fun x => by
        obtain ⟨U, hU, hxU, hconst⟩ := h z x
        exact ⟨U, hU, hxU, fun y hy => propext (hconst y hy)⟩
    have hset : realizationSet o z = {x | realizationSet o z x = True} := by
      ext x
      change realizationSet o z x ↔ realizationSet o z x = True
      exact ⟨fun h => eq_true_intro h, fun h => by rw [h]; exact trivial⟩
    rw [hset]
    exact hf.isClopen_fiber True
  · intro h z x
    have hf : IsLocallyConstant (fun x => realizationSet o z x) := by
      rw [IsLocallyConstant.iff_isOpen_fiber]
      intro y
      change IsOpen {x | realizationSet o z x = y}
      by_cases hy : y
      · have hy' : y = True := propext ⟨fun _ => trivial, fun _ => hy⟩
        have hset : {x | realizationSet o z x = y} = realizationSet o z := by
          ext x
          change realizationSet o z x = y ↔ realizationSet o z x
          rw [hy']
          exact ⟨fun h => by rw [h]; exact trivial, fun h => eq_true_intro h⟩
        rw [hset]
        exact (h z).isOpen
      · have hy' : y = False := propext ⟨fun h => absurd h hy, fun h => False.elim h⟩
        have hset : {x | realizationSet o z x = y} = (realizationSet o z)ᶜ := by
          ext x
          change realizationSet o z x = y ↔ ¬ realizationSet o z x
          rw [hy']
          exact ⟨fun h hx => by rw [h] at hx; exact hx, fun hx => eq_false_intro hx⟩
        rw [hset]
        exact (h z).isClosed.isOpen_compl
    obtain ⟨U, hU, hxU, hconst⟩ :=
      (IsLocallyConstant.iff_exists_open (fun x => realizationSet o z x)).1 hf x
    exact ⟨U, hU, hxU, fun y hy => Iff.of_eq (hconst y hy)⟩

end DifferentialGeometry.Topology.ThreeManifold

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``DifferentialGeometry.Topology.ThreeManifold.localClassRealizationLocallyConstant_of_localClassTransport,
      ``DifferentialGeometry.Topology.ThreeManifold.localClassTransport_of_localOrientationPreservingSelfDiffeomorphismTransitive,
      ``DifferentialGeometry.Topology.ThreeManifold.localClassRealizationLocallyConstant_iff_forall_isClopen] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => allowed.contains a) do
      throwError "unexpected axioms for {n}: {axs}"
