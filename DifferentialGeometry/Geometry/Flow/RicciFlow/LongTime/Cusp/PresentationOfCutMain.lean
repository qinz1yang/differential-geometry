module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusDecompositionPresentation

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.Seifert Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

def decompositionPresentation {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M) :
    TorusDecomposition.DecompositionPresentation D :=
  D.decompositionPresentationOfWidth
    (Classical.choose (Classical.choose_spec D.exists_width))
    (Classical.choose_spec (Classical.choose_spec D.exists_width)).1
    (Classical.choose_spec (Classical.choose_spec D.exists_width)).2

theorem exists_lift {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e : C(Z, Y)) (he : _root_.Topology.IsEmbedding e) (f : C(X, Y)) (hf : ∀ x, f x ∈ Set.range e) :
    ∃ ψ : C(X, Z), ∀ x, e (ψ x) = f x := by
  choose ψ hψ using hf
  have hc : Continuous ψ := he.continuous_iff.mpr (by
    have : e ∘ ψ = f := funext hψ
    rw [this]; exact f.continuous)
  exact ⟨⟨ψ, hc⟩, hψ⟩

theorem side_data (L : LateCutFamily F K slices) (j : ℕ)
    (C : ConnectedComponents (slices j).stage.Carrier)
    (s0 : (decompositionPresentation (L.decomposition j C)).presentation.Side) :
    ∃ (j' : Fin (L.decomposition j C).boundary.count) (ν : Torus ≃ₜ Torus), ∀ t,
      (decompositionPresentation (L.decomposition j C)).presentation.cutMap
        ((decompositionPresentation (L.decomposition j C)).presentation.sideCollar s0 (t, halfZero)) =
      (L.decomposition j C).reconstructionAtlas.torusInPrime (L.decomposition j C).reconstruction j' (ν t) := by
  rcases s0 with k | k | k
  · exact ⟨(decompositionPresentation (L.decomposition j C)).seamIndex.symm k, Homeomorph.refl _, fun t =>
      (decompositionPresentation (L.decomposition j C)).cutMap_leftCollar_zero k t⟩
  · refine ⟨(decompositionPresentation (L.decomposition j C)).seamIndex.symm k,
      ((L.decomposition j C).boundary.matching ((decompositionPresentation (L.decomposition j C)).seamIndex.symm k)).symm.toHomeomorph, fun t => ?_⟩
    rw [show (decompositionPresentation (L.decomposition j C)).presentation.sideCollar (.inr (.inl k)) (t, halfZero) =
      (decompositionPresentation (L.decomposition j C)).presentation.pairing.rightCollar k (t, halfZero) from rfl,
      (decompositionPresentation (L.decomposition j C)).cutMap_rightCollar_zero k t,
      (L.decomposition j C).reconstructionAtlas.torusInPrime_eq_comp_matching]
    simp
  · exact (Fin.cast (decompositionPresentation (L.decomposition j C)).presentation.externalCount_eq_zero k).elim0

end DifferentialGeometry.RicciFlow.LongTime
