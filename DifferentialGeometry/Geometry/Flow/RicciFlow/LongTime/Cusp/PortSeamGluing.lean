module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.PortSelection
public import DifferentialGeometry.Topology.FundamentalGroup.StageTransportBasic
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MultiSeamInjective

public section

set_option autoImplicit false
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

theorem injective_seam_reparam {M : ConnectedClosedOrientedManifold.{u} 3}
    (G : TorusPresentation (Geometrization.carrier M)) (k : Fin G.pairing.count) (e : Torus ≃ₜ Torus)
    (f : C(Torus, M.Carrier)) (hf : ∀ x, f x = G.seamTorus k (e x))
    (hk : ∀ t, Function.Injective (FundamentalGroup.map (G.seamTorus k) t)) (y : Torus) :
    Function.Injective (FundamentalGroup.map f y) := by
  have hfe : f = (G.seamTorus k).comp (e : C(Torus, Torus)) := ContinuousMap.ext hf
  subst hfe
  rw [DifferentialGeometry.Topology.fundamentalGroup_map_comp, MonoidHom.coe_comp]
  exact (hk _).comp (fundamentalGroup_map_homeomorph_injective e y)

theorem hglue_of_presentation
    (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (C : ConnectedComponents (slices j).stage.Carrier)
    (G : TorusPresentation (Geometrization.carrier ((slices j).stage.toClosedOrientedManifold.component C)))
    (hseam : ∀ s : Fin (L.decomposition j C).boundary.count, ∃ (k : Fin G.pairing.count)
      (e : Torus ≃ₜ Torus), ∀ x, (L.decomposition j C).reconstructionAtlas.torusInPrime
        (L.decomposition j C).reconstruction s x = G.seamTorus k (e x))
    (hports_of :
      (∀ (s' : Fin (L.decomposition j C).boundary.count) (y : Torus),
        Function.Injective (FundamentalGroup.map
          (extPortMap L j hj (L.port j hj ⟨C, s'⟩).1 (L.port j hj ⟨C, s'⟩).2) y)) →
      (∀ (s' : Fin (L.decomposition j C).boundary.count) (y : Torus),
        Function.Injective (FundamentalGroup.map
          ((L.truncation j (L.port j hj ⟨C, s'⟩).1).boundary.boundaryMap
            (L.port j hj ⟨C, s'⟩).2) y)) →
      ∀ i, (G.pieceBoundaryTori i).incompressible) :
    (∀ (s' : Fin (L.decomposition j C).boundary.count) (y : Torus),
        Function.Injective (FundamentalGroup.map
          (extPortMap L j hj (L.port j hj ⟨C, s'⟩).1 (L.port j hj ⟨C, s'⟩).2) y)) →
      (∀ (s' : Fin (L.decomposition j C).boundary.count) (y : Torus),
        Function.Injective (FundamentalGroup.map
          ((L.truncation j (L.port j hj ⟨C, s'⟩).1).boundary.boundaryMap
            (L.port j hj ⟨C, s'⟩).2) y)) →
      ∀ (s' : Fin (L.decomposition j C).boundary.count) (y : Torus),
        Function.Injective (FundamentalGroup.map
          ((L.decomposition j C).reconstructionAtlas.torusInPrime
            (L.decomposition j C).reconstruction s') y) := by
  intro hE hC s y
  obtain ⟨k, e, hk⟩ := hseam s
  exact injective_seam_reparam G k e _ hk
    (G.injective_seamTorus_of_ports G.externalCount_eq_zero (hports_of hE hC) k) y

end DifferentialGeometry.RicciFlow.LongTime
