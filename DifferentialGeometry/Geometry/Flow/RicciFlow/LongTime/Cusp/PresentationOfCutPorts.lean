module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.PortSelection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.PresentationOfCutMain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.PresentationOfCutPieces
public import DifferentialGeometry.Topology.Maps.EmbeddingFactorization
public import DifferentialGeometry.Topology.FundamentalGroup.StageTransportBasic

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

theorem ports_incompressible_of_decomposition_presentation (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (C : ConnectedComponents (slices j).stage.Carrier) :
    (∀ (s' : Fin (L.decomposition j C).boundary.count) (y : Torus),
        Function.Injective (FundamentalGroup.map
          (extPortMap L j hj (L.port j hj ⟨C, s'⟩).1 (L.port j hj ⟨C, s'⟩).2) y)) →
      (∀ (s' : Fin (L.decomposition j C).boundary.count) (y : Torus),
        Function.Injective (FundamentalGroup.map
          ((L.truncation j (L.port j hj ⟨C, s'⟩).1).boundary.boundaryMap
            (L.port j hj ⟨C, s'⟩).2) y)) →
      ∀ i, ((decompositionPresentation (L.decomposition j C)).presentation.pieceBoundaryTori i).incompressible := by
  intro hE hC i m x
  let G := (decompositionPresentation (L.decomposition j C)).presentation
  obtain ⟨j', ν, hν⟩ := side_data L j C ((Fintype.equivFin (G.OwnedSide i)).symm m).val
  obtain ⟨e, he⟩ := exists_seam_reparam L j hj C j' (slicePhi (slices j))
    (slicePhi_spec (slices j))
  let port_m : C(Torus, (componentCarrier G.cutCarrier G.components i).Carrier) :=
    (G.pieceBoundaryTori i).boundaryMap m
  have hpsi : ∀ t, psi L j C (port_m t).val =
      portPoint L j hj (L.port j hj ⟨C, j'⟩).1 (L.port j hj ⟨C, j'⟩).2 (e (ν t)) := by
    intro t
    have h1 : (port_m t).val = G.sideCollar ((Fintype.equivFin (G.OwnedSide i)).symm m).val (t, halfZero) :=
      G.pieceBoundaryTori_torusMap i m t
    have h2 := hν t
    have h3 : psi L j C (port_m t).val =
        (slicePhi (slices j)).symm
          ((G.cutMap (G.sideCollar ((Fintype.equivFin (G.OwnedSide i)).symm m).val (t, halfZero))).val) := by
      rw [← h1]; rfl
    rw [h3, h2, he (ν t)]
    simp
  have hmem : ∀ t, psi L j C (port_m t).val ∈ Set.range (coreMap L j hj
      (L.port j hj ⟨C, j'⟩).1) := fun t =>
    ⟨_, by rw [hpsi t]; exact coreMap_boundary L j hj _ _ _⟩
  let ε : Torus ≃ₜ Torus := ν.trans e
  rcases piece_dichotomy L j hj C i with ⟨i0, hi0⟩ | hext
  · have hii : (L.port j hj ⟨C, j'⟩).1 = i0 := by
      by_contra hne
      obtain ⟨c, hc⟩ := hmem 1
      have hc0 := hi0 (port_m 1).val (port_m 1).2
      exact Set.disjoint_left.mp (range_coreMap_disjoint L j hj hne) ⟨c, hc⟩ hc0
    subst hii
    obtain ⟨ψ, hψ⟩ := exists_lift_of_isEmbedding (coreMap L j hj (L.port j hj ⟨C, j'⟩).1)
      (coreMap_isEmbedding L j hj _)
      ⟨fun z : (componentCarrier G.cutCarrier G.components i).Carrier => psi L j C z.val,
        (psi L j C).continuous.comp continuous_subtype_val⟩
      (fun z => hi0 z.val z.2)
    have hcomp : ψ.comp port_m = ((L.truncation j (L.port j hj ⟨C, j'⟩).1).boundary.boundaryMap
        (L.port j hj ⟨C, j'⟩).2).comp (ε : C(Torus, Torus)) := by
      ext t
      refine (coreMap_isEmbedding L j hj _).injective ?_
      exact (hψ (port_m t)).trans ((hpsi t).trans (coreMap_boundary L j hj _ _ _).symm)
    apply injective_inner_of_composite port_m ψ x
    have key : ∀ y : Torus, Function.Injective (FundamentalGroup.map (ψ.comp port_m) y) := by
      rw [hcomp]
      intro y
      rw [fundamentalGroup_map_comp, MonoidHom.coe_comp]
      exact (hC j' _).comp (fundamentalGroup_map_homeomorph_injective ε y)
    exact key x
  · let ψ : C((componentCarrier G.cutCarrier G.components i).Carrier, ↥(exteriorRegion L j hj)) :=
      ⟨fun z => ⟨psi L j C z.val, hext z.val z.2⟩,
        ((psi L j C).continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hcomp : ψ.comp port_m = (extPortMap L j hj (L.port j hj ⟨C, j'⟩).1
        (L.port j hj ⟨C, j'⟩).2).comp (ε : C(Torus, Torus)) := by
      ext t
      exact hpsi t
    apply injective_inner_of_composite port_m ψ x
    have key : ∀ y : Torus, Function.Injective (FundamentalGroup.map (ψ.comp port_m) y) := by
      rw [hcomp]
      intro y
      rw [fundamentalGroup_map_comp, MonoidHom.coe_comp]
      exact (hE j' _).comp (fundamentalGroup_map_homeomorph_injective ε y)
    exact key x

end DifferentialGeometry.RicciFlow.LongTime
