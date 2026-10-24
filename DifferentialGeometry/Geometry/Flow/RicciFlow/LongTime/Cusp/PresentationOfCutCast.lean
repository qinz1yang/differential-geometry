import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.PortSelectionRegion
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

theorem exists_homeo_of_eq {X Y : OrientedThreeStage.{u}} (h : X = Y) :
    ∃ φ : X.Carrier ≃ₜ Y.Carrier,
      ∀ (S : Set X.Carrier) (T : Set Y.Carrier), HEq S T → φ '' S = T := by
  subst h
  exact ⟨Homeomorph.refl _, fun S T hST => by
    have := eq_of_heq hST
    subst this
    simp⟩

theorem exists_slicePhi (s : RegularSlice F.observation) :
    ∃ φ : (postStage F.observation s.time).Carrier ≃ₜ s.stage.Carrier,
      ∀ (S : Set (postStage F.observation s.time).Carrier) (T : Set s.stage.Carrier),
        HEq S T → φ '' S = T :=
  exists_homeo_of_eq (postStage_regularSlice F.observation s)

def coreMap (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (i : Fin L.cores.count) : C((L.truncation j i).core.Carrier, (postStage F.observation (slices j).time).Carrier) :=
  ⟨fun c => L.cores.map i (slices j).time (L.time_late j hj) ((L.truncation j i).inclusion c), by
    have hmem := inclusion_mem_domain L j hj i
    have hcm := (L.cores.smooth i (slices j).time (L.time_late j hj)).continuousOn
    exact hcm.comp_continuous (L.truncation j i).inclusion.continuous hmem⟩

theorem coreMap_isEmbedding (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (i : Fin L.cores.count) : _root_.Topology.IsEmbedding (coreMap L j hj i) := by
  let ι' : C((L.truncation j i).core.Carrier, ↥(L.cores.domain i (slices j).time)) :=
    ⟨fun c => ⟨(L.truncation j i).inclusion c, inclusion_mem_domain L j hj i c⟩,
      Continuous.subtype_mk (L.truncation j i).inclusion.continuous _⟩
  have h1 : _root_.Topology.IsEmbedding (fun x : ↥(L.cores.domain i (slices j).time) =>
      L.cores.map i (slices j).time (L.time_late j hj) x) :=
    (L.cores.embedding i (slices j).time (L.time_late j hj)).isEmbedding
  have h2 : _root_.Topology.IsEmbedding ι' := by
    refine _root_.Topology.IsEmbedding.of_comp ι'.continuous continuous_subtype_val ?_
    exact (L.truncation j i).embedding.isEmbedding
  exact h1.comp h2

theorem coreMap_boundary (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus) :
    coreMap L j hj i ((L.truncation j i).boundary.boundaryMap q x) = portPoint L j hj i q x := by
  change L.cores.map i (slices j).time (L.time_late j hj)
      ((L.truncation j i).inclusion ((L.truncation j i).boundary.torusMap q x)) = _
  rw [← (L.truncation j i).cusp_zero q x]
  rfl

theorem portPoint_isEmbedding (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) :
    _root_.Topology.IsEmbedding (portPoint L j hj i q) := by
  have : portPoint L j hj i q = coreMap L j hj i ∘ (L.truncation j i).boundary.boundaryMap q := by
    funext x; exact (coreMap_boundary L j hj i q x).symm
  rw [this]
  exact (coreMap_isEmbedding L j hj i).comp ((L.truncation j i).boundary.torusMap_isEmbedding q)

theorem exists_seam_reparam (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (C : ConnectedComponents (slices j).stage.Carrier)
    (s : Fin (L.decomposition j C).boundary.count)
    (φ : (postStage F.observation (slices j).time).Carrier ≃ₜ (slices j).stage.Carrier)
    (hφ : ∀ (S : Set (postStage F.observation (slices j).time).Carrier)
      (T : Set (slices j).stage.Carrier), HEq S T → φ '' S = T) :
    ∃ e : Torus ≃ₜ Torus, ∀ x,
      (((L.decomposition j C).reconstructionAtlas.torusInPrime
        (L.decomposition j C).reconstruction s x).val) =
        φ (portPoint L j hj (L.port j hj ⟨C, s⟩).1 (L.port j hj ⟨C, s⟩).2 (e x)) := by
  have hrange := hφ _ _ (L.seam_image j hj C s)
  have hg : _root_.Topology.IsEmbedding (fun x : Torus =>
      ((L.decomposition j C).reconstructionAtlas.torusInPrime (L.decomposition j C).reconstruction s x).val) :=
    _root_.Topology.IsEmbedding.subtypeVal.comp ((L.decomposition j C).reconstructionAtlas.torusInPrime_isEmbedding (L.decomposition j C).reconstruction s)
  have hf : _root_.Topology.IsEmbedding (fun x : Torus =>
      φ (portPoint L j hj (L.port j hj ⟨C, s⟩).1 (L.port j hj ⟨C, s⟩).2 x)) :=
    φ.isEmbedding.comp (portPoint_isEmbedding L j hj _ _)
  have hr : Set.range (fun x : Torus =>
      φ (portPoint L j hj (L.port j hj ⟨C, s⟩).1 (L.port j hj ⟨C, s⟩).2 x)) =
      Set.range (fun x : Torus => ((L.decomposition j C).reconstructionAtlas.torusInPrime (L.decomposition j C).reconstruction s x).val) := by
    rw [← hrange, ← Set.image_univ, ← Set.image_univ, ← Set.image_comp]
    rfl
  let e : Torus ≃ₜ Torus := hg.toHomeomorph.trans
    ((Homeomorph.setCongr hr.symm).trans hf.toHomeomorph.symm)
  refine ⟨e, fun x => ?_⟩
  have hx := hf.toHomeomorph.apply_symm_apply
    ((Homeomorph.setCongr hr.symm) (hg.toHomeomorph x))
  exact (congrArg Subtype.val hx).symm

end DifferentialGeometry.RicciFlow.LongTime
