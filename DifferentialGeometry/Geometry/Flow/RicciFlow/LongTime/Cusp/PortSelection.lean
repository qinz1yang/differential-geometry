module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

section PortSelectionRegionSource

def coreInteriorImage (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (i : Fin L.cores.count) : Set (postStage F.observation (slices j).time).Carrier :=
  L.cores.map i (slices j).time (L.time_late j hj) ''
    ((L.truncation j i).inclusion '' ((L.truncation j i).core.interior : Set (L.truncation j i).core.Carrier))

def exteriorRegion (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j) :
    Set (postStage F.observation (slices j).time).Carrier :=
  (⋃ i, coreInteriorImage L j hj i)ᶜ

def portPoint (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus) :
    (postStage F.observation (slices j).time).Carrier :=
  L.cores.map i (slices j).time (L.time_late j hj) ((L.truncation j i).cuspMap q (x, halfZero))

theorem inclusion_mem_domain (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (i : Fin L.cores.count) (c : (L.truncation j i).core.Carrier) :
    (L.truncation j i).inclusion c ∈ (L.cores.domain i (slices j).time : Set (L.cores.model i).Carrier) :=
  L.cores.advertised_ball i (slices j).time (L.time_late j hj) (L.core_in_ball j hj i ⟨c, rfl⟩)

theorem portPoint_mem_exterior (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (x : Torus) :
    portPoint L j hj i q x ∈ exteriorRegion L j hj := by
  intro hmem
  obtain ⟨i', ⟨y, ⟨c, hc, rfl⟩, hy⟩⟩ := Set.mem_iUnion.mp hmem
  set b := (L.truncation j i).boundary.torusMap q x with hbdef
  have hbd : (L.truncation j i).core.model.IsBoundaryPoint b :=
    (L.truncation j i).boundary.boundary_zero q x
  have hz : (L.truncation j i).cuspMap q (x, halfZero) = (L.truncation j i).inclusion b :=
    (L.truncation j i).cusp_zero q x
  have hy' : L.cores.map i' (slices j).time (L.time_late j hj) ((L.truncation j i').inclusion c) =
      L.cores.map i (slices j).time (L.time_late j hj) ((L.truncation j i).inclusion b) := by
    rw [← hz]; exact hy
  have hii : i' = i := by
    by_contra hne
    exact Set.disjoint_left.mp (L.cores.disjoint (slices j).time (L.time_late j hj) hne)
      ⟨_, inclusion_mem_domain L j hj i' c, rfl⟩
      ⟨_, inclusion_mem_domain L j hj i b, hy'.symm⟩
  subst hii
  have h1 := congrArg Subtype.val
    ((L.cores.embedding i' (slices j).time (L.time_late j hj)).isEmbedding.injective
      (a₁ := ⟨_, inclusion_mem_domain L j hj i' c⟩)
      (a₂ := ⟨_, inclusion_mem_domain L j hj i' b⟩) hy')
  have h2 : c = b := (L.truncation j i').embedding.isEmbedding.injective h1
  subst h2
  exact (L.truncation j i').core.model.disjoint_interior_boundary.le_bot ⟨hc, hbd⟩

end PortSelectionRegionSource

def extPortMap (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) :
    C(Torus, ↥(exteriorRegion L j hj)) :=
  ⟨fun x => ⟨portPoint L j hj i q x, portPoint_mem_exterior L j hj i q x⟩, by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun x : Torus => (L.truncation j i).cuspMap q (x, halfZero) := by
      have := ((L.truncation j i).cuspEmbedding q).contMDiff.continuous
      exact this.comp (continuous_id.prodMk continuous_const)
    have hmem : ∀ x : Torus, (L.truncation j i).cuspMap q (x, halfZero) ∈
        (L.cores.domain i (slices j).time : Set (L.cores.model i).Carrier) := by
      intro x
      rw [(L.truncation j i).cusp_zero q x]
      exact inclusion_mem_domain L j hj i _
    have hcm := (L.cores.smooth i (slices j).time (L.time_late j hj)).continuousOn
    exact hcm.comp_continuous hc hmem⟩

theorem exists_compressible_exterior_port
    (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (C : ConnectedComponents (slices j).stage.Carrier)
    (s : Fin (L.decomposition j C).boundary.count) (x : Torus)
    (hcomp : ¬ Function.Injective (FundamentalGroup.map
      ((L.decomposition j C).reconstructionAtlas.torusInPrime (L.decomposition j C).reconstruction s) x))
    (hperi : ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (y : Torus),
      Function.Injective (FundamentalGroup.map ((L.truncation j i).boundary.boundaryMap q) y))
    (hglue :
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
            (L.decomposition j C).reconstruction s') y)) :
    ∃ (s' : Fin (L.decomposition j C).boundary.count) (y : Torus),
      ¬ Function.Injective (FundamentalGroup.map
        (extPortMap L j hj (L.port j hj ⟨C, s'⟩).1 (L.port j hj ⟨C, s'⟩).2) y) := by
  by_contra hno
  push Not at hno
  exact hcomp (hglue (fun s' y => hno s' y) (fun s' y => hperi _ _ y) s x)

theorem exists_compressible_exterior_port_index
    (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (C : ConnectedComponents (slices j).stage.Carrier)
    (s : Fin (L.decomposition j C).boundary.count) (x : Torus)
    (hcomp : ¬ Function.Injective (FundamentalGroup.map
      ((L.decomposition j C).reconstructionAtlas.torusInPrime (L.decomposition j C).reconstruction s) x))
    (hperi : ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (y : Torus),
      Function.Injective (FundamentalGroup.map ((L.truncation j i).boundary.boundaryMap q) y))
    (hglue :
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
            (L.decomposition j C).reconstruction s') y)) :
    ∃ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (y : Torus),
      ¬ Function.Injective (FundamentalGroup.map (extPortMap L j hj i q) y) := by
  obtain ⟨s', y, h⟩ := exists_compressible_exterior_port L j hj C s x hcomp hperi hglue
  exact ⟨_, _, y, h⟩

end DifferentialGeometry.RicciFlow.LongTime
