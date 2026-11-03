module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

open Set Function

namespace DifferentialGeometry.Topology

theorem exists_open_neighborhood_of_isProperOn_level {Y B W : Type*} [TopologicalSpace Y]
    [TopologicalSpace B] [TopologicalSpace W] [T2Space W] [LocallyCompactSpace B]
    (S : Set Y) (p : S → B) (i : B → W) (q : Y → W) (h : Y → ℝ) (t : ℝ) (O : Set Y)
    (hO : IsOpen O) (hi : Continuous i) (hq : Continuous q) (hh : Continuous h)
    (hiq : ∀ y : S, i (p y) = q y.1) (hinj : Function.Injective i)
    (hproper : ∀ K : Set B, IsCompact K →
      IsCompact (Subtype.val '' {y : S | p y ∈ K ∧ h y.1 ≤ t}))
    (x : S) (hfibre : ∀ y : S, p y = p x → h y.1 = t → (y : Y) ∈ O) :
    ∃ U : Set B, IsOpen U ∧ p x ∈ U ∧
      ∀ y : S, p y ∈ U → h y.1 = t → (y : Y) ∈ O := by
  obtain ⟨Kc, hKcc, hKc⟩ := exists_compact_mem_nhds (p x)
  let Z : Set Y := (Subtype.val '' {y : S | p y ∈ Kc ∧ h y.1 ≤ t}) ∩
    ({y | h y = t} ∩ Oᶜ)
  have hZ : IsCompact Z :=
    (hproper Kc hKcc).inter_right ((isClosed_eq hh continuous_const).inter hO.isClosed_compl)
  have hW : IsCompact (q '' Z) := hZ.image hq
  refine ⟨interior Kc ∩ i ⁻¹' (q '' Z)ᶜ,
    isOpen_interior.inter (hW.isClosed.isOpen_compl.preimage hi),
    ⟨mem_interior_iff_mem_nhds.mpr hKc, ?_⟩, ?_⟩
  · rintro ⟨z, ⟨⟨y, ⟨hyK, hyT⟩, rfl⟩, hyEq, hyO⟩, hzy⟩
    exact hyO (hfibre y (hinj ((hiq y).trans hzy)) hyEq)
  · rintro y ⟨hyK, hyW⟩ hyT
    by_contra hnot
    exact hyW ⟨y.1, ⟨⟨y, ⟨interior_subset hyK, hyT.le⟩, rfl⟩, hyT, hnot⟩,
      (hiq y).symm⟩

theorem isQuotientMap_prodMap_id_of_isProperMap {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {f : Y → Z} (hf : IsProperMap f) (hsurj : Surjective f)
    (K : Type*) [TopologicalSpace K] :
    _root_.Topology.IsQuotientMap (Prod.map (id : K → K) f) := by
  have hp : IsProperMap (Prod.map (id : K → K) f) :=
    isProperMap_id.prodMap hf
  exact hp.isClosedMap.isQuotientMap hp.continuous
    ((surjective_id : Surjective (id : K → K)).prodMap hsurj)

end DifferentialGeometry.Topology
