module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import DifferentialGeometry.Topology.Maps.FiniteFiberNeighborhoods

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_local_extension_of_punctured_compact_locally_injective_factor
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace Y] [T2Space Y] [T2Space Z]
    {g : Y → Z} (hg : Continuous g) (hloc : IsLocallyInjective g)
    {U : Set X} (hU : IsOpen U) {z : X} (hz : z ∈ U)
    (hzclosed : IsClosed ({z} : Set X))
    (hbase : ∀ O : Set X, O ∈ 𝓝 z →
      ∃ V : Set X, IsOpen V ∧ z ∈ V ∧ V ⊆ O ∧ IsConnected (V \ {z}))
    {a : X → Z} (ha : ContinuousAt a z)
    (τ : C(↥(U \ {z}), Y)) (hvalue : ∀ w, g (τ w) = a w) :
    ∃ (V : Set X) (_ : IsOpen V) (_ : z ∈ V) (hVU : V ⊆ U) (T : C(V, Y)),
      (∀ w, g (T w) = a w) ∧
        ∀ (w : V) (hw : (w : X) ≠ z), T w = τ ⟨(w : X), hVU w.property, hw⟩ := by
  classical
  obtain ⟨-, Ufam, W, hUfam, hdisj, hWopen, hazW, hcover⟩ :=
    exists_disjoint_embedded_fiber_neighborhoods hg hloc (a z)
  have hpre : a ⁻¹' W ∈ 𝓝 z := ha (hWopen.mem_nhds hazW)
  obtain ⟨V, hVopen, hzV, hVsub, hVconn⟩ :=
    hbase (U ∩ a ⁻¹' W) (Filter.inter_mem (hU.mem_nhds hz) hpre)
  have hVU : V ⊆ U := fun w hw => (hVsub hw).1
  have hVW : V ⊆ a ⁻¹' W := fun w hw => (hVsub hw).2
  let P : Set X := V \ {z}
  have hPopen : IsOpen P := hVopen.sdiff hzclosed
  let : PreconnectedSpace P := Subtype.preconnectedSpace hVconn.isPreconnected
  let t : P → Y := fun w => τ ⟨(w : X), hVU w.property.1, w.property.2⟩
  have ht : Continuous t :=
    τ.continuous.comp (continuous_subtype_val.subtype_mk
      (fun w : P => ⟨hVU w.property.1, w.property.2⟩))
  have htvalue (w : P) : g (t w) = a w :=
    hvalue ⟨(w : X), hVU w.property.1, w.property.2⟩
  have hcoverP (w : P) : ∃ i : g ⁻¹' {a z}, t w ∈ Ufam i := by
    apply Set.mem_iUnion.mp
    apply hcover
    rw [Set.mem_preimage, htvalue]
    exact hVW w.property.1
  obtain ⟨w₀, hw₀⟩ := hVconn.nonempty
  obtain ⟨i, hi⟩ := hcoverP ⟨w₀, hw₀⟩
  have hcompl : (t ⁻¹' Ufam i)ᶜ =
      ⋃ j : {j : g ⁻¹' {a z} // j ≠ i}, t ⁻¹' Ufam j.val := by
    ext w
    constructor
    · intro hw
      obtain ⟨j, hj⟩ := hcoverP w
      have hji : j ≠ i := by
        intro hji
        apply hw
        change t w ∈ Ufam i
        exact hji ▸ hj
      exact Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩
    · intro hw
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw
      intro hwi
      exact Set.disjoint_left.mp (hdisj j.property) hj hwi
  have hclosed : IsClosed (t ⁻¹' Ufam i) := by
    apply isOpen_compl_iff.mp
    rw [hcompl]
    exact isOpen_iUnion fun j => (hUfam j.val).1.preimage ht
  have hclopen : IsClopen (t ⁻¹' Ufam i) :=
    ⟨hclosed, (hUfam i).1.preimage ht⟩
  have hall : t ⁻¹' Ufam i = Set.univ :=
    hclopen.eq_univ ⟨⟨w₀, hw₀⟩, hi⟩
  have hsheet (w : P) : t w ∈ Ufam i := by
    change w ∈ t ⁻¹' Ufam i
    rw [hall]
    exact Set.mem_univ w
  have haP : ContinuousOn a P := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun w : P => a (w : X))
    have heq : (fun w : P => a (w : X)) = g ∘ t :=
      funext fun w => (htvalue w).symm
    rw [heq]
    exact hg.comp ht
  have haV : ContinuousOn a V := by
    intro w hw
    by_cases hwz : w = z
    · subst w
      exact ha.continuousWithinAt
    · exact ((haP w ⟨hw, hwz⟩).continuousAt
        (hPopen.mem_nhds ⟨hw, hwz⟩)).continuousWithinAt
  have haImage (w : V) : a w ∈ Set.range ((Ufam i).domRestrict g) := by
    by_cases hwz : (w : X) = z
    · refine ⟨⟨i.val, (hUfam i).2.1⟩, ?_⟩
      change g i.val = a w
      rw [hwz]
      exact i.property
    · let wP : P := ⟨(w : X), w.property, hwz⟩
      exact ⟨⟨t wP, hsheet wP⟩, htvalue wP⟩
  let A : C(V, Set.range ((Ufam i).domRestrict g)) :=
    ⟨fun w => ⟨a w, haImage w⟩, haV.domRestrict.subtype_mk haImage⟩
  let e : Ufam i ≃ₜ Set.range ((Ufam i).domRestrict g) :=
    (hUfam i).2.2.toHomeomorph
  let T : C(V, Y) :=
    ⟨fun w => (e.symm (A w) : Y),
      continuous_subtype_val.comp (e.symm.continuous.comp A.continuous)⟩
  have hTvalue (w : V) : g (T w) = a w := by
    change g ((e.symm (A w) : Ufam i) : Y) = a w
    have heq := congrArg (Subtype.val : Set.range ((Ufam i).domRestrict g) → Z)
      (e.apply_symm_apply (A w))
    rw [Topology.IsEmbedding.toHomeomorph_apply_coe] at heq
    exact heq
  refine ⟨V, hVopen, hzV, hVU, T, ?_, ?_⟩
  · intro w
    exact hTvalue w
  · intro w hw
    let wP : P := ⟨(w : X), w.property, hw⟩
    have heq : e.symm (A w) = ⟨t wP, hsheet wP⟩ := by
      apply (hUfam i).2.2.injective
      change g (T w) = g (t wP)
      exact (hTvalue w).trans (htvalue wP).symm
    exact congrArg (Subtype.val : Ufam i → Y) heq

end DifferentialGeometry.Topology
