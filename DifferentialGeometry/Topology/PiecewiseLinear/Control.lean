/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsLocallyFinitePLPieceInOfIsOpen
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.CarrierSupportLocallyFinite
public import DifferentialGeometry.Topology.PiecewiseLinear.Statements
public import DifferentialGeometry.Topology.PiecewiseLinear.SubdivisionSubordinateToCover
public import DifferentialGeometry.Topology.MetricSpace.LocalDiameter
public import DifferentialGeometry.Topology.Compactness.LocallyFinite

@[expose] public section

section

open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isPLCellOn_locallyFinite_cover_of_isOpen {X : Type*} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [HasGroupoid X (plGroupoid 3)] {Y : Set X} (hY : IsOpen Y) (N : X → Set X)
    (hN : ∀ y ∈ Y, N y ∈ 𝓝 y) :
    ∃ (ι : Type) (C G : ι → Set X), (∀ i, IsPLCellOn 3 (C i) (frontier (C i))) ∧
      (∀ i, IsOpen (G i)) ∧ (∀ i, G i ⊆ interior (C i)) ∧ (∀ i, C i ⊆ Y) ∧
      (∀ i, ∃ y ∈ Y, C i ⊆ N y) ∧
      (∀ i, ∃ c ∈ (plGroupoid 3).maximalAtlas X, C i ⊆ c.source) ∧ (Y ⊆ ⋃ i, G i) ∧
      ∀ y ∈ Y, ∃ V ∈ 𝓝 y, {i | (C i ∩ V).Nonempty}.Finite := by
  by_cases hYne : Y.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hYne
    classical
    let _ : Nonempty X := ⟨y₀⟩
    obtain ⟨K, hK, hKunion⟩ := exists_exhaustion_of_isOpen (m := 2) hY
    let L : ℕ → Set X := fun n => Nat.rec ∅ (fun n _ => K n) n
    have hLunion : (⋃ n, L n) = Y := by
      rw [← hKunion]
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨n, hx⟩
        cases n with
        | zero => simp [L] at hx
        | succ n => exact ⟨n, by simpa [L] using hx⟩
      · rintro ⟨n, hx⟩
        exact ⟨n + 1, by simpa [L] using hx⟩
    let prev : ℕ → Set X := fun n => if n = 0 then ∅ else L (n - 1)
    let shell : ℕ → Set X := fun n => L (n + 1) \ interior (L n)
    let margin : ℕ → Set X := fun n => interior (L (n + 2)) \ prev n
    have hLcompact : ∀ n, IsCompact (L n) := by
      intro n
      cases n with
      | zero => simp [L]
      | succ n => simpa [L] using (hK n).1
    have hLsub : ∀ n, L n ⊆ interior (L (n + 1)) := by
      intro n
      cases n with
      | zero => simp [L]
      | succ n => simpa [L] using (hK n).2.2
    have hLmono : Monotone L :=
      monotone_nat_of_le_succ fun n => (hLsub n).trans interior_subset
    have hshellcompact : ∀ n, IsCompact (shell n) := by
      intro n
      exact (hLcompact (n + 1)).diff isOpen_interior
    have hshellsub : ∀ n, shell n ⊆ margin n := by
      intro n x hx
      refine ⟨hLsub (n + 1) hx.1, ?_⟩
      intro hprev
      by_cases hn : n = 0
      · simp [prev, hn] at hprev
      · have hprevmem : x ∈ L (n - 1) := by
          simpa [prev, hn] using hprev
        have hprev' := hLsub (n - 1) hprevmem
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)] at hprev'
        exact hx.2 hprev'
    have hmarginY : ∀ n, margin n ⊆ Y := by
      intro n z hz
      rw [← hLunion]
      exact mem_iUnion.mpr ⟨n + 2, interior_subset hz.1⟩
    have hshellY : ∀ n, shell n ⊆ Y := by
      intro n z hz
      rw [← hLunion]
      exact mem_iUnion.mpr ⟨n + 1, hz.1⟩
    have hlocal : ∀ n (x : shell n), ∃ C G : Set X,
        ∃ c ∈ (plGroupoid 3).maximalAtlas X,
          IsPLCellOn 3 C (frontier C) ∧ IsOpen G ∧ G ⊆ interior C ∧
            C ⊆ margin n ∩ N (x : X) ∧ (x : X) ∈ G ∧ C ⊆ c.source := by
      intro n x
      have hxY : (x : X) ∈ Y := hshellY n x.2
      have hxmargin : (x : X) ∈ margin n := hshellsub n x.2
      obtain ⟨O, hON, hOopen, hxO⟩ := mem_nhds_iff.mp (hN _ hxY)
      have hprevclosed : IsClosed (prev n) := by
        simp only [prev]
        split
        · exact isClosed_empty
        · rename_i hn
          exact hLcompact (n - 1) |>.isClosed
      have hmarginopen : IsOpen (margin n) := by
        dsimp [margin]
        exact isOpen_interior.inter hprevclosed.isOpen_compl
      have hXO : (x : X) ∈ margin n ∩ O := ⟨hxmargin, hxO⟩
      have hXOopen : IsOpen (margin n ∩ O) := hmarginopen.inter hOopen
      obtain ⟨P, hP, hPt, hPnhds, hPU⟩ :=
        exists_isHPolytope_image_symm_mem_nhds_subset (n := 3) hXOopen hXO
      let e := chartAt (EuclideanSpace ℝ (Fin 3)) (x : X)
      let C : Set X := e.symm '' P
      let G : Set X := interior C
      have hCsub : C ⊆ margin n ∩ N (x : X) := by
        intro z hz
        exact ⟨(hPU hz).1, hON (hPU hz).2⟩
      have hCopen : IsOpen G := isOpen_interior
      have hCnhds : C ∈ 𝓝 (x : X) := by
        simpa [C, e] using hPnhds
      have hxG : (x : X) ∈ G := mem_interior_iff_mem_nhds.mpr hCnhds
      have hPnhds' : P ∈ 𝓝 (e (x : X)) := by
        rw [← e.image_symm_image_of_subset_target hPt]
        exact e.image_mem_nhds (mem_chart_source _ (x : X)) hCnhds
      have hPinter : (interior P).Nonempty :=
        ⟨e (x : X), mem_interior_iff_mem_nhds.mpr hPnhds'⟩
      have hball : IsPLBall 3 P := by
        simpa only [finrank_euclideanSpace_fin] using hP.isPLBall hPinter
      have hEpl : IsPLOn 3 3 e.symm P :=
        (isPLOn_chart_symm (x : X)).mono_of_isPolyhedron hP.isPolyhedron hPt
      have hEemb : IsPLHomeomorphInto 3 e.symm P :=
        hEpl.isPLHomeomorphInto hP.isCompact (injOn_symm_of_subset_target e hPt)
      obtain ⟨r, hr⟩ := hball
      have hmodel : IsPLCellOn 3 P (r '' stdSimplexBoundary 3) :=
        isPLCellOn_id_of_isPLBall hr
      rw [hmodel.boundary_eq_frontier] at hmodel
      have hcell : IsPLCellOn 3 C (frontier C) := by
        rw [show C = e.symm '' P by rfl, ← (hmodel.image_boundary_interior hEemb).1]
        exact hmodel.image hEemb
      have hemax : e ∈ (plGroupoid 3).maximalAtlas X := by
        dsimp [e]
        exact StructureGroupoid.chart_mem_maximalAtlas _ _
      have hCsource : C ⊆ e.source := by
        rintro z ⟨w, hw, rfl⟩
        exact e.map_target (hPt hw)
      have hGC : G ⊆ interior C := by
        intro z hz
        exact hz
      exact ⟨C, G, e, hemax, hcell, hCopen, hGC, hCsub, hxG, hCsource⟩
    choose C G c hc hcell hG hGC hCmarg hcore hCsource using fun n x => hlocal n x
    have hfiniteCover : ∀ n, ∃ q : ℕ, ∃ a : Fin q → shell n,
        shell n ⊆ ⋃ j, G n (a j) := by
      intro n
      obtain ⟨t, ht⟩ := (hshellcompact n).elim_finite_subcover (fun x : shell n => G n x)
        (fun x => hG n x) (by
          intro x hx
          exact mem_iUnion.mpr ⟨⟨x, hx⟩, hcore n ⟨x, hx⟩⟩)
      let e := Fintype.equivFin t
      refine ⟨Fintype.card t, fun j => (e.symm j).1, ?_⟩
      intro z hz
      obtain ⟨x, hxt, hzG⟩ := mem_iUnion₂.mp (ht hz)
      refine mem_iUnion.mpr ⟨e ⟨x, hxt⟩, ?_⟩
      change z ∈ G n ((e.symm (e ⟨x, hxt⟩)).1)
      rw [e.symm_apply_apply]
      exact hzG
    choose q a hs using hfiniteCover
    refine ⟨Σ n : ℕ, Fin (q n), fun i => C i.1 (a i.1 i.2), fun i => G i.1 (a i.1 i.2), ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact hcell i.1 (a i.1 i.2)
    · intro i
      exact hG i.1 (a i.1 i.2)
    · intro i
      exact hGC i.1 (a i.1 i.2)
    · intro i z hz
      exact hmarginY i.1 (hCmarg i.1 (a i.1 i.2) hz).1
    · intro i
      refine ⟨(a i.1 i.2 : X), hshellY i.1 (a i.1 i.2).2, ?_⟩
      exact (hCmarg i.1 (a i.1 i.2)).trans inter_subset_right
    · intro i
      exact ⟨c i.1 (a i.1 i.2), hc i.1 (a i.1 i.2), hCsource i.1 (a i.1 i.2)⟩
    · intro y hy
      have hyL : y ∈ ⋃ n, L n := by
        rwa [hLunion]
      have hyL' : ∃ n, y ∈ L n := by
        simpa only [mem_iUnion] using hyL
      let k : ℕ := @Nat.find (fun n : ℕ => y ∈ L n) (Classical.decPred _) hyL'
      have hyk : y ∈ L k := by
        dsimp [k]
        exact @Nat.find_spec (fun n : ℕ => y ∈ L n) (Classical.decPred _) hyL'
      have hkpos : 0 < k := by
        by_contra hk
        have hkzero : k = 0 := Nat.eq_zero_of_not_pos hk
        have hyzero : y ∈ L 0 := hkzero ▸ hyk
        simp [L] at hyzero
      let n := k - 1
      have hn : n + 1 = k := by
        dsimp [n]
        exact Nat.sub_add_cancel (Nat.succ_le_iff.mpr hkpos)
      have hynshell : y ∈ shell n := by
        change y ∈ L (n + 1) ∧ y ∉ interior (L n)
        refine ⟨?_, ?_⟩
        · rw [hn]
          exact hyk
        intro hyint
        have hynlt : n < k := by
          dsimp [n]
          omega
        have hnot : y ∉ L n := by
          exact @Nat.find_min (fun r : ℕ => y ∈ L r) (Classical.decPred _) hyL' n
            (by simpa [k] using hynlt)
        exact hnot (interior_subset hyint)
      obtain ⟨j, hyG⟩ := mem_iUnion.mp (hs n hynshell)
      exact mem_iUnion.mpr ⟨⟨n, j⟩, hyG⟩
    · intro y hy
      have hyL : y ∈ ⋃ n, L n := by
        rwa [hLunion]
      obtain ⟨k, hyk⟩ : ∃ n, y ∈ L n := by
        simpa only [mem_iUnion] using hyL
      refine ⟨interior (L (k + 1)), isOpen_interior.mem_nhds (hLsub k hyk), ?_⟩
      have hboundfinite : {i : (Σ n : ℕ, Fin (q n)) | i.1 ≤ k + 1}.Finite := by
        let t : Finset (Σ n : ℕ, Fin (q n)) :=
          (Finset.range (k + 3)).sigma fun n => Finset.univ
        refine t.finite_toSet.subset ?_
        intro i hi
        change i.1 ≤ k + 1 at hi
        change i ∈ t
        dsimp [t]
        refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩
        omega
      refine hboundfinite.subset ?_
      intro i hi
      obtain ⟨z, hzC, hzV⟩ := hi
      by_contra hle
      have hlt : k + 1 < i.1 := Nat.lt_of_not_ge hle
      have hi0 : i.1 ≠ 0 := by omega
      have hznotprev : z ∉ prev i.1 := (hCmarg i.1 (a i.1 i.2) hzC).1.2
      have hzprev : z ∈ prev i.1 := by
        change z ∈ if i.1 = 0 then ∅ else L (i.1 - 1)
        rw [ite_eq_right hi0]
        exact hLmono (a := k + 1) (b := i.1 - 1) (by omega) (interior_subset hzV)
      exact hznotprev hzprev
  · have hYempty : Y = ∅ := not_nonempty_iff_eq_empty.mp hYne
    subst hYempty
    let C : Empty → Set X := fun i => nomatch i
    let G : Empty → Set X := fun i => nomatch i
    refine ⟨Empty, C, G, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; exact nomatch i
    · intro i; exact nomatch i
    · intro i; exact nomatch i
    · intro i; exact nomatch i
    · intro i; exact nomatch i
    · intro i; exact nomatch i
    · exact empty_subset _
    · intro y hy
      simp at hy

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Leaves

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] {U : Set M₁}

end Leaves

theorem nonempty_carrierSupport {Ea : Type*} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {U : Set X}
    (𝒦 : LocallyFinitePLPieceIn Ea 3 X U) {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces) :
    (CarrierSupport 𝒦 t).Nonempty := by
  obtain ⟨w, hw⟩ := 𝒦.complex.nonempty_of_mem_faces ht
  exact ⟨𝒦.map w, Set.mem_biUnion (Finset.mem_coe.mpr hw)
    (Set.mem_biUnion (show t ∈ {s : Finset Ea | s ∈ 𝒦.complex.faces ∧ w ∈ s} from ⟨ht, hw⟩)
      (Set.mem_image_of_mem 𝒦.map (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))))⟩

theorem exists_carrierControl_of_cellCover {Ea : Type} [NormedAddCommGroup Ea]
    [NormedSpace ℝ Ea] {M₁ M₂ : Type u} [TopologicalSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [MetricSpace M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
    (hh : Topology.IsEmbedding (U.domRestrict h)) {η : M₁ → ℝ}
    (𝒦 : LocallyFinitePLPieceIn Ea 3 M₁ U) {ι : Type*} (C G : ι → Set M₂)
    (hCcell : ∀ i, IsPLCellOn 3 (C i) (frontier (C i))) (hGC : ∀ i, G i ⊆ interior (C i))
    (hCU : ∀ i, C i ⊆ h '' U)
    (hCchart : ∀ i, ∃ c ∈ (plGroupoid 3).maximalAtlas M₂, C i ⊆ c.source)
    (hClf : ∀ y ∈ h '' U, ∃ V ∈ 𝓝 y, {i | (C i ∩ V).Nonempty}.Finite)
    (hCdiam : ∀ i : ι, ∀ x ∈ U, h x ∈ C i → ∀ y ∈ C i, ∀ z ∈ C i, dist y z < η x)
    (hSsub : ∀ t ∈ 𝒦.complex.faces, ∃ i, CarrierSupport 𝒦 t ⊆ U ∩ h ⁻¹' G i)
    (hSlf : ∀ x ∈ U, ∃ V ∈ 𝓝 x, {t : Finset Ea | t ∈ 𝒦.complex.faces ∧
      (CarrierSupport 𝒦 t ∩ V).Nonempty}.Finite) :
    ∃ H : Finset Ea → Set M₂, CarrierControl U 𝒦 h η H := by
  classical
  choose idx hidx using fun τ : 𝒦.complex.faces => hSsub (τ : Finset Ea) τ.2
  have hpre : ∀ S : Set M₂, Subtype.val '' (U.domRestrict h ⁻¹' S) = U ∩ h ⁻¹' S := by
    intro S
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx⟩, hxS, rfl⟩
      exact ⟨hx, hxS⟩
    · rintro x ⟨hx, hxS⟩
      exact ⟨⟨x, hx⟩, hxS, rfl⟩
  have hrange : Set.range (U.domRestrict h) = h '' U := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hKcpt : ∀ i, IsCompact (U ∩ h ⁻¹' C i) := by
    intro i
    rw [← hpre]
    exact (hh.isInducing.isCompact_preimage' (hCcell i).isCompact
      (hrange ▸ hCU i)).image continuous_subtype_val
  have hfib : ∀ i : ι, {τ : 𝒦.complex.faces | idx τ = i}.Finite := by
    intro i
    refine (DifferentialGeometry.Topology.finite_setOf_inter_nonempty_of_isCompact_of_locallyFinite
      (sc := fun τ : 𝒦.complex.faces => CarrierSupport 𝒦 (τ : Finset Ea)) (Y := U)
      (K := U ∩ h ⁻¹' C i) (hKcpt i) inter_subset_left (fun x hx => ?_)).subset ?_
    · obtain ⟨V, hV, hfin⟩ := hSlf x hx
      exact ⟨V, hV, (Set.Finite.preimage Subtype.val_injective.injOn hfin).subset
        fun τ hτ => ⟨τ.2, hτ⟩⟩
    · intro τ hτ
      obtain ⟨x₁, hx₁⟩ := nonempty_carrierSupport 𝒦 τ.2
      have hsub := hidx τ
      rw [hτ] at hsub
      have hmem : h x₁ ∈ C i := interior_subset (hGC i (hsub hx₁).2)
      exact ⟨x₁, hx₁, (hsub hx₁).1, hmem⟩
  have hcarrier : ∀ t : Finset Ea, ∃ Ht : Set M₂,
      ∀ ht : t ∈ 𝒦.complex.faces, Ht = C (idx ⟨t, ht⟩) := by
    intro t
    by_cases ht : t ∈ 𝒦.complex.faces
    · exact ⟨C (idx ⟨t, ht⟩), fun _ => rfl⟩
    · exact ⟨∅, fun ht' => absurd ht' ht⟩
  choose Hfam hHfam using hcarrier
  refine ⟨Hfam, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hHfam t ht]
    rintro _ ⟨x, hx, rfl⟩
    exact hGC _ (hidx ⟨t, ht⟩ hx).2
  · intro t ht
    rw [hHfam t ht]
    exact hCU _
  · intro y hy
    obtain ⟨V, hV, hfin⟩ := hClf y hy
    refine ⟨V, mem_nhdsWithin_of_mem_nhds hV,
      ((hfin.biUnion fun i _ => hfib i).image Subtype.val).subset ?_⟩
    rintro t ⟨ht, hne⟩
    rw [hHfam t ht] at hne
    exact ⟨⟨t, ht⟩, mem_iUnion₂.mpr ⟨idx ⟨t, ht⟩, hne, rfl⟩, rfl⟩
  · intro t ht x hx y hy z hz
    rw [hHfam t ht] at hy hz
    exact hCdiam _ x (hidx ⟨t, ht⟩ hx).1
      (interior_subset (hGC _ (hidx ⟨t, ht⟩ hx).2)) y hy z hz
  · intro t ht
    rw [hHfam t ht]
    exact hCcell _
  · intro t ht
    rw [hHfam t ht]
    exact hCchart _

theorem control : ControlStatement.{u} := by
  classical
  intro M₁ M₂ _ _ _ _ _ _ _ _ _ _ U hU h hh η hηc hηpos
  have hcont : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hinj : InjOn h U := by
    intro x hx y hy hxy
    have hxy' : U.domRestrict h ⟨x, hx⟩ = U.domRestrict h ⟨y, hy⟩ := hxy
    exact congrArg Subtype.val (hh.injective hxy')
  have himOpen : ∀ V : Set M₁, V ⊆ U → IsOpen V → IsOpen (h '' V) := fun V hVU hV =>
    isOpen_image_of_continuousOn_injOn (E := EuclideanSpace ℝ (Fin 3)) hV (hcont.mono hVU)
      (hinj.mono hVU)
  obtain ⟨Nb, hNb⟩ := exists_control_neighborhood hU hinj himOpen (η := η) hηc hηpos
  obtain ⟨ι, C, G, hCcell, hGopen, hGC, hCU, hCN, hCchart, hcover, hClf⟩ :=
    exists_isPLCellOn_locallyFinite_cover_of_isOpen (himOpen U subset_rfl hU) Nb
      fun y hy => (hNb y hy).1
  obtain ⟨n, ⟨𝒦₀⟩⟩ := exists_locallyFinitePLPieceIn_of_isOpen (M₁ := M₁) hU
  obtain ⟨𝒦, -, -, h𝒦, hSsub⟩ :=
    exists_isSubdivision_carrierSupport_subset hU 𝒦₀
      (isCombinatorialManifold_of_locallyFinitePLPieceIn hU 𝒦₀) (fun i => U ∩ h ⁻¹' G i)
      (fun i => hcont.isOpen_inter_preimage hU (hGopen i))
      (fun x hx => by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ⟨x, hx, rfl⟩)
        exact mem_iUnion.mpr ⟨i, hx, hi⟩)
  obtain ⟨-, hSlf⟩ := locallyFinite_carrierSupport 𝒦
  have hCdiam : ∀ i : ι, ∀ x ∈ U, h x ∈ C i → ∀ y ∈ C i, ∀ z ∈ C i, dist y z < η x := by
    intro i x hx hxC y hy z hz
    obtain ⟨y₀, hy₀, hsub⟩ := hCN i
    exact (hNb y₀ hy₀).2 y (hsub hy) z (hsub hz) x hx (hsub hxC)
  obtain ⟨H, hH⟩ := exists_carrierControl_of_cellCover hh (η := η) 𝒦 C G hCcell hGC
    hCU hCchart hClf hCdiam hSsub hSlf
  exact ⟨n, 𝒦, H, h𝒦, hH⟩

end DifferentialGeometry.Topology.PiecewiseLinear
