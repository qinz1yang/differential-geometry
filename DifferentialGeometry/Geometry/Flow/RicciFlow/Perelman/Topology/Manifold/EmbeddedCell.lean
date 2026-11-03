module

public import DifferentialGeometry.Topology.Attachment.Union
public import DifferentialGeometry.Topology.VanKampen.CellAttachmentFundamentalGroup

@[expose] public section

set_option autoImplicit false

open Set
open scoped ContinuousMap Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology

open CellAttachment

namespace EmbeddedCell

def embeddedCellInteriorImage {n : ℕ} {M : Type u}
    (c : ClosedCell n → M) : Set M :=
  c '' Set.range (cellInteriorInclusion n)

def embeddedCellComplement {n : ℕ} {M : Type u}
    (c : ClosedCell n → M) : Set M :=
  (embeddedCellInteriorImage c)ᶜ

def embeddedCellBoundaryMap {n : ℕ} {M : Type u}
    (c : ClosedCell n → M) (hc : Function.Injective c) :
    CellBoundary n → embeddedCellComplement c :=
  fun b => ⟨c (cellBoundaryInclusion n b), by
    intro hb
    rcases hb with ⟨d, ⟨a, rfl⟩, hda⟩
    have hcell : cellInteriorInclusion n a = cellBoundaryInclusion n b := hc hda
    have hval : (a : EuclideanSpace ℝ (Fin n)) = b := by
      simpa [cellInteriorInclusion, cellBoundaryInclusion] using
        congrArg (fun z : ClosedCell n => (z : EuclideanSpace ℝ (Fin n))) hcell
    have := a.2
    rw [hval, b.2] at this
    exact (lt_irrefl (1 : ℝ)) this⟩

theorem continuous_embeddedCellBoundaryMap {n : ℕ} {M : Type u}
    [TopologicalSpace M] (c : ClosedCell n → M) (hc : Function.Injective c)
    (hcont : Continuous c) :
    Continuous (embeddedCellBoundaryMap c hc) := by
  apply Continuous.subtype_mk
  exact hcont.comp (continuous_cellBoundaryInclusion n)

theorem embeddedCellComplement_union_range {n : ℕ} {M : Type u}
    (c : ClosedCell n → M) :
    embeddedCellComplement c ∪ Set.range c = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  by_cases hy : y ∈ embeddedCellInteriorImage c
  · rcases hy with ⟨d, hd, rfl⟩
    exact Or.inr ⟨d, rfl⟩
  · exact Or.inl hy

theorem cellBoundary_of_image_mem_embeddedCellComplement {n : ℕ} {M : Type u}
    (c : ClosedCell n → M) (d : ClosedCell n)
    (hd : c d ∈ embeddedCellComplement c) :
    d ∈ Set.range (cellBoundaryInclusion n) := by
  have hnot : ¬ ‖(d : EuclideanSpace ℝ (Fin n))‖ < 1 := by
    intro hlt
    exact hd ⟨cellInteriorInclusion n
      (⟨d, hlt⟩ : CellInterior n), ⟨⟨d, hlt⟩, rfl⟩, rfl⟩
  have hEq : ‖(d : EuclideanSpace ℝ (Fin n))‖ = 1 :=
    le_antisymm d.2 (le_of_not_gt hnot)
  exact ⟨⟨d, hEq⟩, by ext; rfl⟩

noncomputable def cellAdjunctionHomeomorphOfEmbeddedCell {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M]
    (c : ClosedCell n → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hopen : IsOpen (embeddedCellInteriorImage c)) :
    CellAdjunctionSpace n (embeddedCellBoundaryMap c hc) ≃ₜ M :=
  (adjunctionHomeomorphUnionImage (cellBoundaryInclusion n)
      (embeddedCellBoundaryMap c hc) c (fun _ => rfl) hc hcont
      (cellBoundary_of_image_mem_embeddedCellComplement c) hopen.isClosed_compl).trans
    ((Homeomorph.setCongr (embeddedCellComplement_union_range c)).trans
      (Homeomorph.Set.univ M))

theorem cellAdjunctionHomeomorphOfEmbeddedCell_lower {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M]
    (c : ClosedCell n → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hopen : IsOpen (embeddedCellInteriorImage c))
    (x : embeddedCellComplement c) :
    cellAdjunctionHomeomorphOfEmbeddedCell c hc hcont hopen
        (adjunctionLower (embeddedCellBoundaryMap c hc) x) = (x : M) := by
  simp only [cellAdjunctionHomeomorphOfEmbeddedCell, Homeomorph.trans_apply,
    Homeomorph.Set.univ_apply]
  exact congrArg Subtype.val
    (adjunctionHomeomorphUnionImage_lower (cellBoundaryInclusion n)
      (embeddedCellBoundaryMap c hc) c (fun _ => rfl) hc hcont
      (cellBoundary_of_image_mem_embeddedCellComplement c) hopen.isClosed_compl x)

noncomputable def cellBoundaryHomeomorphSphere (n : ℕ) :
    CellBoundary n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toFun := fun x => ⟨x, by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.2⟩
  invFun := fun x => ⟨x, by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.2⟩
  left_inv := fun x => Subtype.ext rfl
  right_inv := fun x => Subtype.ext rfl
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val (fun x => by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.2)
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val (fun x => by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.2)

theorem simplyConnectedSpace_cellBoundary_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    SimplyConnectedSpace (CellBoundary n) := by
  have hne : NeZero n := ⟨by omega⟩
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hvnorm : ‖v‖ = 1 := by simp [v]
  have hvne : v ≠ 0 := by
    intro hv
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x ⟨0, by omega⟩) hv
    simp [v] at h0
  have hdim : Module.finrank ℝ ((ℝ ∙ v)ᗮ) = n - 1 :=
    Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin n)) (n := n - 1) (v := v)
      (_i := ⟨by simp; omega⟩) hvne
  have hrank : 1 < Module.rank ℝ ((ℝ ∙ v)ᗮ) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [hdim]; omega)
  have hsphere : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_orthogonal_rank_gt_one
      v hvnorm hrank
  exact (cellBoundaryHomeomorphSphere n).toHomotopyEquiv.simplyConnectedSpace (hY := hsphere)

theorem simplyConnectedSpace_overlap_of_three_le {n : ℕ} (hn : 3 ≤ n)
    {X : Type u} [TopologicalSpace X] (φ : CellBoundary n → X) :
    SimplyConnectedSpace ↑(outer n φ ∩ inner n φ) := by
  let hinterval : ContractibleSpace shellInterval :=
    (convex_Ioo (1 / 3 : ℝ) (2 / 3 : ℝ)).contractibleSpace
      ⟨(1 / 2 : ℝ), by norm_num⟩
  let _ := hinterval
  let e : ↑(outer n φ ∩ inner n φ) ≃ₕ CellBoundary n :=
    (overlapHomeomorphDomain n φ).symm.toHomotopyEquiv |>.trans
      (overlapDomainHomeomorphBoundaryInterval n φ).toHomotopyEquiv |>.trans
        (prodHomotopyEquivLeftOfContractible (CellBoundary n) shellInterval)
  exact e.simplyConnectedSpace (hY := simplyConnectedSpace_cellBoundary_of_three_le hn)


noncomputable def cellBoundaryNorthOfThreeLe {n : ℕ} (hn : 3 ≤ n) : CellBoundary n :=
  ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩

noncomputable def overlapBasepointOfThreeLe {n : ℕ} (hn : 3 ≤ n)
    {X : Type u} [TopologicalSpace X] (φ : CellBoundary n → X) : ↑(outer n φ ∩ inner n φ) :=
  overlapHomeomorphDomain n φ
    (boundaryIntervalToOverlapDomain n φ
      (cellBoundaryNorthOfThreeLe hn, shellMidpoint))

theorem fundamentalGroup_outerInclusion_bijective_at_overlap_of_three_le
    {n : ℕ} (hn : 3 ≤ n) {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (φ : CellBoundary n → X) (hφ : Continuous φ)
    (q₀ : CellAdjunctionSpace n φ) (hq₀ : q₀ ∈ outer n φ ∩ inner n φ) :
    Function.Bijective (FundamentalGroup.map (outerInclusion n φ) ⟨q₀, hq₀.1⟩) := by
  let _ : PathConnectedSpace (outer n φ) := pathConnectedSpace_outer n φ hφ
  let _ : ContractibleSpace (inner n φ) := contractibleSpace_inner n φ
  let _ : SimplyConnectedSpace (inner n φ) := SimplyConnectedSpace.ofContractible _
  let _ : SimplyConnectedSpace ↑(outer n φ ∩ inner n φ) :=
    simplyConnectedSpace_overlap_of_three_le hn φ
  let e := DifferentialGeometry.Topology.VanKampen.fundamentalGroupLeftToAmbientEquivOfSimplyConnected
    (outer n φ) (inner n φ) (isOpen_outer n φ) (isOpen_inner n φ)
      (outer_union_inner n φ) q₀ hq₀
  have heq : (↑e : FundamentalGroup (outer n φ) ⟨q₀, hq₀.1⟩ →*
      FundamentalGroup (CellAdjunctionSpace n φ) q₀) =
      FundamentalGroup.map (outerInclusion n φ) ⟨q₀, hq₀.1⟩ := by
    rw [DifferentialGeometry.Topology.VanKampen.fundamentalGroupLeftToAmbientEquivOfSimplyConnected_toMonoidHom]
    change FundamentalGroup.mapOfEq
      (DifferentialGeometry.Topology.VanKampen.subsetToAmbient (outer n φ))
      (DifferentialGeometry.Topology.VanKampen.leftBasepoint_toAmbient
        (outer n φ) q₀ hq₀.1) = _
    apply MonoidHom.ext
    intro g
    exact eq_of_heq
      (DifferentialGeometry.Topology.VanKampen.fundamentalGroup_mapOfEq_heq_map
        (DifferentialGeometry.Topology.VanKampen.subsetToAmbient (outer n φ))
        ⟨q₀, hq₀.1⟩ q₀
        (DifferentialGeometry.Topology.VanKampen.leftBasepoint_toAmbient
          (outer n φ) q₀ hq₀.1) g)
  rw [← heq]
  exact e.bijective

theorem fundamentalGroup_outerInclusion_bijective_of_three_le
    {n : ℕ} (hn : 3 ≤ n) {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (φ : CellBoundary n → X) (hφ : Continuous φ)
    (q₀ : CellAdjunctionSpace n φ) (hq₀ : q₀ ∈ outer n φ ∩ inner n φ)
    (q : outer n φ) :
    Function.Bijective (FundamentalGroup.map (outerInclusion n φ) q) := by
  let _ : PathConnectedSpace (outer n φ) := pathConnectedSpace_outer n φ hφ
  exact fundamentalGroup_map_bijective_of_pathConnected (outerInclusion n φ)
    q ⟨q₀, hq₀.1⟩
    (fundamentalGroup_outerInclusion_bijective_at_overlap_of_three_le hn φ hφ q₀ hq₀)

theorem fundamentalGroup_outerInclusion_bijective_everywhere_of_three_le
    {n : ℕ} (hn : 3 ≤ n) {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (φ : CellBoundary n → X) (hφ : Continuous φ) (q : outer n φ) :
    Function.Bijective (FundamentalGroup.map (outerInclusion n φ) q) := by
  let q₀ : ↑(outer n φ ∩ inner n φ) := overlapBasepointOfThreeLe hn φ
  exact fundamentalGroup_outerInclusion_bijective_of_three_le hn φ hφ q₀ q₀.2 q

theorem fundamentalGroup_cellAdjunctionLower_bijective_of_three_le
    {n : ℕ} (hn : 3 ≤ n) {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (φ : CellBoundary n → X) (hφ : Continuous φ) (x : X) :
    Function.Bijective
      (FundamentalGroup.map (cellAdjunctionLowerContinuousMap n φ) x) := by
  let k := outerLower n φ
  let j := outerInclusion n φ
  have hlower : cellAdjunctionLowerContinuousMap n φ = j.comp k := by
    ext y
    rfl
  rw [hlower]
  have hmap : FundamentalGroup.map (j.comp k) x =
      (FundamentalGroup.map j (k x)).comp (FundamentalGroup.map k x) := by
    ext g
    exact Path.Homotopic.Quotient.map_comp
  rw [hmap]
  exact (fundamentalGroup_outerInclusion_bijective_everywhere_of_three_le hn φ hφ (k x)).comp
    (fundamentalGroup_outerLower_bijective n φ hφ x)


def embeddedCellComplementInclusion {n : ℕ} {M : Type u} [TopologicalSpace M]
    (c : ClosedCell n → M) : C(embeddedCellComplement c, M) :=
  ⟨Subtype.val, continuous_subtype_val⟩

end EmbeddedCell

open EmbeddedCell

theorem fundamental_group_embedded_cell_complement_inclusion_bijective
    {n : ℕ} (hn : 3 ≤ n) {M : Type u} [TopologicalSpace M] [T2Space M]
    (c : ClosedCell n → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hopen : IsOpen (embeddedCellInteriorImage c))
    [PathConnectedSpace (embeddedCellComplement c)] (x : embeddedCellComplement c) :
    Function.Bijective
      (FundamentalGroup.map (embeddedCellComplementInclusion c) x) := by
  let φ := embeddedCellBoundaryMap c hc
  let l := cellAdjunctionLowerContinuousMap n φ
  let e := cellAdjunctionHomeomorphOfEmbeddedCell c hc hcont hopen
  let emap : C(CellAdjunctionSpace n φ, M) := e
  have hi : embeddedCellComplementInclusion c = emap.comp l := by
    ext y
    exact (cellAdjunctionHomeomorphOfEmbeddedCell_lower c hc hcont hopen y).symm
  rw [hi]
  have hmap : FundamentalGroup.map (emap.comp l) x =
      (FundamentalGroup.map emap (l x)).comp
        (FundamentalGroup.map l x) := by
    ext g
    exact Path.Homotopic.Quotient.map_comp
  rw [hmap]
  have heq : FundamentalGroup.mapOfEq emap rfl =
      FundamentalGroup.map emap (l x) := by
    apply MonoidHom.ext
    intro g
    exact eq_of_heq
      (DifferentialGeometry.Topology.VanKampen.fundamentalGroup_mapOfEq_heq_map
        emap (l x) (emap (l x)) rfl g)
  have he := DifferentialGeometry.Topology.fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.toHomotopyEquiv (l x) (e (l x)) rfl
  change Function.Bijective (FundamentalGroup.mapOfEq emap rfl) at he
  rw [heq] at he
  exact he.comp
    (fundamentalGroup_cellAdjunctionLower_bijective_of_three_le hn φ
      (continuous_embeddedCellBoundaryMap c hc hcont) x)

end DifferentialGeometry.Topology
