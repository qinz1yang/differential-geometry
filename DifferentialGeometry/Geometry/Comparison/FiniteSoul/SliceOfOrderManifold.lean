module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SliceOfOrderTangent

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {k : WithTop ℕ∞} {S : Set M} {d : ℕ}

section SliceChartConstruction

variable (p : S)
variable (chart : PartialDiffeomorph I 𝓘(ℝ, E) M E k)
variable (plane : AffineSubspace ℝ E)
variable (mem_source : p.1 ∈ chart.source)
variable (finrank_direction : Module.finrank ℝ plane.direction = d)
variable (isImage : chart.toPartialEquiv.IsImage S (plane : Set E))

include p chart plane mem_source finrank_direction isImage

namespace SliceChartConstruction

omit p chart mem_source finrank_direction isImage in
def proj : E →L[ℝ] plane.direction := by
  let K := plane.direction
  let K' := Classical.choose K.exists_isCompl
  have hK' : IsCompl K K' := Classical.choose_spec K.exists_isCompl
  exact ⟨K.projectionOnto K' hK', (K.projectionOnto K' hK').continuous_of_finiteDimensional⟩

omit p chart mem_source finrank_direction isImage in
theorem proj_apply (v : E) (hv : v ∈ plane.direction) :
    proj (plane := plane) v = ⟨v, hv⟩ :=
  Submodule.projectionOnto_apply_of_mem_left
    (Classical.choose_spec plane.direction.exists_isCompl) hv

omit p chart mem_source isImage in
def equiv : plane.direction ≃L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simpa using finrank_direction)

omit mem_source isImage in
def forward (x : M) : Fin d → ℝ :=
  equiv (plane := plane) (finrank_direction := finrank_direction) (proj (plane := plane) (chart x - chart p.1))

omit mem_source isImage in
def lift (z : Fin d → ℝ) : E :=
  ((equiv (plane := plane) (finrank_direction := finrank_direction)).symm z : E) + chart p.1

omit mem_source isImage in
def inverse (z : Fin d → ℝ) : M :=
  chart.symm (lift (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) z)

theorem lift_forward (q : S) (hq : q.1 ∈ chart.source) :
    lift (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) (forward (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) q.1) =
      chart q.1 := by
  have hqA : chart q.1 ∈ plane := (PartialEquiv.IsImage.apply_mem_iff isImage hq).2 q.2
  have hpA : chart p.1 ∈ plane := (PartialEquiv.IsImage.apply_mem_iff isImage mem_source).2 p.2
  have hmem : chart q.1 - chart p.1 ∈ plane.direction :=
    plane.vsub_mem_direction hqA hpA
  change ((equiv (plane := plane) (finrank_direction := finrank_direction)).symm
      ((equiv (plane := plane) (finrank_direction := finrank_direction)) (proj (plane := plane) (chart q.1 - chart p.1))) : E) +
      chart p.1 = chart q.1
  rw [(equiv (plane := plane) (finrank_direction := finrank_direction)).symm_apply_apply, proj_apply (plane := plane) _ hmem]
  exact sub_add_cancel _ _

theorem inverse_mem (z : Fin d → ℝ)
    (hz : lift (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) z ∈ chart.target) :
    inverse (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) z ∈ S := by
  apply (PartialEquiv.IsImage.apply_mem_iff isImage (chart.map_target hz)).1
  change chart (chart.symm (lift (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) z)) ∈ plane
  have hright : chart (chart.symm (lift (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) z)) =
      lift (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) z := chart.right_inv hz
  rw [hright]
  exact plane.vadd_mem_of_mem_direction ((equiv (plane := plane) (finrank_direction := finrank_direction)).symm z).2
    ((PartialEquiv.IsImage.apply_mem_iff isImage mem_source).2 p.2)

def subtypeInverse (z : Fin d → ℝ) : S := by
  classical
  exact if hz : lift (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) z ∈ chart.target then
    ⟨inverse (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) z,
      inverse_mem (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage) z hz⟩
  else p

theorem subtypeInverse_val (z : Fin d → ℝ)
    (hz : lift (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) z ∈ chart.target) :
    (subtypeInverse (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage) z).1 =
      inverse (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) z := by
  simp only [subtypeInverse, dite_eq_left hz]

omit mem_source isImage in
theorem lift_contMDiff :
    ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) k (lift (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction)) :=
  (plane.direction.subtypeL.contMDiff.comp
    (equiv (plane := plane) (finrank_direction := finrank_direction)).symm.toContinuousLinearMap.contMDiff).add
    contMDiff_const

omit mem_source isImage in
theorem forward_contMDiffOn :
    ContMDiffOn I 𝓘(ℝ, Fin d → ℝ) k (forward (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction)) chart.source :=
  ((equiv (plane := plane) (finrank_direction := finrank_direction)).toContinuousLinearMap.contMDiff.comp
    (proj (plane := plane)).contMDiff).comp_contMDiffOn
    (chart.contMDiffOn_toFun.sub contMDiffOn_const)

omit mem_source isImage in
theorem inverse_contMDiffOn :
    ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I k (inverse (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction))
      (lift (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) ⁻¹' chart.target) :=
  chart.contMDiffOn_invFun.comp
    (lift_contMDiff (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction)).contMDiffOn (fun _ hz => hz)

def toChart : OpenPartialHomeomorph S (Fin d → ℝ) where
  toFun q := forward (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) q.1
  invFun := subtypeInverse (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage)
  source := {q | q.1 ∈ chart.source}
  target := lift (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) ⁻¹' chart.target
  map_source' q hq := by
    change lift (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) (forward (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) q.1) ∈
      chart.target
    rw [lift_forward (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage) q hq]
    exact chart.map_source hq
  map_target' z hz := by
    change (subtypeInverse (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage) z).1 ∈ chart.source
    rw [subtypeInverse_val (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage) z hz]
    exact chart.map_target hz
  left_inv' q hq := by
    apply Subtype.ext
    have ht : lift (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction)
        (forward (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) q.1) ∈ chart.target := by
      rw [lift_forward (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage) q hq]
      exact chart.map_source hq
    rw [subtypeInverse_val (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage) _ ht]
    change chart.symm (lift (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction)
      (forward (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) q.1)) = q.1
    rw [lift_forward (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage) q hq]
    exact chart.left_inv hq
  right_inv' z hz := by
    rw [subtypeInverse_val (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage) z hz]
    change equiv (plane := plane) (finrank_direction := finrank_direction) (proj (plane := plane)
      (chart (chart.symm (lift (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) z)) - chart p.1)) = z
    have hright : chart (chart.symm (lift (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) z)) =
        lift (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction) z := chart.right_inv hz
    rw [hright]
    change equiv (plane := plane) (finrank_direction := finrank_direction) (proj (plane := plane)
      (((equiv (plane := plane) (finrank_direction := finrank_direction)).symm z : E) + chart p.1 - chart p.1)) = z
    rw [add_sub_cancel_right,
      proj_apply (plane := plane) _ ((equiv (plane := plane) (finrank_direction := finrank_direction)).symm z).2]
    exact (equiv (plane := plane) (finrank_direction := finrank_direction)).apply_symm_apply z
  open_source := chart.open_source.preimage continuous_subtype_val
  open_target := chart.open_target.preimage
    (lift_contMDiff (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction)).continuous
  continuousOn_toFun := (forward_contMDiffOn (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction)).continuousOn.comp
    continuous_subtype_val.continuousOn (fun _ hq => hq)
  continuousOn_invFun := by
    apply _root_.Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (inverse_contMDiffOn (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction)).continuousOn.congr
      (fun z hz => subtypeInverse_val (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage) z hz)

theorem inverse_eqOn :
    EqOn (fun z => ((SliceChartConstruction.toChart (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage)).symm z).1)
      (inverse (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction))
      (SliceChartConstruction.toChart (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage)).target :=
  fun z hz => subtypeInverse_val (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage) z hz

theorem inverse_val_contMDiffOn :
    ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I k
      (fun z => ((SliceChartConstruction.toChart (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage)).symm z).1)
      (SliceChartConstruction.toChart (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage)).target :=
  (inverse_contMDiffOn (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction)).congr
    (inverse_eqOn (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage))

theorem mem_toChart_source :
    p ∈ (SliceChartConstruction.toChart (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage)).source := mem_source

theorem toChart_transition_contDiffOn {q : S}
    (chart' : PartialDiffeomorph I 𝓘(ℝ, E) M E k)
    (plane' : AffineSubspace ℝ E)
    (mem_source' : q.1 ∈ chart'.source)
    (finrank_direction' : Module.finrank ℝ plane'.direction = d)
    (isImage' : chart'.toPartialEquiv.IsImage S (plane' : Set E)) :
    ContDiffOn ℝ k
      ((SliceChartConstruction.toChart (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage)).symm ≫ₕ
        SliceChartConstruction.toChart (p := q) (chart := chart') (plane := plane') (mem_source := mem_source') (finrank_direction := finrank_direction') (isImage := isImage'))
      ((SliceChartConstruction.toChart (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage)).symm ≫ₕ
        SliceChartConstruction.toChart (p := q) (chart := chart') (plane := plane') (mem_source := mem_source') (finrank_direction := finrank_direction') (isImage := isImage')).source := by
  intro z hz
  have hzt : z ∈ (SliceChartConstruction.toChart (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage)).target := hz.1
  have hxs : ((SliceChartConstruction.toChart (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage)).symm z).1 ∈
      chart'.source := hz.2
  have hi := (SliceChartConstruction.inverse_val_contMDiffOn (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage)).contMDiffAt
    ((SliceChartConstruction.toChart (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage)).open_target.mem_nhds hzt)
  have hf := (forward_contMDiffOn (p := q) (chart := chart') (plane := plane') (finrank_direction := finrank_direction')).contMDiffAt
    (chart'.open_source.mem_nhds hxs)
  exact (contMDiffAt_iff_contDiffAt.mp (hf.comp z hi)).contDiffWithinAt

end SliceChartConstruction

end SliceChartConstruction

noncomputable def embeddedSliceChartOfOrder (hS : IsEmbeddedSliceOfOrder I k d S) (p : S) :
    OpenPartialHomeomorph S (Fin d → ℝ) :=
  let h := hS p.1 p.2
  let chart := Classical.choose h
  let hchart := Classical.choose_spec h
  let plane := Classical.choose hchart
  let hplane := Classical.choose_spec hchart
  SliceChartConstruction.toChart (p := p) (chart := chart) (plane := plane)
    (mem_source := hplane.2.1) (finrank_direction := hplane.2.2.1) (isImage := hplane.2.2.2)

private theorem embeddedSliceChartOfOrder_data (hS : IsEmbeddedSliceOfOrder I k d S) (p : S) :
    ∃ (chart : PartialDiffeomorph I 𝓘(ℝ, E) M E k) (plane : AffineSubspace ℝ E)
      (mem_source : p.1 ∈ chart.source)
      (finrank_direction : Module.finrank ℝ plane.direction = d)
      (isImage : chart.toPartialEquiv.IsImage S (plane : Set E)),
      embeddedSliceChartOfOrder hS p =
        SliceChartConstruction.toChart (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage) := by
  unfold embeddedSliceChartOfOrder
  dsimp only
  exact ⟨_, _, _, _, _, rfl⟩

theorem mem_embeddedSliceChartOfOrder_source (hS : IsEmbeddedSliceOfOrder I k d S) (p : S) :
    p ∈ (embeddedSliceChartOfOrder hS p).source := by
  obtain ⟨chart, plane, mem_source, finrank_direction, isImage, hEq⟩ :=
    embeddedSliceChartOfOrder_data hS p
  rw [hEq]
  exact SliceChartConstruction.mem_toChart_source (p := p) (chart := chart)
    (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction)
    (isImage := isImage)

theorem embeddedSliceChartOfOrder_transition_contDiffOn (hS : IsEmbeddedSliceOfOrder I k d S)
    (p q : S) :
    ContDiffOn ℝ k ((embeddedSliceChartOfOrder hS p).symm ≫ₕ embeddedSliceChartOfOrder hS q)
      ((embeddedSliceChartOfOrder hS p).symm ≫ₕ embeddedSliceChartOfOrder hS q).source := by
  obtain ⟨chart, plane, mem_source, finrank_direction, isImage, hEq⟩ :=
    embeddedSliceChartOfOrder_data hS p
  obtain ⟨chart', plane', mem_source', finrank_direction', isImage', hEq'⟩ :=
    embeddedSliceChartOfOrder_data hS q
  rw [hEq, hEq']
  exact SliceChartConstruction.toChart_transition_contDiffOn
    (p := p) (chart := chart) (plane := plane) (mem_source := mem_source)
    (finrank_direction := finrank_direction) (isImage := isImage)
    (q := q) (chart' := chart') (plane' := plane') (mem_source' := mem_source')
    (finrank_direction' := finrank_direction') (isImage' := isImage')




@[reducible] def embeddedSliceChartedSpaceOfOrder (hS : IsEmbeddedSliceOfOrder I k d S) :
    ChartedSpace (Fin d → ℝ) S where
  atlas := Set.range (embeddedSliceChartOfOrder hS)
  chartAt := embeddedSliceChartOfOrder hS
  mem_chart_source := mem_embeddedSliceChartOfOrder_source hS
  chart_mem_atlas p := ⟨p, rfl⟩

theorem embeddedSliceOfOrder_isManifold (hS : IsEmbeddedSliceOfOrder I k d S) :
    let _ := embeddedSliceChartedSpaceOfOrder hS
    IsManifold 𝓘(ℝ, Fin d → ℝ) k S := by
  let _ := embeddedSliceChartedSpaceOfOrder hS
  refine { toHasGroupoid := ?_ }
  refine hasGroupoid_of_pregroupoid (contDiffPregroupoid k 𝓘(ℝ, Fin d → ℝ)) ?_
  intro e e' he he'
  rcases he with ⟨p, rfl⟩
  rcases he' with ⟨q, rfl⟩
  change ContDiffOn ℝ k
    (𝓘(ℝ, Fin d → ℝ) ∘
      ((embeddedSliceChartOfOrder hS p).symm ≫ₕ embeddedSliceChartOfOrder hS q) ∘
      𝓘(ℝ, Fin d → ℝ).symm)
    (𝓘(ℝ, Fin d → ℝ).symm ⁻¹'
      ((embeddedSliceChartOfOrder hS p).symm ≫ₕ embeddedSliceChartOfOrder hS q).source ∩
      Set.range 𝓘(ℝ, Fin d → ℝ))
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, preimage_id_eq, range_id, inter_univ]
  exact embeddedSliceChartOfOrder_transition_contDiffOn hS p q

theorem contMDiff_val_ofOrder (hS : IsEmbeddedSliceOfOrder I k d S) :
    let _ := embeddedSliceChartedSpaceOfOrder hS
    ContMDiff 𝓘(ℝ, Fin d → ℝ) I k (Subtype.val : S → M) := by
  let _ := embeddedSliceChartedSpaceOfOrder hS
  change ContMDiff 𝓘(ℝ, Fin d → ℝ) I k (Subtype.val : S → M)
  intro p
  obtain ⟨chart, plane, mem_source, finrank_direction, isImage, hEq⟩ :=
    embeddedSliceChartOfOrder_data hS p
  have hp : p ∈ (embeddedSliceChartOfOrder hS p).source := by
    rw [hEq]
    exact SliceChartConstruction.mem_toChart_source (p := p) (chart := chart)
      (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction)
      (isImage := isImage)
  have hi : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I k
      (fun z => ((embeddedSliceChartOfOrder hS p).symm z).1)
      (embeddedSliceChartOfOrder hS p).target := by
    rw [hEq]
    exact SliceChartConstruction.inverse_val_contMDiffOn (p := p) (chart := chart)
      (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction)
      (isImage := isImage)
  have hi' := hi.contMDiffAt
    ((embeddedSliceChartOfOrder hS p).open_target.mem_nhds
      ((embeddedSliceChartOfOrder hS p).map_source hp))
  rw [contMDiffAt_iff_source, modelWithCornersSelf_coe, range_id]
  exact hi'.contMDiffWithinAt

theorem contMDiffAt_of_contMDiffAt_val_ofOrder (hS : IsEmbeddedSliceOfOrder I k d S)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {X : Type*} [TopologicalSpace X] [ChartedSpace G X] {m : WithTop ℕ∞} (hm : m ≤ k)
    (f : X → S) {x : X} (hf : ContMDiffAt J I m (fun y => (f y : M)) x) :
    let _ := embeddedSliceChartedSpaceOfOrder hS
    ContMDiffAt J 𝓘(ℝ, Fin d → ℝ) m f x := by
  let _ := embeddedSliceChartedSpaceOfOrder hS
  change ContMDiffAt J 𝓘(ℝ, Fin d → ℝ) m f x
  obtain ⟨chart, plane, mem_source, finrank_direction, isImage, hEq⟩ :=
    embeddedSliceChartOfOrder_data hS (f x)
  have hsm : ContMDiffAt I 𝓘(ℝ, Fin d → ℝ) m
      (SliceChartConstruction.forward (p := f x) (chart := chart) (plane := plane) (finrank_direction := finrank_direction)) (f x).1 :=
    (SliceChartConstruction.forward_contMDiffOn (p := f x) (chart := chart) (plane := plane) (finrank_direction := finrank_direction)).contMDiffAt
      (chart.open_source.mem_nhds mem_source) |>.of_le hm
  rw [contMDiffAt_iff_target]
  refine ⟨_root_.Topology.IsInducing.subtypeVal.continuousAt_iff.2 hf.continuousAt, ?_⟩
  change ContMDiffAt J 𝓘(ℝ, Fin d → ℝ) m
    ((fun y : S => embeddedSliceChartOfOrder hS (f x) y) ∘ f) x
  rw [hEq]
  have h := ContMDiffAt.comp (f := fun y => (f y : M)) x hsm hf
  exact h

theorem contMDiff_corestrict_ofOrder (hS : IsEmbeddedSliceOfOrder I k d S)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {X : Type*} [TopologicalSpace X] [ChartedSpace G X] {m : WithTop ℕ∞} (hm : m ≤ k)
    (f : X → M) (hf : ContMDiff J I m f) (hmem : ∀ x, f x ∈ S) :
    let _ := embeddedSliceChartedSpaceOfOrder hS
    ContMDiff J 𝓘(ℝ, Fin d → ℝ) m (fun x => (⟨f x, hmem x⟩ : S)) :=
  fun x => contMDiffAt_of_contMDiffAt_val_ofOrder hS hm (fun x => (⟨f x, hmem x⟩ : S)) (hf x)

theorem range_mfderiv_val_ofOrder (hk : k ≠ 0) (hS : IsEmbeddedSliceOfOrder I k d S) (p : S) :
    let _ := embeddedSliceChartedSpaceOfOrder hS
    (mfderiv 𝓘(ℝ, Fin d → ℝ) I (Subtype.val : S → M) p).range = sliceTangent I S p.1 := by
  let _ := embeddedSliceChartedSpaceOfOrder hS
  let _ := embeddedSliceOfOrder_isManifold hS
  change (mfderiv 𝓘(ℝ, Fin d → ℝ) I (Subtype.val : S → M) p).range = sliceTangent I S p.1
  obtain ⟨chart, plane, mem_source, finrank_direction, isImage, hEq⟩ :=
    embeddedSliceChartOfOrder_data hS p
  let D := embeddedSliceChartOfOrder hS p
  have hD : D = SliceChartConstruction.toChart (p := p) (chart := chart) (plane := plane) (mem_source := mem_source) (finrank_direction := finrank_direction) (isImage := isImage) :=
    hEq
  let linEquiv := SliceChartConstruction.equiv (plane := plane) (finrank_direction := finrank_direction)
  let Fwd := SliceChartConstruction.forward (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction)
  let Lift := SliceChartConstruction.lift (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction)
  let L : (Fin d → ℝ) →L[ℝ] E :=
    plane.direction.subtypeL.comp linEquiv.symm.toContinuousLinearMap
  let Dc := mfderiv I 𝓘(ℝ, E) chart p.1
  let Di := mfderiv 𝓘(ℝ, Fin d → ℝ) I (Subtype.val : S → M) p
  have hi : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I (Subtype.val : S → M) p :=
    (contMDiff_val_ofOrder hS p).mdifferentiableAt hk
  have hc : MDifferentiableAt I 𝓘(ℝ, E) chart p.1 :=
    chart.mdifferentiableAt hk mem_source
  have hf : MDifferentiableAt I 𝓘(ℝ, Fin d → ℝ) Fwd p.1 :=
    ((SliceChartConstruction.forward_contMDiffOn (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction)).contMDiffAt
      (chart.open_source.mem_nhds mem_source)).mdifferentiableAt hk
  have hα : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
      (fun q : S => Fwd q.1) p = ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
    have hfun : (fun q : S => D q) = fun q : S => Fwd q.1 := by
      rw [hD]
      rfl
    rw [← hfun]
    change mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
      (extChartAt 𝓘(ℝ, Fin d → ℝ) p) p = _
    have : IsManifold 𝓘(ℝ, Fin d → ℝ) 1 S :=
      IsManifold.of_le (n := k) (ENat.one_le_iff_ne_zero_withTop.2 hk)
    exact mfderiv_extChartAt_self
  have hl : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) Lift (Fwd p.1) = L := by
    rw [mfderiv_eq_fderiv]
    exact (L.hasFDerivAt.add_const (chart p.1)).fderiv
  have hpD : p ∈ D.source := by
    rw [hD]
    exact mem_source
  have heq : (fun q : S => chart q.1) =ᶠ[𝓝 p]
      (fun q : S => Lift (Fwd q.1)) := by
    filter_upwards [D.open_source.mem_nhds hpD] with q hq
    have hq' : q.1 ∈ chart.source := by
      rw [hD] at hq
      change q.1 ∈ chart.source at hq
      exact hq
    exact (SliceChartConstruction.lift_forward
      (p := p) (chart := chart) (plane := plane) (mem_source := mem_source)
      (finrank_direction := finrank_direction) (isImage := isImage) q hq').symm
  have hprod : Dc.comp Di = L := by
    have hco : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E)
        (fun q : S => chart q.1) p = Dc.comp Di := mfderiv_comp p hc hi
    have hcl : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E)
        (fun q : S => Lift (Fwd q.1)) p =
        (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) Lift (Fwd p.1)).comp
          (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
            (fun q : S => Fwd q.1) p) :=
      mfderiv_comp p
        ((SliceChartConstruction.lift_contMDiff (p := p) (chart := chart) (plane := plane) (finrank_direction := finrank_direction)).mdifferentiable hk _)
        (hf.comp p hi)
    have hderiv : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E)
        (fun q : S => chart q.1) p =
        mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E)
          (fun q : S => Lift (Fwd q.1)) p := heq.mfderiv_eq
    rw [hco, hcl, hl, hα] at hderiv
    ext v
    exact congrArg (fun f : (Fin d → ℝ) →L[ℝ] E => f v) hderiv
  have hDc : Function.Injective Dc :=
    (chart.isLocalDiffeomorphAt I 𝓘(ℝ, E) k mem_source
      |>.mfderivToContinuousLinearEquiv hk).injective
  rw [sliceTangent_eq_comap_ofOrder hk p.2
    (show FiniteDimensional ℝ plane.direction from inferInstance) mem_source isImage]
  ext v
  change (∃ w, Di w = v) ↔ Dc v ∈ plane.direction
  constructor
  · rintro ⟨w, rfl⟩
    have heval := congrArg (fun f : (Fin d → ℝ) →L[ℝ] E => f w) hprod
    change Dc (Di w) = L w at heval
    rw [heval]
    exact (linEquiv.symm w).2
  · intro hv
    let w : Fin d → ℝ := linEquiv ⟨Dc v, hv⟩
    refine ⟨w, hDc ?_⟩
    have heval := congrArg (fun f : (Fin d → ℝ) →L[ℝ] E => f w) hprod
    change Dc (Di w) = L w at heval
    rw [heval]
    change (linEquiv.symm (linEquiv ⟨Dc v, hv⟩) : E) = Dc v
    rw [linEquiv.symm_apply_apply]

section SliceOfOrderManifoldWrapper
open Function

theorem wsub_input_ofOrder [T2Space M] (hS : IsEmbeddedSliceOfOrder I k d S) (hSc : IsCompact S)
    {n : WithTop ℕ∞} (hn : n ≤ k) :
    let _ := embeddedSliceChartedSpaceOfOrder hS
    IsManifold 𝓘(ℝ, Fin d → ℝ) n S ∧ CompactSpace S ∧ T2Space S ∧
      ContMDiff 𝓘(ℝ, Fin d → ℝ) I n (Subtype.val : S → M) := by
  let _ := embeddedSliceChartedSpaceOfOrder hS
  have : IsManifold 𝓘(ℝ, Fin d → ℝ) k S := embeddedSliceOfOrder_isManifold hS
  exact ⟨IsManifold.of_le hn, isCompact_iff_compactSpace.mp hSc, inferInstance,
    (contMDiff_val_ofOrder hS).of_le hn⟩

theorem injective_mfderiv_val_ofOrder (hk : k ≠ 0) (hS : IsEmbeddedSliceOfOrder I k d S) (p : S) :
    let _ := embeddedSliceChartedSpaceOfOrder hS
    Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I (Subtype.val : S → M) p) := by
  let _ := embeddedSliceChartedSpaceOfOrder hS
  change Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I (Subtype.val : S → M) p)
  set D := mfderiv 𝓘(ℝ, Fin d → ℝ) I (Subtype.val : S → M) p with hD
  have hrange : LinearMap.range D.toLinearMap = sliceTangent I S p.1 :=
    range_mfderiv_val_ofOrder hk hS p
  have hfr : Module.finrank ℝ (LinearMap.range D.toLinearMap) = d := by
    rw [hrange]
    exact finrank_sliceTangent_ofOrder hk hS p.2
  have hsum := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
  have hdom : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin d → ℝ) p) = d := by
    change Module.finrank ℝ (Fin d → ℝ) = d
    simp
  rw [hfr, hdom] at hsum
  have hker : LinearMap.ker D.toLinearMap = ⊥ :=
    Submodule.finrank_eq_zero.1 (by omega)
  exact LinearMap.ker_eq_bot.1 hker

omit [FiniteDimensional ℝ E] in
theorem finrank_sliceTangent_singleton [I.Boundaryless] [IsManifold I ∞ M] (x : M) :
    Module.finrank ℝ (sliceTangent I ({x} : Set M) x) = 0 :=
  finrank_sliceTangent_ofOrder (k := ((1 : ℕ∞) : WithTop ℕ∞)) one_ne_zero
    (IsEmbeddedSliceOfOrder.singleton x) rfl

end SliceOfOrderManifoldWrapper

end DifferentialGeometry.Geometry.FiniteSoul
