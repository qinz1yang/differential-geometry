module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.InitialTerminalRegionFrontier
public import DifferentialGeometry.Topology.ThreeManifold.SphericalRegionExterior
public import DifferentialGeometry.Topology.Connected.CoverBySides
public import DifferentialGeometry.Topology.Manifold.InteriorImage
public import DifferentialGeometry.Topology.SphereSeparation.NormalChartHalves
public import DifferentialGeometry.Topology.ThreeManifold.SphereSeparation
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransitionInstance
public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.TerminalRegionSublevel

public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Contract.InitialTerminalRegion
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (R : InitialTerminalRegion D ε Λ)

theorem core_eq_component_of_isEmpty_boundary (c : {c // c ∈ R.component})
    [IsEmpty (R.core c).Boundary] :
    (Subtype.val ⁻¹' (R.core c).region : Set D.slab.terminalRegularOpen) =
      {x | ConnectedComponents.mk x = c.val} := by
  have hregion : (R.core c).region = (R.core c).interiorImage := by
    simpa only [iUnion_of_empty, union_empty] using
      (R.core c).region_eq_interiorImage_union_spheres
  have hopen : IsOpen (R.core c).region := hregion ▸ (R.core c).isOpen_interiorImage
  have hclopen : IsClopen (Subtype.val ⁻¹' (R.core c).region :
      Set D.slab.terminalRegularOpen) :=
    ⟨(R.core c).compact.isClosed.preimage continuous_subtype_val,
      hopen.preimage continuous_subtype_val⟩
  obtain ⟨y, hyc, hyR⟩ := (R.component_iff_meets_low c.val).mp c.property
  have hy : y.val ∈ (R.core c).region :=
    interior_subset (R.low_mem_interior c y hyc hyR)
  ext x
  constructor
  · intro hx
    exact R.core_component c ⟨x.val, hx⟩
  · intro hx
    apply hclopen.connectedComponent_subset hy
    exact ConnectedComponents.coe_eq_coe'.mp (hx.trans hyc.symm)

theorem exists_terminalCorePresentation_of_isEmpty_boundary
    (hboundary : ∀ c : {c // c ∈ R.component}, IsEmpty (R.core c).Boundary) :
    ∃ P : TerminalCorePresentation D ε Λ,
      P.component = R.component ∧ P.coreRadius = R.coreRadius ∧
      (∀ c (hc : c ∈ R.component), P.core c =
        (Subtype.val ⁻¹' (R.core ⟨c, hc⟩).region : Set D.slab.terminalRegularOpen)) ∧
      ∀ c, IsEmpty (P.hornIndex c) := by
  classical
  let core : ConnectedComponents D.slab.terminalRegularOpen → Set D.slab.terminalRegularOpen :=
    fun c => if hc : c ∈ R.component then Subtype.val ⁻¹' (R.core ⟨c, hc⟩).region else ∅
  have hcore (c) (hc : c ∈ R.component) : core c =
      (Subtype.val ⁻¹' (R.core ⟨c, hc⟩).region : Set D.slab.terminalRegularOpen) := by
    simp only [core, dite_eq_left hc]
  have hempty (c) (hc : c ∉ R.component) : core c = ∅ := by
    simp only [core, dite_eq_right hc]
  have hcomp (c) (hc : c ∈ R.component) :
      core c = {x | ConnectedComponents.mk x = c} := by
    let _ := hboundary ⟨c, hc⟩
    exact (hcore c hc).trans (R.core_eq_component_of_isEmpty_boundary ⟨c, hc⟩)
  have hopen (c) : IsOpen (core c) := by
    by_cases hc : c ∈ R.component
    · rw [hcore c hc]
      let _ := hboundary ⟨c, hc⟩
      have heq : (R.core ⟨c, hc⟩).region = (R.core ⟨c, hc⟩).interiorImage := by
        simpa only [iUnion_of_empty, union_empty] using
          (R.core ⟨c, hc⟩).region_eq_interiorImage_union_spheres
      rw [heq]
      exact (R.core ⟨c, hc⟩).isOpen_interiorImage.preimage continuous_subtype_val
    · rw [hempty c hc]
      exact isOpen_empty
  have hcompact (c) (hc : c ∈ R.component) : IsCompact (core c) := by
    rw [_root_.Topology.IsEmbedding.isCompact_iff
      (_root_.Topology.IsEmbedding.subtypeVal (p := fun y => y ∈ D.slab.terminalRegularOpen))]
    have himage : Subtype.val '' core c = (R.core ⟨c, hc⟩).region := by
      rw [hcore c hc]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, R.core_terminal ⟨c, hc⟩ hx⟩, hx, rfl⟩
    rw [himage]
    exact (R.core ⟨c, hc⟩).compact
  have hconnected (c) (hc : c ∈ R.component) : IsConnected (core c) := by
    obtain ⟨x, hx, _⟩ := (R.component_iff_meets_low c).mp hc
    have heq : core c = connectedComponent x := by
      rw [hcomp c hc]
      ext y
      exact ⟨fun hy => ConnectedComponents.coe_eq_coe'.mp (hy.trans hx.symm),
        fun hy => (ConnectedComponents.coe_eq_coe'.mpr hy).trans hx⟩
    rw [heq]
    exact isConnected_connectedComponent
  have hinterior (c) :
      let _ := DifferentialGeometry.Topology.ThreeManifold.Surgery.subsetChartedSpace (core c) (hopen c)
      (Subtype.val : core c → D.slab.terminalRegularOpen) ''
        (𝓡∂ 3).interior (core c) = interior (core c) := by
    let _ := DifferentialGeometry.Topology.ThreeManifold.Surgery.subsetChartedSpace (core c) (hopen c)
    have hb := DifferentialGeometry.Topology.ThreeManifold.Surgery.subset_boundary_eq_empty (core c) (hopen c)
    have hi : (𝓡∂ 3).interior (core c) = (univ : Set (core c)) := by
      simpa only [hb, union_empty] using
        (ModelWithCorners.interior_union_boundary_eq_univ (I := 𝓡∂ 3) (M := core c))
    change (Subtype.val : core c → D.slab.terminalRegularOpen) '' (𝓡∂ 3).interior (core c) = interior (core c)
    rw [hi, image_univ, Subtype.range_coe, (hopen c).interior_eq]
  have hfrontier (c) (hc : c ∈ R.component) : frontier (core c) = ∅ :=
    IsClopen.frontier_eq ⟨(hcompact c hc).isClosed, hopen c⟩
  let P : TerminalCorePresentation D ε Λ :=
    { epsilon_pos := R.epsilon_pos
      Lambda_ge_one := R.Lambda_ge_one
      coreRadius := R.coreRadius
      coreRadius_pos := R.coreRadius_pos
      coreRadius_eq := R.coreRadius_eq
      component := R.component
      component_finite := R.component_finite
      core := core
      core_isCompact := hcompact
      core_isConnected := hconnected
      core_empty := hempty
      coreCharts := fun c _ => DifferentialGeometry.Topology.ThreeManifold.Surgery.subsetChartedSpace (core c) (hopen c)
      core_smooth := fun c _ => DifferentialGeometry.Topology.ThreeManifold.Surgery.subsetIsManifold (core c) (hopen c)
      core_induced := fun c _ => DifferentialGeometry.Topology.ThreeManifold.Surgery.subset_inclusion_isSmoothEmbedding (core c) (hopen c)
      core_interior_eq := fun c _ => hinterior c
      core_boundary_eq := fun c hc => by
        rw [DifferentialGeometry.Topology.ThreeManifold.Surgery.subset_boundary_eq_empty (core c) (hopen c), image_empty, hfrontier c hc]
      component_iff_meets_low := R.component_iff_meets_low
      low_mem_interior_core := fun c hc x hx _ => by
        rw [(hopen c).interior_eq, hcomp c hc]
        exact hx
      hornIndex := fun _ => PEmpty
      hornIndex_finite := fun _ => inferInstance
      hornIndex_empty := fun _ _ => inferInstance
      horn := fun _ e => isEmptyElim e
      horn_smooth := fun _ e => isEmptyElim e
      horn_interior_embedding := fun _ e => isEmptyElim e
      horn_injOn := fun _ e => isEmptyElim e
      horn_proper := fun _ e => isEmptyElim e
      horn_range_disjoint := fun _ e => isEmptyElim e
      horn_meets_core := fun _ e => isEmptyElim e
      horn_base_covers_boundary := fun c hc => by
        rw [iUnion_of_empty, hfrontier c hc]
      hornCollar := fun _ e => isEmptyElim e
      horn_collar_core_side := fun _ e => isEmptyElim e
      horn_collar_eq := fun _ e => isEmptyElim e
      horn_covers_component := fun c hc => by
        rw [iUnion_of_empty, union_empty, hcomp c hc]
      horn_scalar_large := fun _ e => isEmptyElim e
      horn_base_scalar := fun _ e => isEmptyElim e
      horn_scalar_diverges := fun _ e => isEmptyElim e
      horn_spatial_neck := fun _ e => isEmptyElim e }
  exact ⟨P, rfl, rfl, hcore, fun _ => inferInstance⟩

end DifferentialGeometry.RicciFlow.Surgery.Contract.InitialTerminalRegion
noncomputable section
open Set Manifold
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Surgery.Contract
universe u

open DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

private theorem exists_initialTerminalRegion_of_component_regions
    (D : OneStepIncoming.{u}) {ε r δ : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1)
    (hr : 0 < r) (hradius : r = D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime)
    (hnoncompact : ∀ y : D.slab.terminalRegularOpen,
      metricScalarAt D.terminal.metric y ≤ (r ^ 2)⁻¹ →
      ¬ IsCompact (connectedComponent y) →
      ∃ B : ℝ, (r ^ 2)⁻¹ < B ∧ ∃ S : DifferentialGeometry.Topology.ThreeManifold.SmoothSphericalRegion D.stage,
        ∃ (F : TerminalNeckFrontier D S ε)
          (v : S.Boundary → D.slab.terminalRegularOpen)
          (neck : ∀ b, Geometry.Neck.SpatialNeck D.terminal.metric δ (v b)),
          (∀ b, F.chart b = (neck b).cylindricalChart ∧ |F.level b| ≤ 3) ∧
        S.region ⊆ Subtype.val '' connectedComponent y ∧
        (∀ x : D.slab.terminalRegularOpen, x ∈ connectedComponent y →
          metricScalarAt D.terminal.metric x ≤ (r ^ 2)⁻¹ → x.val ∈ interior S.region) ∧
        ∀ x : D.slab.terminalRegularOpen, x.val ∈ S.region →
          metricScalarAt D.terminal.metric x ≤ B) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ (R : InitialTerminalRegion D ε Λ)
      (v : ∀ c : {c // c ∈ R.component}, (R.core c).Boundary → D.slab.terminalRegularOpen)
      (neck : ∀ c b, Geometry.Neck.SpatialNeck D.terminal.metric δ (v c b)),
      ∀ c b, (R.neckFrontier c).chart b = (neck c b).cylindricalChart ∧
        |(R.neckFrontier c).level b| ≤ 3 := by
  classical
  let component : Set (ConnectedComponents D.slab.terminalRegularOpen) :=
    {c | ∃ x : D.slab.terminalRegularOpen,
      ConnectedComponents.mk x = c ∧ metricScalarAt D.terminal.metric x ≤ (r ^ 2)⁻¹}
  have hcomponent_finite : component.Finite :=
    D.terminal.finite_components_meeting_scalar_sublevel ((r ^ 2)⁻¹)
  let _ : Finite {c // c ∈ component} := hcomponent_finite.to_subtype
  have hrep (c : {c // c ∈ component}) :
      ∃ x : D.slab.terminalRegularOpen,
        ConnectedComponents.mk x = c.1 ∧ metricScalarAt D.terminal.metric x ≤ (r ^ 2)⁻¹ := c.2
  choose rep hrep_component hrep_low using hrep
  have hcore (c : {c // c ∈ component}) :
      ∃ (S : DifferentialGeometry.Topology.ThreeManifold.SmoothSphericalRegion D.stage)
        (ht : S.region ⊆ D.slab.terminalRegularRegion) (B : ℝ), 1 ≤ B ∧
        (∀ x : S.region,
          ConnectedComponents.mk (⟨x.1, ht x.2⟩ : D.slab.terminalRegularOpen) = c.1) ∧
        (∀ x : D.slab.terminalRegularOpen, ConnectedComponents.mk x = c.1 →
          metricScalarAt D.terminal.metric x ≤ (r ^ 2)⁻¹ → x.val ∈ interior S.region) ∧
        ∃ (F : TerminalNeckFrontier D S ε)
          (v : S.Boundary → D.slab.terminalRegularOpen)
          (neck : ∀ b, Geometry.Neck.SpatialNeck D.terminal.metric δ (v b)),
          (∀ b, F.chart b = (neck b).cylindricalChart ∧ |F.level b| ≤ 3) ∧
        ∀ (b : S.Boundary) (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2),
          metricScalarAt D.terminal.metric ⟨(S.sphere b z).1, ht (S.sphere b z).2⟩ ≤
            B * (r ^ 2)⁻¹ := by
    by_cases hc : IsCompact (connectedComponent (rep c))
    · obtain ⟨S, hregion, hboundary, hinterior⟩ :=
        exists_smoothSphericalRegion_of_isCompact_connectedComponent (rep c) hc
      have ht : S.region ⊆ D.slab.terminalRegularRegion := by
        rintro x hx
        rw [hregion] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact y.property
      let _ : IsEmpty S.Boundary := hboundary
      have hneck : TerminalNeckFrontier D S ε := by
        refine {
          chart := fun b => isEmptyElim b
          level := fun b => isEmptyElim b
          level_mem := fun b => isEmptyElim b
          chart_domain := fun b y t ht => isEmptyElim b
          boundary_eq := fun b y hy => isEmptyElim b
          metric_close := ?_
          collar := fun b => isEmptyElim b
          collarSign := fun b => isEmptyElim b
          collar_sign_unit := fun b => isEmptyElim b
          collar_chart := fun b => isEmptyElim b
          collar_region := fun b => isEmptyElim b }
        exact ⟨ε / 2, by linarith, fun b => isEmptyElim b⟩
      refine ⟨S, ht, 1, le_rfl, ?_, ?_, hneck, (fun b => isEmptyElim b),
        (fun b => isEmptyElim b), (fun b => isEmptyElim b), (fun b => isEmptyElim b)⟩
      · intro x
        have hximage : x.1 ∈ Subtype.val '' connectedComponent (rep c) := hregion ▸ x.2
        obtain ⟨y, hy, hxy⟩ := hximage
        have hxy' : (⟨x.1, ht x.2⟩ : D.slab.terminalRegularOpen) = y :=
          Subtype.ext hxy.symm
        rw [hxy']
        exact (ConnectedComponents.coe_eq_coe'.mpr hy).trans (hrep_component c)
      · intro x hx _
        apply DifferentialGeometry.Topology.ThreeManifold.SmoothSphericalRegion.interiorImage_subset_interior S
        rw [hinterior]
        exact ⟨x, ConnectedComponents.coe_eq_coe'.mp (hx.trans (hrep_component c).symm), rfl⟩
    · obtain ⟨B, hB, S, F, v, neck, hpreserved, hregion, hlow, hscalar⟩ :=
        hnoncompact (rep c) (hrep_low c) hc
      have ht : S.region ⊆ D.slab.terminalRegularRegion := by
        rintro x hx
        obtain ⟨y, hy, rfl⟩ := hregion hx
        exact y.property
      refine ⟨S, ht, max 1 (B * r ^ 2), le_max_left _ _, ?_, ?_, F, v, neck,
        hpreserved, ?_⟩
      · intro x
        obtain ⟨y, hy, hxy⟩ := hregion x.2
        have hxy' : (⟨x.1, ht x.2⟩ : D.slab.terminalRegularOpen) = y :=
          Subtype.ext hxy.symm
        rw [hxy']
        exact (ConnectedComponents.coe_eq_coe'.mpr hy).trans (hrep_component c)
      · intro x hx hxlow
        exact hlow x (ConnectedComponents.coe_eq_coe'.mp (hx.trans (hrep_component c).symm)) hxlow
      · intro b z
        apply (hscalar ⟨(S.sphere b z).1, ht (S.sphere b z).2⟩ (S.sphere b z).2).trans
        calc
          B = (B * r ^ 2) * (r ^ 2)⁻¹ := by field_simp
          _ ≤ max 1 (B * r ^ 2) * (r ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (sq_nonneg r))
  choose core hcore_terminal bound hbound_ge_one hcore_component hlow_mem_interior
    neckFrontier point neck hpreserved hbound using hcore
  obtain ⟨Λ, hΛ, hΛbound⟩ := DifferentialGeometry.Analysis.Calculus.exists_one_le_forall_le_of_finite bound hbound_ge_one
  refine ⟨Λ, hΛ, {
    epsilon_pos := hε
    epsilon_lt_one := hε1
    Lambda_ge_one := hΛ
    coreRadius := r
    coreRadius_pos := hr
    coreRadius_eq := hradius
    component := component
    component_finite := hcomponent_finite
    component_iff_meets_low := by intro c; rfl
    core := core
    core_terminal := hcore_terminal
    core_component := hcore_component
    low_mem_interior := hlow_mem_interior
    neckFrontier := neckFrontier
    boundary_scalar := ?_ }, point, neck, hpreserved⟩
  intro c b z
  exact (hbound c b z).trans
    (mul_le_mul_of_nonneg_right (hΛbound c) (inv_nonneg.mpr (sq_nonneg r)))

theorem exists_initialTerminalRegion_with_spatial_necks (D : OneStepIncoming.{u}) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ δ Λ : ℝ, 0 < δ ∧ δ < ε ∧ 1 ≤ Λ ∧ ∃ (R : InitialTerminalRegion D ε Λ)
      (v : ∀ c : {c // c ∈ R.component}, (R.core c).Boundary → D.slab.terminalRegularOpen)
      (neck : ∀ c b, Geometry.Neck.SpatialNeck D.terminal.metric δ (v c b)),
      ∀ c b, (R.neckFrontier c).chart b = (neck c b).cylindricalChart ∧
        |(R.neckFrontier c).level b| ≤ 3 := by
  have ht : 0 ≤ D.endTime := D.startTime_nonneg.trans D.startTime_lt_endTime.le
  let r := D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime
  have hr : 0 < r :=
    mul_pos (D.parameters.delta_pos _ ht) (D.parameters.neckRadius_pos _ ht)
  obtain ⟨δ, hδ, hδε, hregion⟩ :=
    exists_smoothSphericalRegion_covering_scalar_sublevel_with_spatial_necks D hε
  obtain ⟨Λ, hΛ, R, v, neck, hpreserved⟩ :=
    exists_initialTerminalRegion_of_component_regions D hε hε1 hr rfl
      (hregion ((r ^ 2)⁻¹) (inv_pos.mpr (pow_pos hr 2)))
  exact ⟨δ, Λ, hδ, hδε, hΛ, R, v, neck, hpreserved⟩

theorem exists_initialTerminalRegion (D : OneStepIncoming.{u}) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ Nonempty (InitialTerminalRegion D ε Λ) := by
  obtain ⟨_, Λ, _, _, hΛ, R, _⟩ := exists_initialTerminalRegion_with_spatial_necks D hε hε1
  exact ⟨Λ, hΛ, ⟨R⟩⟩

end DifferentialGeometry.RicciFlow.Surgery.Contract
end
