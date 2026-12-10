module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.TerminalCoreTruncation
public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.NeckChartSideSeparation
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Embedding
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingComposition
public import DifferentialGeometry.Topology.Connected.FiniteCover
public import DifferentialGeometry.Topology.Homotopy.LoopModel

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace TerminalCorePresentation
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

theorem exists_scalar_upper_core
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component) :
    ∃ C : ℝ, ∀ x ∈ P.core c, metricScalarAt D.terminal.metric x ≤ C := by
  obtain ⟨C, hC⟩ := (P.core_isCompact c hc).bddAbove_image
    (metricScalar_smooth D.terminal.metric).continuous.continuousOn
  exact ⟨C, fun x hx => hC (mem_image_of_mem _ hx)⟩

theorem neckCentralDomain_subset_horn_of_scalar_high
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    (e : P.hornIndex c) {δ : ℝ} {k : ℕ}
    (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck D.terminal.metric δ k)
    (hk : 2 ≤ k) (hδ : δ ≤ 1 / 2)
    (hcenter : N.center ∈ hornHalfRange P c e)
    (C : ℝ) (hC : ∀ x ∈ P.core c, metricScalarAt D.terminal.metric x ≤ C)
    (hhigh : C < (1 - 4323 * δ) * N.scale) :
    N.chart '' DifferentialGeometry.Geometry.Neck.StaticCap.neckCentralDomain δ ⊆ hornHalfRange P c e := by
  let z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ := ⟨(N.sphereMark, 0), by
    change -δ⁻¹ - 1 < 0 ∧ 0 < δ⁻¹ + 1
    constructor <;> linarith [inv_pos.mpr N.delta_pos]⟩
  have hz : z ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckCentralDomain δ := by
    change -δ⁻¹ < 0 ∧ 0 < δ⁻¹
    constructor <;> linarith [inv_pos.mpr N.delta_pos]
  have hmark : N.chart z = N.center := N.marked
  let S := N.chart '' DifferentialGeometry.Geometry.Neck.StaticCap.neckCentralDomain δ
  have hS : IsPreconnected S :=
    (DifferentialGeometry.Geometry.Neck.isPreconnected_neckCentralDomain δ).image _
      N.chart.continuous.continuousOn
  have hne : S.Nonempty := ⟨N.chart z, ⟨z, hz, rfl⟩⟩
  have hcenterS : N.center ∈ S := hmark ▸ mem_image_of_mem N.chart hz
  have hcenterc : ConnectedComponents.mk N.center = c := by
    have hmem : N.center ∈ P.core c ∪ ⋃ e, hornHalfRange P c e :=
      Or.inr (mem_iUnion.mpr ⟨e, hcenter⟩)
    change N.center ∈ P.core c ∪ ⋃ e, range (fun p : HalfNeckCylinder => P.horn c e p.val) at hmem
    rw [← P.horn_covers_component c hc] at hmem
    exact hmem
  have hcomp : ∀ y ∈ S, ConnectedComponents.mk y = c := by
    intro y hy
    exact (ConnectedComponents.coe_eq_coe'.mpr
      (hS.subset_connectedComponent hcenterS hy)).trans hcenterc
  have hcore : ∀ y ∈ S, y ∉ P.core c := by
    rintro y ⟨q, hq, rfl⟩ hy
    have hratio := (abs_le.mp (N.abs_scalar_ratio_sub_one_le hk hδ q ⟨hq.1.le, hq.2.le⟩)).1
    have hlower : (1 - 4323 * δ) * N.scale ≤ metricScalarAt D.terminal.metric (N.chart q) :=
      (le_div_iff₀ N.scale_pos).mp (by linarith)
    exact (not_lt_of_ge (hlower.trans (hC _ hy))) hhigh
  let X := S
  let F : P.hornIndex c → Set X := fun e' =>
    {x : X | x.1 ∈ Set.range fun p : HalfNeckCylinder => P.horn c e' p.1}
  let C : Set X := (⋃ e', F e')ᶜ
  let _ : PreconnectedSpace X := Subtype.preconnectedSpace hS
  let _ : Nonempty X := ⟨⟨Classical.choose hne, Classical.choose_spec hne⟩⟩
  have hFclosed : ∀ e', IsClosed (F e') := by
    intro e'
    change IsClosed (Subtype.val ⁻¹' Set.range fun p : HalfNeckCylinder => P.horn c e' p.1)
    exact (P.horn_proper c e').isClosed_range.preimage continuous_subtype_val
  have hFdisj : Pairwise fun e' e'' => Disjoint (F e') (F e'') := by
    intro e' e'' he'
    rw [Set.disjoint_left]
    rintro x hx hx'
    exact (P.horn_range_disjoint c e' e'' he').le_bot ⟨hx, hx'⟩
  have hcover : (⋃ e', F e') = Cᶜ := by ext x; simp [C]
  have hSC : (univ : Set X) ⊆ Cᶜ := by
    intro x _
    rw [← hcover]
    have hmk : ConnectedComponents.mk x.1 = c := hcomp x.1 x.2
    have hy : x.1 ∈ ({y : ↥D.slab.terminalRegularOpen | ConnectedComponents.mk y = c} : Set _) :=
      hmk
    rw [P.horn_covers_component c hc] at hy
    rcases hy with hcore' | hhorn
    · exact absurd hcore' (hcore x.1 x.2)
    · obtain ⟨e₀, he₀⟩ := mem_iUnion.mp hhorn
      exact mem_iUnion.mpr ⟨e₀, he₀⟩
  let _ : Finite (P.hornIndex c) := P.hornIndex_finite c
  let _ : Nonempty (P.hornIndex c) := ⟨e⟩
  obtain ⟨e', he'⟩ :=
    DifferentialGeometry.Topology.IsPreconnected.subset_of_finite_disjoint_closed_cover
      hFclosed hFdisj hcover isPreconnected_univ ⟨⟨Classical.choose hne, Classical.choose_spec hne⟩,
        mem_univ _⟩ hSC
  have hee : S ⊆ hornHalfRange P c e' := by
    intro y hy
    exact he' (mem_univ ⟨y, hy⟩)
  have heq : e' = e := P.hornHalfRange_unique (hee hcenterS) hcenter
  exact heq ▸ hee

end TerminalCorePresentation

end DifferentialGeometry.RicciFlow.Surgery.Contract

end

set_option autoImplicit false
noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def positiveHornDomain : Opens DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder :=
  ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩

def neckCentralOpen (δ : ℝ) : Opens DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder :=
  ⟨univ ×ˢ Ioo (-δ⁻¹) δ⁻¹, isOpen_univ.prod isOpen_Ioo⟩

theorem neckCentralOpen_le_buffer (δ : ℝ) : neckCentralOpen δ ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ := by
  rintro x ⟨_, hx⟩
  change -δ⁻¹ - 1 < x.2 ∧ x.2 < δ⁻¹ + 1
  constructor <;> linarith [hx.1, hx.2]

namespace TerminalCorePresentation
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

def positiveHornMap (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    positiveHornDomain → D.slab.terminalRegularOpen := fun q => P.horn c e q.val

theorem positiveHornMap_local (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel Background.ThreeModel ∞ (P.positiveHornMap c e) :=
  isLocalDiffeomorph_of_injective_mfderiv _ (P.horn_interior_embedding c e).contMDiff
    (fun q => injective_mfderiv_of_isImmersionAt _ _ _ q
      ((P.horn_interior_embedding c e).isImmersion.isImmersionAt q)) (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])

def positiveHornDiffeomorph (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    positiveHornDomain ≃ₘ⟮DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel, Background.ThreeModel⟯ (P.positiveHornMap_local c e).image :=
  diffeomorphOntoImage (P.positiveHornMap c e) (P.positiveHornMap_local c e)
    (P.horn_interior_embedding c e).isEmbedding.injective

theorem neckCentralOpen_mem_positiveHorn_image
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    (e : P.hornIndex c) {δ : ℝ} {k : ℕ}
    (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck D.terminal.metric δ k)
    (hk : 2 ≤ k) (hδ : δ ≤ 1 / 2) (hcenter : N.center ∈ hornHalfRange P c e)
    (C : ℝ) (hC : ∀ x ∈ P.core c, metricScalarAt D.terminal.metric x ≤ C)
    (hhigh : C < (1 - 4323 * δ) * N.scale) (q : neckCentralOpen δ) :
    N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q) ∈ (P.positiveHornMap_local c e).image := by
  let z := Opens.inclusion (neckCentralOpen_le_buffer δ) q
  have hz : z ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckCentralDomain δ := q.property.2
  have hmem := P.neckCentralDomain_subset_horn_of_scalar_high c hc e N hk hδ hcenter C hC hhigh
    (mem_image_of_mem N.chart hz)
  obtain ⟨p, hp⟩ := hmem
  have hcore : N.chart z ∉ P.core c := by
    intro hcore
    have hratio := (abs_le.mp (N.abs_scalar_ratio_sub_one_le hk hδ z ⟨hz.1.le, hz.2.le⟩)).1
    have hlower : (1 - 4323 * δ) * N.scale ≤ metricScalarAt D.terminal.metric (N.chart z) :=
      (le_div_iff₀ N.scale_pos).mp (by linarith)
    exact (not_lt_of_ge (hlower.trans (hC _ hcore))) hhigh
  have hpos : 0 < p.val.2 := by
    by_contra hn
    have hzero : p.val.2 = 0 := le_antisymm (le_of_not_gt hn) p.property
    have hp0 : P.horn c e p.val ∈ P.core c := by
      convert P.horn_base_mem_core c e p.val.1 using 1
      exact congrArg (P.horn c e) (Prod.ext rfl hzero)
    exact hcore (hp ▸ hp0)
  exact ⟨⟨p.val, mem_univ _, hpos⟩, hp⟩

theorem exists_neck_coordinates_in_horn
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    (e : P.hornIndex c) {δ : ℝ} {k : ℕ}
    (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck D.terminal.metric δ k)
    (hk : 2 ≤ k) (hδ : δ ≤ 1 / 2) (hcenter : N.center ∈ hornHalfRange P c e)
    (C : ℝ) (hC : ∀ x ∈ P.core c, metricScalarAt D.terminal.metric x ≤ C)
    (hhigh : C < (1 - 4323 * δ) * N.scale) :
    ∃ Θ : neckCentralOpen δ → positiveHornDomain,
      IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ Θ ∧
      ∀ q : neckCentralOpen δ,
        P.horn c e (Θ q).val = N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q) := by
  let F : neckCentralOpen δ → (P.positiveHornMap_local c e).image :=
    fun q => ⟨N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q),
      P.neckCentralOpen_mem_positiveHorn_image c hc e N hk hδ hcenter C hC hhigh q⟩
  let Θ := (P.positiveHornDiffeomorph c e).symm ∘ F
  have hinc : IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞
      (Opens.inclusion (neckCentralOpen_le_buffer δ)) := by
    apply isSmoothEmbedding_intoOpen DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
    exact IsSmoothEmbedding.of_opens (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (neckCentralOpen δ)
  have hcomp : IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel Background.ThreeModel ∞
      ((N.chart : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → D.slab.terminalRegularOpen) ∘ Opens.inclusion (neckCentralOpen_le_buffer δ)) :=
    IsSmoothEmbedding.comp N.chart_smooth hinc (by simp)
  have hF : IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel Background.ThreeModel ∞ F :=
    isSmoothEmbedding_intoOpen DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel Background.ThreeModel _ F hcomp
  have hΘ : IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ Θ :=
    IsSmoothEmbedding.comp (Topology.Manifold.diffeomorph_isSmoothEmbedding (P.positiveHornDiffeomorph c e).symm) hF (by simp)
  refine ⟨Θ, hΘ, ?_⟩
  intro q
  exact Equiv.apply_ofInjective_symm (P.horn_interior_embedding c e).isEmbedding.injective (F q)

end TerminalCorePresentation

end DifferentialGeometry.RicciFlow.Surgery.Contract

end

set_option autoImplicit false
noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

theorem exists_scale_threshold_neck_coordinates_beyond_depth
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    (e : P.hornIndex c) (r : ℝ) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ {δ : ℝ} {k : ℕ}
      (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck D.terminal.metric δ k),
      2 ≤ k → δ ≤ 1 / 8646 → N.center ∈ hornHalfRange P c e → Q < N.scale →
      ∃ Θ : neckCentralOpen δ → positiveHornDomain,
        IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ Θ ∧
        (∀ q : neckCentralOpen δ,
          P.horn c e (Θ q).val = N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q)) ∧
        ∀ q : neckCentralOpen δ, r < (Θ q).val.2 := by
  let K := P.truncatedCore c (fun _ => max r 0)
  obtain ⟨C, hC⟩ := (P.truncatedCore_isCompact c hc (fun _ => max r 0)).bddAbove_image
    (metricScalar_smooth D.terminal.metric).continuous.continuousOn
  let Q := 2 * (max C 0 + 1)
  refine ⟨Q, by dsimp only [Q]; positivity, ?_⟩
  intro δ k N hk hδ hcenter hscale
  have hδhalf : δ ≤ 1 / 2 := hδ.trans (by norm_num)
  have hfactor : (1 / 2 : ℝ) ≤ 1 - 4323 * δ := by linarith
  have hhigh : C < (1 - 4323 * δ) * N.scale := by
    have hC0 : C ≤ max C 0 := le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_right hfactor N.scale_pos.le
    change 2 * (max C 0 + 1) < N.scale at hscale
    linarith
  have hcore : ∀ x ∈ P.core c, metricScalarAt D.terminal.metric x ≤ C :=
    fun x hx => hC (mem_image_of_mem _ (Or.inl hx))
  obtain ⟨Θ, hΘ, heq⟩ := P.exists_neck_coordinates_in_horn c hc e N hk hδhalf hcenter C hcore hhigh
  refine ⟨Θ, hΘ, heq, ?_⟩
  intro q
  by_contra hnot
  have hqr : (Θ q).val.2 ≤ max r 0 := (le_of_not_gt hnot).trans (le_max_left _ _)
  have hxK : P.horn c e (Θ q).val ∈ K :=
    Or.inr (mem_iUnion.mpr ⟨e, (Θ q).val, ⟨mem_univ _, (Θ q).property.2.le, hqr⟩, rfl⟩)
  have hscalar : metricScalarAt D.terminal.metric
      (N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q)) ≤ C := by
    rw [← heq q]
    exact hC (mem_image_of_mem _ hxK)
  have hratio := (abs_le.mp (N.abs_scalar_ratio_sub_one_le hk hδhalf
    (Opens.inclusion (neckCentralOpen_le_buffer δ) q) ⟨q.property.2.1.le, q.property.2.2.le⟩)).1
  have hlower : (1 - 4323 * δ) * N.scale ≤ metricScalarAt D.terminal.metric
      (N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q)) :=
    (le_div_iff₀ N.scale_pos).mp (by linarith)
  exact (not_lt_of_ge (hlower.trans hscalar)) hhigh

end DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation

end
