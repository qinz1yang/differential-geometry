module

public import Mathlib.Topology.Connected.LocallyConnected
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.Terminal
public import DifferentialGeometry.Geometry.Neck.ScalarDistanceBarrier
public import DifferentialGeometry.Topology.Manifold.ImmersionRange
public import DifferentialGeometry.Topology.ProperMap.HalfCylinder

public section

set_option autoImplicit false
noncomputable section
open Set Manifold Filter
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

theorem isOpen_positive_horn
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    IsOpen (P.horn c e '' (univ ×ˢ Ioi (0 : ℝ))) := by
  let V : TopologicalSpace.Opens DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder :=
    ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩
  have h := Manifold.isOpen_range_of_isSmoothEmbedding
    (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, Module.finrank_prod]) (P.horn_interior_embedding c e)
  have heq : range (fun x : V => P.horn c e x.val) = P.horn c e '' (univ ×ˢ Ioi (0 : ℝ)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  rwa [heq] at h

private theorem horn_properNNReal
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    IsProperMap (fun p : (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) × NNReal => P.horn c e (p.1, p.2)) :=
  (isProperMap_half_cylinder_iff
    (N := DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
    (M := D.slab.terminalRegularOpen) (P.horn c e)).mp (by
      convert P.horn_proper c e using 1)

private theorem horn_injectiveNNReal
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    Function.Injective (fun p : (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) × NNReal => P.horn c e (p.1, p.2)) :=
  injective_prodNNReal_of_injOn_halfCylinder (P.horn c e) (P.horn_injOn c e)

private theorem horn_openNNReal
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    IsOpen ((fun p : (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) × NNReal => P.horn c e (p.1, p.2)) ''
      (univ ×ˢ Ioi (0 : NNReal))) := by
  rw [image_prodNNReal_Ioi_eq_image_prod_Ioi]
  exact P.isOpen_positive_horn c e

theorem isConnected_positive_horn
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    IsConnected (P.horn c e '' (univ ×ˢ Ioi (0 : ℝ))) := by
  have hgen := image_prod_Ioi_eq_connectedComponentIn_compl_image_prod_zero
    (fun p : (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) × NNReal => P.horn c e (p.1, p.2))
    (P.horn_properNNReal c e) (P.horn_injectiveNNReal c e) (P.horn_openNNReal c e)
    DifferentialGeometry.Topology.sphereTwoNorth (t := 1) zero_lt_one
  have hcomponent := hgen.1
  rw [image_prodNNReal_Ioi_eq_image_prod_Ioi] at hcomponent
  have hcomponent' : P.horn c e '' (univ ×ˢ Ioi (0 : ℝ)) =
      connectedComponentIn (range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => P.horn c e (q, 0)))ᶜ
        (P.horn c e (DifferentialGeometry.Topology.sphereTwoNorth, 1)) := by
    simpa using hcomponent
  refine ⟨?_, ?_⟩
  · exact ⟨P.horn c e (DifferentialGeometry.Topology.sphereTwoNorth, 1),
      mem_image_of_mem _ ⟨mem_univ _, by norm_num⟩⟩
  · rw [hcomponent']
    exact isPreconnected_connectedComponentIn
theorem positive_horn_eq_half_range_sdiff_base
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    P.horn c e '' (univ ×ˢ Ioi (0 : ℝ)) =
      (range fun x : HalfNeckCylinder => P.horn c e x.val) \
        range (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => P.horn c e (y, 0)) := by
  let F : (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) × NNReal → D.slab.terminalRegularOpen :=
    fun p => P.horn c e (p.1, p.2)
  have hsdiff := range_sdiff_image_positive_half_cylinder F (P.horn_injectiveNNReal c e)
  dsimp only [F] at hsdiff
  rw [image_prodNNReal_Ioi_eq_image_prod_Ioi,
    range_prodNNReal_eq_range_halfCylinder] at hsdiff
  have hsdiff' : (range fun x : HalfNeckCylinder => P.horn c e x.val) \
      P.horn c e '' (univ ×ˢ Ioi (0 : ℝ)) =
      range (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => P.horn c e (y, 0)) := by
    simpa using hsdiff
  ext x
  constructor
  · rintro ⟨⟨z, u⟩, hu, rfl⟩
    have hu0 : 0 ≤ u := by simpa using le_of_lt hu.2
    have hu_pos : 0 < u := hu.2
    refine ⟨⟨⟨(z, u), hu0⟩, rfl⟩, ?_⟩
    rintro ⟨w, hw⟩
    have hp : (z, u) ∈ univ ×ˢ Ici (0 : ℝ) := ⟨mem_univ z, hu0⟩
    have hq : (w, (0 : ℝ)) ∈ univ ×ˢ Ici (0 : ℝ) := ⟨mem_univ w, by norm_num⟩
    have hzu : (z, u) = (w, 0) := P.horn_injOn c e hp hq hw.symm
    exact (ne_of_gt hu_pos) (by simpa using congrArg Prod.snd hzu)
  · rintro ⟨hxA, hxB⟩
    by_contra hxP
    exact hxB (by rw [← hsdiff']; exact ⟨hxA, hxP⟩)
theorem closure_positive_horn_subset_half_range
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    closure (P.horn c e '' (univ ×ˢ Ioi (0 : ℝ))) ⊆
      range (fun x : HalfNeckCylinder => P.horn c e x.val) := by
  have hgen := image_prod_Ioi_eq_connectedComponentIn_compl_image_prod_zero
    (fun p : (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) × NNReal => P.horn c e (p.1, p.2))
    (P.horn_properNNReal c e) (P.horn_injectiveNNReal c e) (P.horn_openNNReal c e)
    DifferentialGeometry.Topology.sphereTwoNorth (t := 1) zero_lt_one
  have hclosure := hgen.2.1
  rw [image_prodNNReal_Ioi_eq_image_prod_Ioi,
    range_prodNNReal_eq_range_halfCylinder] at hclosure
  rw [hclosure]
theorem positive_horn_eq_connectedComponentIn_compl_base
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) {t : ℝ} (ht : 0 < t) :
    connectedComponentIn (range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => P.horn c e (q,0)))ᶜ
      (P.horn c e (y,t)) = P.horn c e '' (univ ×ˢ Ioi (0 : ℝ)) := by
  have hgen := image_prod_Ioi_eq_connectedComponentIn_compl_image_prod_zero
    (fun p : (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) × NNReal => P.horn c e (p.1, p.2))
    (P.horn_properNNReal c e) (P.horn_injectiveNNReal c e) (P.horn_openNNReal c e)
    y (t := NNReal.mk t ht.le) ht
  have hcomponent := hgen.1
  rw [image_prodNNReal_Ioi_eq_image_prod_Ioi] at hcomponent
  exact hcomponent.symm
theorem closure_positive_horn_eq_half_range
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    closure (P.horn c e '' (univ ×ˢ Ioi (0 : ℝ))) =
      range (fun x : HalfNeckCylinder => P.horn c e x.val) := by
  have hgen := image_prod_Ioi_eq_connectedComponentIn_compl_image_prod_zero
    (fun p : (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) × NNReal => P.horn c e (p.1, p.2))
    (P.horn_properNNReal c e) (P.horn_injectiveNNReal c e) (P.horn_openNNReal c e)
    DifferentialGeometry.Topology.sphereTwoNorth (t := 1) zero_lt_one
  have hclosure := hgen.2.1
  rw [image_prodNNReal_Ioi_eq_image_prod_Ioi,
    range_prodNNReal_eq_range_halfCylinder] at hclosure
  exact hclosure
theorem frontier_positive_horn_eq_base
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    frontier (P.horn c e '' (univ ×ˢ Ioi (0 : ℝ))) =
      range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => P.horn c e (q,0)) := by
  have hgen := image_prod_Ioi_eq_connectedComponentIn_compl_image_prod_zero
    (fun p : (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) × NNReal => P.horn c e (p.1, p.2))
    (P.horn_properNNReal c e) (P.horn_injectiveNNReal c e) (P.horn_openNNReal c e)
    DifferentialGeometry.Topology.sphereTwoNorth (t := 1) zero_lt_one
  have hfrontier := hgen.2.2
  rw [image_prodNNReal_Ioi_eq_image_prod_Ioi] at hfrontier
  exact hfrontier
theorem horn_collar_mem_positive_horn_iff
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × symmetricOpenInterval (P.hornCollar c e).radius) :
    (P.hornCollar c e).toFun x ∈ P.horn c e '' (univ ×ˢ Ioi (0 : ℝ)) ↔ 0 < (x.2 : ℝ) := by
  constructor
  · intro hx
    by_contra hnot
    have hcore := (P.horn_collar_core_side c e x).mpr (le_of_not_gt hnot)
    obtain ⟨z,hz,heq⟩ := hx
    exact P.horn_pos_notMem_core c e z.1 (show 0 < z.2 from hz.2) (heq.symm ▸ hcore)
  · intro hx
    rw [P.horn_collar_eq c e x hx.le]
    exact ⟨(x.1,x.2),⟨mem_univ _,hx⟩,rfl⟩

theorem not_isCompact_closure_positive_horn
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    ¬ IsCompact (closure (P.horn c e '' (univ ×ˢ Ioi (0 : ℝ)))) := by
  intro hcompact
  rw [P.closure_positive_horn_eq_half_range] at hcompact
  obtain ⟨B,hB⟩ := hcompact.bddAbove_image
    (metricScalar_smooth D.terminal.metric).continuous.continuousOn
  obtain ⟨r,hr⟩ := P.horn_scalar_diverges c e B
  let t := max r 0 + 1
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hrt : r ≤ t := (le_max_left r 0).trans (le_add_of_nonneg_right zero_le_one)
  have hx : P.horn c e (DifferentialGeometry.Topology.sphereTwoNorth,t) ∈
      range (fun x : HalfNeckCylinder => P.horn c e x.val) :=
    ⟨⟨(DifferentialGeometry.Topology.sphereTwoNorth,t),ht⟩,rfl⟩
  exact (not_lt_of_ge (hB (mem_image_of_mem _ hx))) (hr _ _ hrt)

theorem horn_collar_mem_complement_component_iff
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) {t : ℝ} (ht : 0 < t)
    (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × symmetricOpenInterval (P.hornCollar c e).radius) :
    (P.hornCollar c e).toFun x ∈
        connectedComponentIn (range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => P.horn c e (q,0)))ᶜ
          (P.horn c e (y,t)) ↔ 0 < (x.2 : ℝ) := by
  rw [P.positive_horn_eq_connectedComponentIn_compl_base c e y ht]
  exact P.horn_collar_mem_positive_horn_iff c e x

theorem eventually_scaled_distance_to_horn_base_gt_of_base_necks
    (D : ℕ → OneStepIncoming.{u}) {eps Lambda : ℝ}
    (P : ∀ i, TerminalCorePresentation (D i) eps Lambda)
    (c : ∀ i, ConnectedComponents (D i).slab.terminalRegularOpen)
    (e : ∀ i, (P i).hornIndex (c i))
    (x p : ∀ i, (D i).slab.terminalRegularOpen)
    (N : ∀ i, Geometry.Neck.SpatialNeck (D i).terminal.metric (1 / 156000) (p i))
    (level : ℕ → ℝ) (hlevel : ∀ i, |level i| ≤ 3)
    (hbase : ∀ i y, (P i).horn (c i) (e i) (y, 0) = (N i).map (y, level i))
    {B : ℝ} (hB : 0 < B)
    (hscalar : ∀ i, metricScalarAt (D i).terminal.metric (p i) ≤ B)
    (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i)
    (hQeq : ∀ i, Q i = metricScalarAt (D i).terminal.metric (x i))
    (hQlim : Tendsto Q atTop atTop) (R : ℝ) :
    ∀ᶠ i in atTop, ∀ y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2,
      ENNReal.ofReal R < riemannianEDistOf
        (scaleMetric (Q i) (hQ i) (D i).terminal.metric) (x i)
        ((P i).horn (c i) (e i) (y, 0)) := by
  have h := Geometry.Neck.eventually_scaled_ball_disjoint_spatial_neck_sphere
    (fun i => (D i).terminal.metric) p x le_rfl hB N level
    (fun i => (hlevel i).trans (by norm_num)) hscalar Q hQ hQeq hQlim R
  filter_upwards [h] with i hi y
  apply lt_of_not_ge
  intro hnear
  exact disjoint_left.mp hi hnear ⟨y, (hbase i y).symm⟩

theorem eventually_scaled_closedBall_subset_positive_horn_of_base_necks
    (D : ℕ → OneStepIncoming.{u}) {eps Lambda : ℝ}
    (P : ∀ i, TerminalCorePresentation (D i) eps Lambda)
    (c : ∀ i, ConnectedComponents (D i).slab.terminalRegularOpen)
    (e : ∀ i, (P i).hornIndex (c i))
    (x p : ∀ i, (D i).slab.terminalRegularOpen)
    (hx : ∀ i, x i ∈ (P i).horn (c i) (e i) '' (univ ×ˢ Ioi (0 : ℝ)))
    (N : ∀ i, Geometry.Neck.SpatialNeck (D i).terminal.metric (1 / 156000) (p i))
    (level : ℕ → ℝ) (hlevel : ∀ i, |level i| ≤ 3)
    (hbase : ∀ i y, (P i).horn (c i) (e i) (y, 0) = (N i).map (y, level i))
    {B : ℝ} (hB : 0 < B)
    (hscalar : ∀ i, metricScalarAt (D i).terminal.metric (p i) ≤ B)
    (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i)
    (hQeq : ∀ i, Q i = metricScalarAt (D i).terminal.metric (x i))
    (hQlim : Tendsto Q atTop atTop) (R : ℝ) :
    ∀ᶠ i in atTop,
      riemannianClosedBallOf (scaleMetric (Q i) (hQ i) (D i).terminal.metric) (x i) R ⊆
        (P i).horn (c i) (e i) '' (univ ×ˢ Ioi (0 : ℝ)) := by
  have hfront (i : ℕ) : frontier ((P i).horn (c i) (e i) '' (univ ×ˢ Ioi (0 : ℝ))) =
      range (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (N i).map (y, level i)) := by
    rw [(P i).frontier_positive_horn_eq_base]
    exact congrArg range (funext (hbase i))
  have h := Geometry.Neck.eventually_scaled_closedBall_subset_of_spatial_neck_frontier
    (fun i => (D i).terminal.metric) p x le_rfl hB N level
    (fun i => (hlevel i).trans (by norm_num)) hscalar
    (fun i => (P i).horn (c i) (e i) '' (univ ×ˢ Ioi (0 : ℝ)))
    (fun i => (P i).isOpen_positive_horn (c i) (e i) |>.interior_eq |>.symm ▸ hx i)
    hfront Q hQ hQeq hQlim R
  exact h.mono fun i hi => by rwa [(P i).isOpen_positive_horn (c i) (e i) |>.interior_eq] at hi

end DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation
