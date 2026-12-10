module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.BallSource
public import DifferentialGeometry.Topology.ThreeManifold.CapCoreAbsorption
public import DifferentialGeometry.Topology.ThreeManifold.ProjectiveCapSphereFilling
public import DifferentialGeometry.Topology.ThreeManifold.SphereInsideBall
public import DifferentialGeometry.Topology.ThreeManifold.CapFrontier
public import DifferentialGeometry.Topology.ThreeManifold.CylindricalCoreCapping
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingSpatialNeck
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StoppedCapCuttingSide
public import DifferentialGeometry.Topology.ThreeManifold.CutCapIncidence
public import DifferentialGeometry.Topology.ThreeManifold.CutCapUncutCappingRealization
public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapRegionStructure
public import DifferentialGeometry.Topology.ThreeManifold.CapCoverClassification
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MiddleSphereSliceSmoothEmbedding
public import DifferentialGeometry.Topology.Connected.BoundaryCollarComponent
public import DifferentialGeometry.Topology.ThreeManifold.CoreComponentGeometry
public import DifferentialGeometry.Topology.ThreeManifold.NestedBallRecapping
public import DifferentialGeometry.Topology.ThreeManifold.SphericalBoundaryBallHoles
public import DifferentialGeometry.Topology.ThreeManifold.SphericalBoundaryProjectiveHoles
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PuncturedCapClassification
public import DifferentialGeometry.Topology.ThreeManifold.SphericalCapping
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StoppedCapCuttingSide
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBall
public import DifferentialGeometry.Geometry.Neck.SpatialCylindricalChart
public import DifferentialGeometry.Geometry.Neck.StaticSlabCapture
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactCanonicalCover
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DiscardedCanonicalCoverage
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalSpatialCanonicalAlternatives
public import DifferentialGeometry.Geometry.Neck.CompactCapClassification
public import DifferentialGeometry.Geometry.Curvature.Metric.PoincareStandardGeometricFrontier
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactCanonicalCover

@[expose] public section

section

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood (positive_component_restrictOpen)
open DifferentialGeometry.Geometry.Curvature (diffeomorphOfPartialDiffeomorphUniv)

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Topology

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Metric (riemannianEDistOf_ball_subset_of_le_frontier_distance)
open DifferentialGeometry.Geometry.Curvature.RicciRestriction (metricScalarAt_restrictOpen)

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M} {eps C1 C2 : ℝ} {x : M}

theorem SpatialCanonicalWitness.exists_capCore_with_neck_frontier
    (W : SpatialCanonicalWitness g eps C1 C2 x) (hchart : W.capTubeHasNeckChart eps)
    (cap : SpatialLocalCap g eps x W.domain.carrier)
    (hdepth : ∀ z ∈ cap.tube,
      10000 / Real.sqrt (metricScalarAt g x) ≤ metricDistance g x z)
    (htag : W.alternative = SpatialCanonicalAlternative.cap cap hdepth) :
    ∃ (V : CompactDomain M) (v : M) (nk : SpatialNeck g eps v),
      Nonempty (CapCore V.carrier) ∧
      V.carrier = cap.core.carrier ∪ cap.tubeMap '' (univ ×ˢ Icc (0 : ℝ) (1 / 2)) ∧
      x ∈ interior V.carrier ∧ V.carrier ⊆ W.domain.carrier ∧
      frontier V.carrier = range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q, 1 / 2)) ∧
      (∀ z, nk.map z = cap.tubeMap z) ∧
      riemannianBallOf g x (1000 / Real.sqrt (metricScalarAt g x)) ⊆ interior V.carrier := by
  obtain ⟨v, nk, hmap⟩ := hchart cap hdepth htag
  obtain ⟨V, hV, hxV, hVU, hVfront⟩ :=
    Perelman.CanonicalNeighborhood.SpatialLocalCap.exists_truncated_compactDomain cap
      (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
  have hmodel : Nonempty (CapCore V.carrier) := by
    rw [hV]
    exact Perelman.CanonicalNeighborhood.SpatialLocalCap.nonempty_capCore_truncated_core cap
      (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
  refine ⟨V, v, nk, hmodel, hV, hxV, hVU, ?_, fun z => (hmap z).symm, ?_⟩
  · rw [hVfront]
    congr 1
    funext q
    exact hmap _
  · have hcore : cap.core.carrier ⊆ V.carrier := by rw [hV]; exact subset_union_left
    have hball := riemannianEDistOf_ball_subset_of_le_frontier_distance g cap.center_inside
      (r := ENNReal.ofReal (10000 / Real.sqrt (metricScalarAt g x))) (by
        intro z hz
        have hztube : z ∈ cap.tube := (cap.overlap_eq.symm ▸ hz).2
        exact (ENNReal.ofReal_le_ofReal (hdepth z hztube)).trans ENNReal.ofReal_toReal_le)
    intro z hz
    apply interior_mono hcore (hball ?_)
    exact hz.trans_le (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)))

theorem SpatialCanonicalWitness.exists_capCore_on_connectedComponent
    (U : TopologicalSpace.Opens M) (xU : U)
    (hU : (U : Set M) = connectedComponent (xU : M))
    (W : SpatialCanonicalWitness g eps C1 C2 (xU : M)) (hchart : W.capTubeHasNeckChart eps)
    (cap : SpatialLocalCap g eps (xU : M) W.domain.carrier)
    (hdepth : ∀ z ∈ cap.tube,
      10000 / Real.sqrt (metricScalarAt g (xU : M)) ≤ metricDistance g (xU : M) z)
    (htag : W.alternative = SpatialCanonicalAlternative.cap cap hdepth) :
    ∃ (K : CompactDomain U) (v : U) (nk : SpatialNeck (g.restrictOpen U) eps v),
      Nonempty (CapCore K.carrier) ∧
      frontier K.carrier = range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q, 1 / 2)) ∧
      riemannianBallOf (g.restrictOpen U) xU
        (1000 / Real.sqrt (metricScalarAt (g.restrictOpen U) xU)) ⊆ interior K.carrier := by
  obtain ⟨K, v, nk, hmodel, hK, hxK, _, hfront, hmap, hballM⟩ :=
    Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.exists_capCore_with_neck_frontier W hchart cap hdepth htag
  have hKU : K.carrier ⊆ U := by
    rw [hU]
    exact K.connected.subset_connectedComponent (interior_subset hxK)
  have hvK : v ∈ K.carrier := by
    rw [← nk.center_eq, hmap, hK]
    exact Or.inr ⟨(nk.center, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
  have hcapture : nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆ U := by
    rw [hU]
    have hvc : v ∈ connectedComponent (xU : M) := by
      have hvU : v ∈ (U : Set M) := hKU hvK
      rwa [hU] at hvU
    rw [connectedComponent_eq hvc]
    exact nk.controlled_range_subset_connectedComponent
  obtain ⟨hvU', nkU, _, hmapU, _, _, hscalarU⟩ := nk.exists_restrict_target U hcapture
  have hhalf (q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) : (q, (1 / 2 : ℝ)) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    have hinv : (1 : ℝ) < eps⁻¹ := (one_lt_inv₀ W.eps_pos).mpr W.eps_lt_one
    exact ⟨mem_univ _, by constructor <;> linarith⟩
  refine ⟨K.restrictOpen U hKU, ⟨v, hvU'⟩, nkU, hmodel.some.nonempty_preimage_open U hKU,
    ?_, ?_⟩
  · rw [K.frontier_restrictOpen_carrier U hKU, hfront]
    ext y
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q, Subtype.ext ((hmapU (q, 1 / 2) (hhalf q)).trans hq)⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q, (hmapU (q, 1 / 2) (hhalf q)).symm⟩
  · intro z hz
    rw [K.interior_restrictOpen_carrier U hKU]
    apply hballM
    change riemannianEDistOf (g.restrictOpen U) xU z <
      ENNReal.ofReal (1000 / Real.sqrt (metricScalarAt (g.restrictOpen U) xU)) at hz
    rw [hscalarU] at hz
    exact (riemannianEDistOf_le_restrictOpen g U xU z).trans_lt hz

def SpatialRoundComponent.restrictOpen (U : TopologicalSpace.Opens M) (x : U)
    (R : SpatialRoundComponent g eps (x : M) (U : Set M)) :
    SpatialRoundComponent (g.restrictOpen U) eps x univ := by
  letI := R.topology
  letI := R.charted
  letI := R.smooth
  letI := R.t2
  letI := R.compact
  letI := R.connected
  let i := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := CapCore.ThreeSpaceModel) U ⟨x⟩
  have hitarget : i.target = (U : Set M) := U.openPartialHomeomorphSubtypeCoe_target ⟨x⟩
  have hmap (z : R.Z) : R.map z ∈ U := by
    change (R.map z : M) ∈ (U : Set M)
    have hz : R.map z ∈ R.map.target :=
      R.map.map_source (by rw [R.source_eq]; exact mem_univ z)
    simpa only [R.target_eq] using hz
  let F := R.map.trans i.symm
  have hsource : F.source = univ := by
    ext z
    rw [show F.source = R.map.source ∩ R.map ⁻¹' i.target from rfl, R.source_eq]
    simp only [hitarget, mem_inter_iff, mem_univ, true_and, mem_preimage]
    exact iff_true_intro (hmap z)
  have htarget : F.target = univ := by
    ext z
    change (z ∈ i.source ∧ i z ∈ R.map.target) ↔ z ∈ (univ : Set U)
    rw [R.target_eq]
    exact iff_true_intro ⟨mem_univ z, z.property⟩
  have hval (z : R.Z) : (F z : M) = R.map z := by
    change (i.symm (R.map z) : M) = R.map z
    apply i.right_inv'
    rw [hitarget]
    exact hmap z
  have hdf (z : R.Z) : mfderiv CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel F z = mfderiv CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel R.map z := by
    have heq : (fun y => (F y : M)) = (R.map : R.Z → M) := funext hval
    rw [← DifferentialGeometry.mfderiv_subtypeVal_comp, heq]
  have hscalar : metricScalarAt (g.restrictOpen U) x = metricScalarAt g (x : M) :=
    metricScalarAt_restrictOpen g U x
  have hQ : 0 < metricScalarAt (g.restrictOpen U) x := hscalar.symm ▸ R.Q_pos
  have hinner (z : R.Z) (v w : TangentSpace CapCore.ThreeSpaceModel (F z)) :
      (g.restrictOpen U).inner (F z) v w = g.inner (R.map z) v w := by
    rw [SmoothRiemannianMetric.restrictOpen_inner, hval]
  refine {
    Z := R.Z
    topology := R.topology
    charted := R.charted
    smooth := R.smooth
    t2 := R.t2
    compact := R.compact
    connected := R.connected
    metric := R.metric
    p := R.p
    scalar_one := R.scalar_one
    constant_curvature := R.constant_curvature
    map := F
    source_eq := hsource
    target_eq := htarget
    center_eq := ?_
    Q_pos := hQ
    comparison := ?_
    metric_bounds := ?_ }
  · apply Subtype.ext
    exact (hval R.p).trans R.center_eq
  · refine {
      pullback := R.comparison.pullback
      pullback_eq := ?_
      jet := R.comparison.jet
      jet_zero := R.comparison.jet_zero
      jet_succ := R.comparison.jet_succ
      equivalence := R.comparison.equivalence
      close := R.comparison.close }
    intro s z hz v
    rw [R.comparison.pullback_eq s z hz v]
    simp only [scaleMetric_inner, hscalar, hinner, hdf]
    rfl
  · intro z v
    rw [hscalar, hinner, hdf]
    exact R.metric_bounds z v

theorem SpatialCanonicalWitness.spatial_cap_or_whole_on_connectedComponent_of_not_spatial_neck
    (U : TopologicalSpace.Opens M) (xU : U)
    (hU : (U : Set M) = connectedComponent (xU : M))
    (W : SpatialCanonicalWitness g eps C1 C2 (xU : M)) (hchart : W.capTubeHasNeckChart eps)
    (hx : ¬ Nonempty (SpatialNeck (g.restrictOpen U) eps xU)) :
    Nonempty (PositiveComponent (M := U) univ) ∨
      Nonempty (SpatialRoundComponent (g.restrictOpen U) eps xU univ) ∨
      ∃ (K : CompactDomain U) (v : U) (nk : SpatialNeck (g.restrictOpen U) eps v) (a : ℝ),
        0 < metricScalarAt (g.restrictOpen U) xU ∧ Nonempty (CapCore K.carrier) ∧
        |a| ≤ 4 ∧ frontier K.carrier = range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q, a)) ∧
        riemannianBallOf (g.restrictOpen U) xU
          (1000 / Real.sqrt (metricScalarAt (g.restrictOpen U) xU)) ⊆ interior K.carrier := by
  cases htag : W.alternative with
  | neck data =>
    have hcapture : data.neck.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆ U := by
      rw [hU]
      exact data.neck.controlled_range_subset_connectedComponent
    exact (hx ⟨data.neck.restrictOpen hcapture⟩).elim
  | positive whole data sec =>
    have hdom : W.domain.carrier = (U : Set M) := whole.trans hU.symm
    exact Or.inl (positive_component_restrictOpen (hdom ▸ data))
  | round whole data =>
    have hdom : W.domain.carrier = (U : Set M) := whole.trans hU.symm
    exact Or.inr (Or.inl ⟨SpatialRoundComponent.restrictOpen U xU (hdom ▸ data)⟩)
  | cap data depth =>
    obtain ⟨K, v, nk, hmodel, hfront, hball⟩ :=
      Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.exists_capCore_on_connectedComponent U xU hU W hchart
        data depth htag
    refine Or.inr (Or.inr ⟨K, v, nk, 1 / 2, ?_, hmodel, by norm_num, hfront, hball⟩)
    rw [metricScalarAt_restrictOpen]
    exact W.Q_pos

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

theorem admitsConstantPositiveSectionalCurvature_of_spatialRoundComponent
    (M : ConnectedClosedOrientedManifold.{u} 3) {g : SmoothRiemannianMetric ThreeManifold.CapCore.ThreeSpaceModel M.Carrier}
    {eps : ℝ} {x : M.Carrier} (R : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialRoundComponent g eps x univ) :
    admitsConstantPositiveSectionalCurvature (I := ThreeManifold.CapCore.ThreeSpaceModel) (M := M.Carrier) := by
  let _ : TopologicalSpace R.Z := R.topology
  let _ : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace R.Z := R.charted
  let _ : IsManifold ThreeManifold.CapCore.ThreeSpaceModel ∞ R.Z := R.smooth
  let _ : T2Space R.Z := R.t2
  let _ : CompactSpace R.Z := R.compact
  let _ : ConnectedSpace R.Z := R.connected
  have hZ : constantPositiveSectionalCurvatureMetric R.metric := by
    apply (constantPositiveSectionalCurvatureMetric_iff (I := ThreeManifold.CapCore.ThreeSpaceModel) R.metric).2
    refine ⟨1 / 6, by norm_num, fun z v w hLI => ?_⟩
    have hvec : (fun i : Fin 4 => ![v, w, w, v] i) = vec4 v w w v := by
      funext i
      fin_cases i <;> rfl
    rw [Riemann.sectionalCurvature_eq_metricRm04StandardAt_div,
      metricRm04StandardAt_apply, ← hvec, R.constant_curvature z v w]
    have hden : 0 < R.metric.inner z v v * R.metric.inner z w w - (R.metric.inner z v w) ^ 2 := by
      simpa only [Riemann.sectionalCurvatureDenominator_def]
        using Riemann.sectionalCurvatureDenominator_pos_of_linearIndependent
          (I := ThreeManifold.CapCore.ThreeSpaceModel) (M := R.Z) R.metric z v w hLI
    field_simp [ne_of_gt hden]
  exact ⟨DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric R.metric
      (diffeomorphOfPartialDiffeomorphUniv R.map R.source_eq R.target_eq).symm,
    constantPositiveSectionalCurvatureMetric_pullback R.metric hZ
      (diffeomorphOfPartialDiffeomorphUniv R.map R.source_eq R.target_eq).symm⟩

theorem exists_compact_component_spatial_poincareStandard_tolerance :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ (M : ClosedOrientedManifold.{u} 3) (g : SmoothRiemannianMetric ThreeManifold.CapCore.ThreeSpaceModel M.Carrier)
        (c : ConnectedComponents M.Carrier) (C1 C2 : ℝ)
        (W : ∀ x : (M.component c).Carrier, DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x.val),
        (∀ x, (W x).capTubeHasNeckChart eps) →
          isPoincareStandard (M.component c).Carrier := by
  obtain ⟨eta, heta, hclass⟩ := Geometry.Neck.exists_compact_spatial_poincareStandard_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M g c C1 C2 W hchart
  let U := M.componentOpen c
  apply hclass eps heps (M.component c) (g.restrictOpen U)
  intro x hx
  let xU : U := ⟨x.val, x.property⟩
  let _ : CompactSpace U := (M.component c).compact
  have hU : (U : Set M.Carrier) = connectedComponent (xU : M.Carrier) := by
    change M.componentSet c = connectedComponent (xU : M.Carrier)
    rw [← xU.property, ClosedOrientedManifold.componentSet_mk]
  rcases DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.spatial_cap_or_whole_on_connectedComponent_of_not_spatial_neck
      U xU hU (W x) (hchart x) hx with hp | hr | hc
  · exact Or.inl hp
  · exact Or.inr (Or.inl
      (admitsConstantPositiveSectionalCurvature_of_spatialRoundComponent (M.component c) hr.some))
  · exact Or.inr (Or.inr hc)

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology

universe u

theorem exists_component_poincareStandard_tolerance_of_spatiallyCanonical :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ (P : OrientedThreeStage.{u}) (a s : ℝ) (G : P.IncomingSlab a s)
        (g : G.TerminalLimitMetric) (C1 C2 q R : ℝ),
      0 < q → q < R →
      G.SpatiallyCanonicalBefore eps C1 C2 q s →
      ∀ Ctime : ℝ≥0, G.DerivativeBoundBefore Ctime q s →
      ∀ c : ConnectedComponents P.Carrier,
        (∀ x : G.terminalRegularOpen, ConnectedComponents.mk x.val = c →
          R < metricScalarAt g.metric x) →
        isPoincareStandard (P.toClosedOrientedManifold.component c).Carrier := by
  obtain ⟨eta, heta, hclass⟩ := RicciFlow.Surgery.Topology.exists_compact_component_spatial_poincareStandard_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps P a s G g C1 C2 q R hq hqR hcanonical Ctime hbound c hterminal
  obtain ⟨Phi, hPhi, hpinch⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      G.lt G.flow G.equation (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  obtain ⟨d, hd, hhigh⟩ := g.eventually_scalar_gt_on_closed_set hq hbound hPhi hpinch
    (P.componentOpen_isClosed c) hqR hterminal
  obtain ⟨t, ht⟩ := exists_between hd.2
  have htime : t ∈ Ioo a s := ⟨hd.1.trans_lt ht.1, ht.2⟩
  choose W hchart using fun x : (P.toClosedOrientedManifold.component c).Carrier =>
    hcanonical x.val t htime (hhigh t ht x.val x.property)
  exact hclass eps heps P.toClosedOrientedManifold (G.flow.metric t) c C1 C2 W hchart

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
end
end

set_option autoImplicit false
noncomputable section
open Set Manifold Filter
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord

open DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord (exists_retained_coreComponent_subset_interior_of_closedBand_subset)

universe u

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

include G in
theorem exists_late_spatiallyCanonical_on_discarded_core
    {eps C1 C2 Q : ℝ} {Ctime : ℝ≥0} (hQ : 0 < Q)
    (hcanonical : (H.event i).incoming.SpatiallyCanonicalBefore eps C1 C2 Q (H.time i.succ))
    (hbound : (H.event i).incoming.DerivativeBoundBefore Ctime Q (H.time i.succ))
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : PhiAlmostNonnegative (H.event i).incoming.flow
      (Ico (H.time i.castSucc) (H.time i.succ)) Phi)
    (hprotected : Q < ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹) :
    ∃ d ∈ Ico (H.time i.castSucc) (H.time i.succ),
      ∀ t ∈ Ioo d (H.time i.succ),
        ∀ z : (H.event i).transition.trace.tubes.core,
          z ∉ (H.event i).transition.trace.retainedCore →
            Q < (H.event i).incoming.flow.scalar t z.val ∧
              ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((H.event i).incoming.flow.metric t)
                eps C1 C2 z.val, W.capTubeHasNeckChart eps := by
  let _ := (H.event i).transition.core_compact
  let F := Subtype.val '' (H.event i).transition.trace.retainedCoreᶜ
  have hF : IsCompact F :=
    (H.event i).transition.trace.isClopen_retainedCore.compl.isClosed.isCompact.image
      continuous_subtype_val
  have hlow : ∀ x : (H.event i).incoming.terminalRegularOpen,
      x.val ∈ F → ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ <
        metricScalarAt (H.event i).terminal.metric x := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hx
    have hxcore : x.val ∈ (H.event i).transition.trace.tubes.core := hzx ▸ z.property
    apply G.scalar_gt_protected_of_not_mem_retainedCore x hxcore
    exact (Subtype.ext hzx : z = ⟨x.val, hxcore⟩) ▸ hz
  obtain ⟨d, hd, hhigh⟩ := (H.event i).terminal.eventually_scalar_gt_on_closed_set
    hQ hbound hPhi hpinch hF.isClosed hprotected hlow
  refine ⟨d, hd, ?_⟩
  intro t ht z hz
  have h := hhigh t ht z.val ⟨z, hz, rfl⟩
  exact ⟨h, hcanonical z.val t ⟨hd.1.trans_lt ht.1, ht.2⟩ h⟩

include G in
theorem exists_late_not_closedBand_subset_spatialWitness_domain_of_cutting_scale
    {C : ℝ} (hC : 1 ≤ C)
    (hscale : ∀ j, C ^ 2 * ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ <
      (G.neck j).scale) :
    ∃ d ∈ Ico (H.time i.castSucc) (H.time i.succ),
      ∀ t ∈ Ioo d (H.time i.succ), ∀ (eps C1 C2 : ℝ), C2 ≤ C →
        ∀ (x : (H.stage i.castSucc).Carrier)
          (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((H.event i).incoming.flow.metric t) eps C1 C2 x),
          ∀ K ⊆ W.domain.carrier,
            frontier K ⊆ Subtype.val '' (H.event i).transition.trace.retainedCoreᶜ →
            ∀ j : (H.event i).transition.trace.tubes.Index,
              ¬ (H.event i).transition.trace.tubes.tube j ''
                {q : ThreeManifold.TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1} ⊆ K := by
  classical
  let A := ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hmarg (j : (H.event i).transition.trace.tubes.Index) :
      ∀ᶠ η : ℝ in 𝓝 (0 : ℝ), C ^ 2 * (A + η) < (G.neck j).scale := by
    have ht : Tendsto (fun η : ℝ => C ^ 2 * (A + η)) (𝓝 0) (𝓝 (C ^ 2 * A)) := by
      have ht₀ := (tendsto_const_nhds (x := A)).add (tendsto_id (x := (𝓝 (0 : ℝ))))
      have ht₁ := ht₀.const_mul (C ^ 2)
      simpa only [id_eq, add_zero] using ht₁
    exact ht.eventually_lt_const (hscale j)
  have hall : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      ∀ j, C ^ 2 * (A + η) < (G.neck j).scale :=
    (eventually_all.mpr hmarg).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, hηscale, hη⟩ := (hall.and self_mem_nhdsWithin).exists
  have hηpos : 0 < η := hη
  obtain ⟨d₀, hd₀, hanchors⟩ := G.exists_late_retained_component_scalar_anchors hηpos
  have hseed (j : (H.event i).transition.trace.tubes.Index) :
      ∀ᶠ t in 𝓝[<] H.time i.succ,
        C ^ 2 * (A + η) < (H.event i).incoming.flow.scalar t (G.neck j).center.val := by
    have hh : Tendsto (fun t => metricScalarAt ((H.event i).incoming.flow.metric t)
        (G.neck j).center.val) (𝓝[<] H.time i.succ) (𝓝 (G.neck j).scale) := by
      simpa only [(G.neck j).scale_scalar] using
        (H.event i).terminal.tendsto_metricScalarAt (G.neck j).center
    exact hh.eventually_const_lt (hηscale j)
  obtain ⟨d₁, hd₁, hseeds⟩ :=
    (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset (H.event i).incoming.lt).mp
      (eventually_all.mpr hseed)
  refine ⟨max d₀ d₁, ⟨hd₀.1.trans (le_max_left _ _), max_lt hd₀.2 hd₁.2⟩, ?_⟩
  intro t ht eps C1 C2 hC2 x W K hKW hfront j hband
  obtain ⟨z, hz, hinside⟩ :=
    exists_retained_coreComponent_subset_interior_of_closedBand_subset G j hband hfront
  obtain ⟨y, hycore, hymk, _, hyscalar⟩ := hanchors z hz
  have hyK : y.val ∈ K := interior_subset
    (hinside ⟨⟨y.val, hycore⟩, ConnectedComponents.coe_eq_coe'.mp hymk, rfl⟩)
  have hcut : (G.neck j).center.val ∈ K := by
    apply hband
    let q : ThreeManifold.TubeDomain := ((G.neck j).sphereMark, ⟨0, by norm_num⟩)
    refine ⟨q, by norm_num [q], ?_⟩
    rw [G.tube_eq j q (G.tube_in_buffer j q)]
    exact congrArg Subtype.val (G.neck j).marked
  have hC2pos : 0 < C2 := zero_lt_one.trans_le W.one_le_comparison_constant
  have hxupper : (H.event i).incoming.flow.scalar t x ≤
      C2 * (H.event i).incoming.flow.scalar t y.val := by
    have hh := mul_le_mul_of_nonneg_left (W.scalar_bounds y.val (hKW hyK)).1 hC2pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hC2pos.ne', one_mul] at hh
  have hypos : 0 < (H.event i).incoming.flow.scalar t y.val :=
    (mul_pos (inv_pos.mpr hC2pos) W.Q_pos).trans_le (W.scalar_bounds y.val (hKW hyK)).1
  have htwice : (H.event i).incoming.flow.scalar t (G.neck j).center.val ≤
      C ^ 2 * (H.event i).incoming.flow.scalar t y.val := by
    have hupper := (W.scalar_bounds (G.neck j).center.val (hKW hcut)).2
    have hC2square : C2 ^ 2 ≤ C ^ 2 := sq_le_sq₀ hC2pos.le hCpos.le |>.mpr hC2
    calc
      _ ≤ C2 * (C2 * (H.event i).incoming.flow.scalar t y.val) :=
        hupper.trans (mul_le_mul_of_nonneg_left hxupper hC2pos.le)
      _ = C2 ^ 2 * (H.event i).incoming.flow.scalar t y.val := by ring
      _ ≤ C ^ 2 * (H.event i).incoming.flow.scalar t y.val :=
        mul_le_mul_of_nonneg_right hC2square hypos.le
  have hylt := hyscalar t ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
  have hh := htwice.trans_lt (mul_lt_mul_of_pos_left hylt (sq_pos_of_pos hCpos))
  exact (not_lt_of_ge hh.le) (hseeds ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩ j)

include G in
theorem exists_late_capCore_cutting_side_of_stopped_cylinder_of_spatialWitness
    {C : ℝ} (hC : 1 ≤ C)
    (hscale : ∀ j, C ^ 2 * ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ <
      (G.neck j).scale) :
    ∃ d ∈ Ico (H.time i.castSucc) (H.time i.succ),
      ∀ t ∈ Ioo d (H.time i.succ), ∀ eps C1 C2 : ℝ, eps ≤ 1 / 8646 → C2 ≤ C →
        ∀ b : (H.event i).transition.trace.tubes.Boundary,
          ¬ (H.event i).RetainedBoundary b →
          ∀ R : PartialDiffeomorph Geometry.Neck.CylinderModel ThreeManifold.CapCore.ThreeSpaceModel Geometry.Neck.Cylinder (H.stage i.castSucc).Carrier ∞,
            univ ×ˢ Icc (0 : ℝ) 1 ⊆ R.source →
            (∀ q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, R (q, 0) = (H.event i).transition.trace.tubes.boundarySphere b q) →
            R '' (univ ×ˢ Icc (0 : ℝ) 1) ∩
              (⋃ j, (H.event i).transition.trace.tubes.tube j ''
                {q : ThreeManifold.TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1}) =
              range ((H.event i).transition.trace.tubes.boundarySphere b) →
            ∀ (p : (H.stage i.castSucc).Carrier)
              (nk : Geometry.Neck.SpatialNeck ((H.event i).incoming.flow.metric t) eps p)
              (a : ℝ), |a| ≤ 4 →
              ∀ κ : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮DifferentialGeometry.Geometry.Neck.SphereModel, DifferentialGeometry.Geometry.Neck.SphereModel⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2,
                (∀ q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, R (q, 1) = nk.map (κ q, a)) →
                ∀ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((H.event i).incoming.flow.metric t)
                    eps C1 C2 (nk.map (nk.center, a)),
                  W.capTubeHasNeckChart eps →
                  ¬ Nonempty (Geometry.Neck.SpatialNeck ((H.event i).incoming.flow.metric t) eps
                    (nk.map (nk.center, a))) →
                  ∃ K : Set (H.stage i.castSucc).Carrier, Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K) ∧
                      frontier K = range ((H.event i).transition.trace.tubes.boundarySphere b) ∧
                      Disjoint K ((H.event i).transition.trace.tubes.removedBand b.1) := by
  obtain ⟨d, hd, hexclude⟩ :=
    G.exists_late_not_closedBand_subset_spatialWitness_domain_of_cutting_scale hC hscale
  refine ⟨d, hd, ?_⟩
  intro t ht eps C1 C2 heps hC2 b hb R hR hRzero hinter p nk a ha κ hRone W hchart hstop
  obtain ⟨q₀, hq₀⟩ := not_forall.mp hb
  have hdiscard := (H.event i).transition.trace.cylinder_subset_image_compl_retainedCore
    b q₀ hq₀ R hR hRzero hinter
  let _ : LocallyConnectedSpace (H.stage i.castSucc).Carrier :=
    ChartedSpace.locallyConnectedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (H.stage i.castSucc).Carrier
  have hwhole : W.domain.carrier ≠ connectedComponent (nk.map (nk.center, a)) := by
    intro heq
    apply hexclude t ht eps C1 C2 hC2 _ W W.domain.carrier subset_rfl _ b.1
    · rw [heq]
      have hpoint : R (κ.symm nk.center, 1) = nk.map (nk.center, a) := by
        rw [hRone, κ.apply_symm_apply]
      rw [← hpoint]
      exact (H.event i).transition.trace.tubes.closedBand_subset_connectedComponent_of_cylinder
        b R (R.contMDiffOn_toFun.continuousOn.mono hR) hRzero (κ.symm nk.center)
    · rw [heq, isClopen_connectedComponent.frontier_eq]
      exact empty_subset _
  have hcapdata : ∃ (U : Set (H.stage i.castSucc).Carrier), Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore U) ∧
      U ⊆ W.domain.carrier ∧
      riemannianBallOf ((H.event i).incoming.flow.metric t) (nk.map (nk.center, a))
        (1000 / Real.sqrt (metricScalarAt ((H.event i).incoming.flow.metric t)
          (nk.map (nk.center, a)))) ⊆ interior U := by
    cases htag : W.alternative with
    | neck data => exact (hstop ⟨data.neck⟩).elim
    | positive whole data sec => exact (hwhole whole).elim
    | round whole data => exact (hwhole whole).elim
    | cap data depth =>
      obtain ⟨U, _, _, hU, _, _, hUW, _, _, hball⟩ :=
        W.exists_capCore_with_neck_frontier hchart data depth htag
      exact ⟨U.carrier, hU, hUW, hball⟩
  obtain ⟨U, hU, hUW, hball⟩ := hcapdata
  have hslab := nk.image_slab_subset_of_ball_subset heps nk.center ha rfl hball
  have hlevel : |a| < eps⁻¹ := ha.trans_lt
    ((lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr (by linarith [nk.eps_small]))
  obtain ⟨K, hK, _, _, hKfront, hKU⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.CapCore.exists_cap_core_side_of_sphere_embedding hU.some (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q, a))
      (nk.isSmoothEmbedding_level hlevel)
      (by
        rintro z ⟨q, rfl⟩
        exact hslab ⟨(q, a), ⟨mem_univ _, abs_le.mp ha⟩, rfl⟩)
  have hupperRange : range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => R (q, 1)) =
      range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q, a)) := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨κ q, (hRone q).symm⟩
    · rintro ⟨q, rfl⟩
      refine ⟨κ.symm q, ?_⟩
      change R (κ.symm q, 1) = nk.map (q, a)
      rw [hRone, κ.apply_symm_apply]
  rcases DifferentialGeometry.Topology.ThreeManifold.closedBand_subset_or_capCore_union_cylinder_cutting_side (H.event i).transition.trace.tubes
      hK.some b R hR hRzero hinter (hKfront.trans hupperRange.symm) with hcaptured | hside
  · exfalso
    apply hexclude t ht eps C1 C2 hC2 _ W K (hKU.trans (interior_subset.trans hUW)) _
      b.1 (hcaptured.2.trans interior_subset)
    rw [hKfront, ← hupperRange]
    rintro z ⟨q, rfl⟩
    exact hdiscard ⟨(q, 1), ⟨mem_univ _, by norm_num⟩, rfl⟩
  · exact ⟨_, hside⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord

universe u

private theorem exists_isPoincareStandard_discarded_boundary_tolerance_of_spatiallyCanonical :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount) (parameters : CutoffParameters)
        (G : GeometricCutoffRecord H i parameters),
        (∀ j, G.delta j ≤ eps) →
        ∀ (C1 C Q : ℝ), 1 ≤ C → 0 < Q →
          Q < ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ →
          (∀ j, C ^ 2 * ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ <
            (G.neck j).scale) →
          (H.event i).incoming.SpatiallyCanonicalBefore eps C1 C Q (H.time i.succ) →
          ∀ Ctime : ℝ≥0, (H.event i).incoming.DerivativeBoundBefore Ctime Q (H.time i.succ) →
          ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
            PhiAlmostNonnegative (H.event i).incoming.flow
              (Ico (H.time i.castSucc) (H.time i.succ)) Phi →
            ∀ _ : ThreeManifold.Surgery.SmoothCutCapCompletion (H.event i).transition,
              ∀ (b : (H.event i).transition.trace.tubes.Boundary) (q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
                (d : (H.event i).discarded.Carrier),
                (H.event i).transition.trace.presentation
                  ((H.event i).transition.trace.capping.coreInclusion
                    ((H.event i).transition.trace.tubes.coreBoundarySphere b q)) = Sum.inr d →
                  isPoincareStandard ((H.event i).discarded.toClosedOrientedManifold.component
                    (ConnectedComponents.mk d)).Carrier := by
  obtain ⟨eta, heta, hpath⟩ := SphericalCapping.exists_cut_neck_standard_or_stopped_tolerance.{u}
  refine ⟨min eta (1 / 8646), lt_min heta (by norm_num), ?_⟩
  intro eps heps H i parameters G hdelta C1 C Q hC hQ hprotected hscale hcanonical
    Ctime hbound Phi hPhi hpinch hc b q d hd
  have hepspath : eps ≤ eta := heps.trans (min_le_left _ _)
  have hepscap : eps ≤ 1 / 8646 := heps.trans (min_le_right _ _)
  obtain ⟨d₀, hd₀, hneck⟩ := G.exists_late_spatialNecks
    (hepscap.trans_lt (by norm_num)) hdelta
  obtain ⟨d₁, hd₁, hcan⟩ := G.exists_late_spatiallyCanonical_on_discarded_core
    hQ hcanonical hbound hPhi hpinch hprotected
  obtain ⟨d₂, hd₂, hcap⟩ :=
    G.exists_late_capCore_cutting_side_of_stopped_cylinder_of_spatialWitness hC hscale
  obtain ⟨t, htlow, htend⟩ := exists_between (max_lt hd₀.2 (max_lt hd₁.2 hd₂.2))
  have ht₀ : t ∈ Ioo d₀ (H.time i.succ) := ⟨(le_max_left _ _).trans_lt htlow, htend⟩
  have ht₁ : t ∈ Ioo d₁ (H.time i.succ) :=
    ⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt htlow, htend⟩
  have ht₂ : t ∈ Ioo d₂ (H.time i.succ) :=
    ⟨((le_max_right _ _).trans (le_max_right _ _)).trans_lt htlow, htend⟩
  choose neck _ hmap using hneck t ht₀
  let X := ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition (H.event i).transition hc
  have hdx : X.presentation (X.capping.coreInclusion (X.tubes.coreBoundarySphere b q)) =
      Sum.inr d :=
    (congrArg (H.event i).transition.presentation
      (ThreeManifold.Surgery.ofSmoothCutCapTransition_coreInclusion
        (H.event i).transition hc _)).trans
        ((congrFun (H.event i).transition.presentation_eq _).trans hd)
  have hbq : (H.event i).transition.trace.tubes.coreBoundarySphere b q ∉
      (H.event i).transition.trace.retainedCore := by
    rintro ⟨z, hz⟩
    exact Sum.inr_ne_inl (hd.symm.trans hz)
  have hb : ¬ (H.event i).RetainedBoundary b := fun h => hbq (h q)
  rcases hpath eps hepspath (H.stage i.castSucc).toClosedOrientedManifold X.capped
      X.tubes X.capping ((H.event i).incoming.flow.metric t)
      (fun j => (G.neck j).center.val) neck (fun j z => (hmap j z).symm) b with hstd | hstop
  · obtain ⟨e⟩ := X.cappedDiscardedPresentationRealization (X.tubes.coreBoundarySphere b q) d hdx
    exact isPoincareStandard_of_diffeomorph e.val.symm (hstd q)
  · obtain ⟨R, p, nk, a, κ, hR, ha, hRzero, hRone, hinter, _, _, _, hstopped⟩ := hstop
    have hdiscard := (H.event i).transition.trace.cylinder_subset_image_compl_retainedCore
      b q hbq R hR hRzero hinter
    have hpdiscard : nk.map (nk.center, a) ∈
        Subtype.val '' (H.event i).transition.trace.retainedCoreᶜ := by
      apply hdiscard
      refine ⟨(κ.symm nk.center, 1), ⟨mem_univ _, by norm_num⟩, ?_⟩
      rw [hRone, κ.apply_symm_apply]
    obtain ⟨z, hz, hzp⟩ := hpdiscard
    obtain ⟨_, W, hW⟩ := hcan t ht₁ z hz
    have hwitness : ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((H.event i).incoming.flow.metric t)
        eps C1 C (nk.map (nk.center, a)), W.capTubeHasNeckChart eps := hzp ▸ ⟨W, hW⟩
    obtain ⟨W', hW'⟩ := hwitness
    obtain ⟨K, hK, hfront, hdis⟩ := hcap t ht₂ eps C1 C hepscap le_rfl b hb R hR
      hRzero hinter p nk a ha κ hRone W' hW' hstopped
    exact X.isPoincareStandard_discardedComponent_of_capCore_cutting_side hK.some b hfront hdis
      q d hdx

open DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
  (exists_component_poincareStandard_tolerance_of_spatiallyCanonical) in
theorem exists_poincareStandardDiscarded_tolerance_of_spatiallyCanonical :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount) (parameters : CutoffParameters)
        (G : GeometricCutoffRecord H i parameters),
        (∀ j, G.delta j ≤ eps) →
        ∀ C1 C2 q : ℝ, 1 ≤ C2 → 0 < q →
          q < ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ →
          (∀ j, C2 ^ 2 * ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ <
            (G.neck j).scale) →
          (H.event i).incoming.SpatiallyCanonicalBefore eps C1 C2 q (H.time i.succ) →
          ∀ Ctime : ℝ≥0, (H.event i).incoming.DerivativeBoundBefore Ctime q (H.time i.succ) →
          ThreeManifold.Surgery.SmoothCutCapCompletion (H.event i).transition →
            (H.event i).poincareStandardDiscarded := by
  obtain ⟨eta₀, heta₀, hboundary⟩ :=
    exists_isPoincareStandard_discarded_boundary_tolerance_of_spatiallyCanonical.{u}
  obtain ⟨eta₁, heta₁, hcomponent⟩ :=
    exists_component_poincareStandard_tolerance_of_spatiallyCanonical.{u}
  refine ⟨min eta₀ eta₁, lt_min heta₀ heta₁, ?_⟩
  intro eps heps H i parameters G hdelta C1 C2 q hC2 hq hprotected hscale hcanonical
    Ctime hbound hc D
  have hep : eps ≤ eta₀ := heps.trans (min_le_left _ _)
  have hepc : eps ≤ eta₁ := heps.trans (min_le_right _ _)
  obtain ⟨Phi, hPhi, hpinch⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      (H.event i).incoming.lt (H.event i).incoming.flow (H.event i).incoming.equation
      (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  let X := ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition (H.event i).transition hc
  obtain ⟨x, d, hd, hxd⟩ := X.exists_core_presentation_eq_inr_component D
  have hxd' : (H.event i).transition.trace.presentation
      ((H.event i).transition.trace.capping.coreInclusion x) = Sum.inr d :=
    (congrFun (H.event i).transition.presentation_eq _).symm.trans
      ((congrArg (H.event i).transition.presentation
        (ThreeManifold.Surgery.ofSmoothCutCapTransition_coreInclusion
          (H.event i).transition hc x)).symm.trans hxd)
  have hstd : isPoincareStandard
      ((H.event i).discarded.toClosedOrientedManifold.component
        (ConnectedComponents.mk d)).Carrier := by
    rcases X.exists_boundarySphere_mem_coreComponent_or_cutIndices_eq_empty x with
      ⟨b, sphereMark, hbq⟩ | hlocal
    · let y := X.tubes.coreBoundarySphere b sphereMark
      have hconn : ConnectedComponents.mk (X.capping.coreInclusion y) =
          ConnectedComponents.mk (X.capping.coreInclusion x) := by
        have hmk : ConnectedComponents.mk y = ConnectedComponents.mk x :=
          ConnectedComponents.coe_eq_coe'.mpr hbq
        exact congrArg X.capping.coreInclusion.continuous.connectedComponentsMap hmk
      have hpres : ConnectedComponents.mk (X.presentation (X.capping.coreInclusion y)) =
          ConnectedComponents.mk (Sum.inr d :
            (H.stage i.succ).toClosedOrientedManifold.Carrier ⊕ X.discarded.Carrier) := by
        have hh := congrArg X.presentation.continuous.connectedComponentsMap hconn
        simpa only [Continuous.connectedComponentsMap_mk, hxd] using hh
      have hrange : X.presentation (X.capping.coreInclusion y) ∈
          range (@Sum.inr (H.stage i.succ).toClosedOrientedManifold.Carrier
            X.discarded.Carrier) :=
        isClopen_range_inr.connectedComponent_subset (mem_range_self d)
          (ConnectedComponents.coe_eq_coe'.mp hpres)
      obtain ⟨d', hd'⟩ := hrange
      have hdy : (H.event i).transition.trace.presentation
          ((H.event i).transition.trace.capping.coreInclusion
            ((H.event i).transition.trace.tubes.coreBoundarySphere b sphereMark)) =
              Sum.inr d' :=
        (congrFun (H.event i).transition.presentation_eq _).symm.trans
          ((congrArg (H.event i).transition.presentation
            (ThreeManifold.Surgery.ofSmoothCutCapTransition_coreInclusion
              (H.event i).transition hc y)).symm.trans hd'.symm)
      have hstdb := hboundary eps hep H i parameters G hdelta C1 C2 q hC2 hq
        hprotected hscale hcanonical Ctime hbound Phi hPhi hpinch hc b sphereMark d' hdy
      let r : (H.stage i.succ).toClosedOrientedManifold.Carrier ⊕ X.discarded.Carrier →
          X.discarded.Carrier := Sum.elim (fun _ => d) id
      have hr : Continuous r := continuous_const.sumElim continuous_id
      have heq : ConnectedComponents.mk d' = ConnectedComponents.mk d := by
        have hh := congrArg hr.connectedComponentsMap hpres
        rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk,
          ← hd'] at hh
        exact hh
      exact heq ▸ hstdb
    · have hxnot : x ∉ (H.event i).transition.trace.retainedCore := by
        rintro ⟨q, hq⟩
        exact Sum.inr_ne_inl (hxd'.symm.trans hq)
      have hx : x ∈ X.coreComponentSet (ConnectedComponents.mk x.val) :=
        (ClosedOrientedManifold.mem_componentSet _ _ _).mpr rfl
      have hambient := hcomponent eps hepc (H.stage i.castSucc) (H.time i.castSucc)
        (H.time i.succ) (H.event i).incoming (H.event i).terminal C1 C2 q
        ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ hq hprotected hcanonical
        Ctime hbound (ConnectedComponents.mk x.val) (by
        intro y hy
        have hyC : y.val ∈ (H.stage i.castSucc).toClosedOrientedManifold.componentSet
            (ConnectedComponents.mk x.val) :=
          (ClosedOrientedManifold.mem_componentSet _ _ _).mpr hy
        have hycore := X.componentSet_subset_core_of_cutIndices_eq_empty _ hlocal hyC
        let z : X.tubes.core := ⟨y.val, hycore⟩
        have hn : z ∉ (H.event i).transition.trace.retainedCore :=
          (H.event i).transition.trace.connectedComponent_subset_compl_retainedCore x hxnot
            ((X.isPreconnected_coreComponentSet _ hlocal).subset_connectedComponent hx hyC)
        exact G.scalar_gt_protected_of_not_mem_retainedCore y hycore hn)
      exact X.isPoincareStandard_discardedComponent_of_cutIndices_eq_empty _ hlocal x hx d hxd
        hambient
  change ConnectedComponents.mk (α := (H.event i).discarded.Carrier) d = D at hd
  exact hd ▸ hstd

end DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord
