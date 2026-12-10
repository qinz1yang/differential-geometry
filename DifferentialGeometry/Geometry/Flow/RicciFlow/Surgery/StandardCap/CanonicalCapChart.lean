module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CanonicalStaticCollapseLength
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CanonicalStaticWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs
public import DifferentialGeometry.Geometry.Neck.RetainedNeckSide
public import DifferentialGeometry.Topology.Manifold.SmoothModelTransportSource
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SphericalCutCapTransition
public import Mathlib.CategoryTheory.Localization.HasLocalization
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Action.Pi
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Separation.Regular

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.Manifold
open DifferentialGeometry.Geometry.Neck.StaticCap
open scoped Manifold ContDiff Topology ENNReal NNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap

local instance instChartedSpaceCanonicalCapChart : ChartedSpace (EuclideanHalfSpace 3)
    {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖x‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd} :=
  closedBallChartedSpace DifferentialGeometry.Geometry.Neck.transitionEnd_pos
local instance instIsManifoldClosedBallThreeSpace : IsManifold (𝓡∂ 3) ∞
    {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖x‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd} :=
  closedBall_isManifold DifferentialGeometry.Geometry.Neck.transitionEnd_pos

section

def neckRetainedCollarHomeomorph (δ : ℝ) :
    neckRetainedCollar δ ≃ₜ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Ico (0 : ℝ) δ⁻¹ where
  toFun := fun x => (x.1.1, ⟨x.1.2, x.2⟩)
  invFun := fun p => ⟨(p.1, p.2.1), p.2.2⟩
  left_inv := fun _ => Subtype.ext rfl
  right_inv := fun _ => rfl
  continuous_toFun := Continuous.prodMk
    (continuous_fst.comp continuous_subtype_val)
    (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
  continuous_invFun := Continuous.subtype_mk
    (Continuous.prodMk continuous_fst (continuous_subtype_val.comp continuous_snd)) _

@[instance_reducible] def neckRetainedCollarChartedSpace {δ : ℝ} (hδ : 0 < δ) :
    ChartedSpace (EuclideanHalfSpace 3) (neckRetainedCollar δ) :=
  letI := halfClosedIntervalChartedSpace (inv_pos.mpr hδ)
  letI : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1))
      (neckRetainedCollar δ) :=
    chartedSpaceOfHomeomorph (neckRetainedCollarHomeomorph δ)
  euclideanHalfSpaceProdChartedSpace (neckRetainedCollar δ)

theorem neckRetainedCollar_isManifold {δ : ℝ} (hδ : 0 < δ) :
    letI := neckRetainedCollarChartedSpace hδ
    IsManifold (𝓡∂ 3) ∞ (neckRetainedCollar δ) := by
  let := halfClosedIntervalChartedSpace (inv_pos.mpr hδ)
  let := halfClosedInterval_isManifold (inv_pos.mpr hδ)
  let : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1))
      (neckRetainedCollar δ) :=
    chartedSpaceOfHomeomorph (neckRetainedCollarHomeomorph δ)
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (neckRetainedCollar δ) :=
    isManifoldOfHomeomorph ((𝓡 2).prod (𝓡∂ 1)) (neckRetainedCollarHomeomorph δ)
  exact euclideanHalfSpaceProd_isManifold (neckRetainedCollar δ)

def neckRetainedCollarDiffeomorph {δ : ℝ} (hδ : 0 < δ) :
    letI := halfClosedIntervalChartedSpace (inv_pos.mpr hδ)
    letI := neckRetainedCollarChartedSpace hδ
    neckRetainedCollar δ ≃ₘ⟮𝓡∂ 3, (𝓡 2).prod (𝓡∂ 1)⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Ico (0 : ℝ) δ⁻¹ := by
  letI := halfClosedIntervalChartedSpace (inv_pos.mpr hδ)
  letI := halfClosedInterval_isManifold (inv_pos.mpr hδ)
  letI : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1))
      (neckRetainedCollar δ) :=
    chartedSpaceOfHomeomorph (neckRetainedCollarHomeomorph δ)
  letI : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (neckRetainedCollar δ) :=
    isManifoldOfHomeomorph ((𝓡 2).prod (𝓡∂ 1)) (neckRetainedCollarHomeomorph δ)
  letI := euclideanHalfSpaceProdChartedSpace (neckRetainedCollar δ)
  exact
    { toEquiv := (neckRetainedCollarHomeomorph δ).toEquiv
      contMDiff_toFun :=
        (contMDiff_chartedSpaceTransHomeomorph_source_iff ((𝓡 2).prod (𝓡∂ 1)) (𝓡∂ 3)
          euclideanHalfSpaceProdHomeomorph euclideanHalfSpaceProdCoordinates
          euclideanHalfSpaceProdHomeomorph_model ((𝓡 2).prod (𝓡∂ 1))).mpr
          (contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
            (neckRetainedCollarHomeomorph δ) ((𝓡 2).prod (𝓡∂ 1)) ∞)
      contMDiff_invFun :=
        (contMDiff_chartedSpaceTransHomeomorph_iff ((𝓡 2).prod (𝓡∂ 1)) (𝓡∂ 3)
          euclideanHalfSpaceProdHomeomorph euclideanHalfSpaceProdCoordinates
          euclideanHalfSpaceProdHomeomorph_model ((𝓡 2).prod (𝓡∂ 1))).mpr
          (contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph
            (neckRetainedCollarHomeomorph δ) ((𝓡 2).prod (𝓡∂ 1)) ∞) }

theorem neckRetainedCollar_inclusion_isSmoothEmbedding {δ : ℝ} (hδ : 0 < δ) :
    letI := neckRetainedCollarChartedSpace hδ
    IsSmoothEmbedding (𝓡∂ 3) NeckCylinderModel ∞
      (Subtype.val : neckRetainedCollar δ → NeckCylinder) := by
  let := halfClosedIntervalChartedSpace (inv_pos.mpr hδ)
  let := halfClosedInterval_isManifold (inv_pos.mpr hδ)
  let : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1))
      (neckRetainedCollar δ) :=
    chartedSpaceOfHomeomorph (neckRetainedCollarHomeomorph δ)
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (neckRetainedCollar δ) :=
    isManifoldOfHomeomorph ((𝓡 2).prod (𝓡∂ 1)) (neckRetainedCollarHomeomorph δ)
  let Hd : neckRetainedCollar δ ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), (𝓡 2).prod (𝓡∂ 1)⟯
      DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Ico (0 : ℝ) δ⁻¹ :=
    { toEquiv := (neckRetainedCollarHomeomorph δ).toEquiv
      contMDiff_toFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
        (neckRetainedCollarHomeomorph δ) ((𝓡 2).prod (𝓡∂ 1)) ∞
      contMDiff_invFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph
        (neckRetainedCollarHomeomorph δ) ((𝓡 2).prod (𝓡∂ 1)) ∞ }
  have hp : IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) NeckCylinderModel ∞
      (Prod.map (id : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (Subtype.val : Ico (0 : ℝ) δ⁻¹ → ℝ)) :=
    (IsSmoothEmbedding.id (I := 𝓡 2) (M := DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)).prodMap
      (isSmoothEmbedding_halfClosedInterval_inclusion (inv_pos.mpr hδ))
  have hh := isSmoothEmbedding_diffeomorph_precomp _ hp Hd
  exact (isSmoothEmbedding_chartedSpaceTransHomeomorph_source_iff ((𝓡 2).prod (𝓡∂ 1)) (𝓡∂ 3)
    euclideanHalfSpaceProdHomeomorph euclideanHalfSpaceProdCoordinates
    euclideanHalfSpaceProdHomeomorph_model NeckCylinderModel).mpr hh

def standardCapCoreHomeomorph :
    standardCapClosedCore ≃ₜ {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖x‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd} where
  toFun x := ⟨x.val, by
    simpa only [standardCapClosedCore, Metric.mem_closedBall, dist_zero_right,
      show DifferentialGeometry.Geometry.Neck.standardCapL = DifferentialGeometry.Geometry.Neck.transitionEnd from rfl] using x.property⟩
  invFun x := ⟨x.val, by
    simpa only [standardCapClosedCore, Metric.mem_closedBall, dist_zero_right,
      show DifferentialGeometry.Geometry.Neck.standardCapL = DifferentialGeometry.Geometry.Neck.transitionEnd from rfl] using x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk (fun x => by
    simpa only [standardCapClosedCore, Metric.mem_closedBall, dist_zero_right,
      show DifferentialGeometry.Geometry.Neck.standardCapL = DifferentialGeometry.Geometry.Neck.transitionEnd from rfl] using x.property)
  continuous_invFun := continuous_subtype_val.subtype_mk (fun x => by
    simpa only [standardCapClosedCore, Metric.mem_closedBall, dist_zero_right,
      show DifferentialGeometry.Geometry.Neck.standardCapL = DifferentialGeometry.Geometry.Neck.transitionEnd from rfl] using x.property)

@[instance_reducible] def standardCapCoreChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) standardCapClosedCore :=
  chartedSpaceOfHomeomorph standardCapCoreHomeomorph

theorem standardCapCore_isManifold :
    letI := standardCapCoreChartedSpace
    IsManifold (𝓡∂ 3) ∞ standardCapClosedCore :=
  isManifoldOfHomeomorph (𝓡∂ 3) standardCapCoreHomeomorph

def standardCapCoreDiffeomorph :
    letI := standardCapCoreChartedSpace
    standardCapClosedCore ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯
      {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖x‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd} := by
  letI := standardCapCoreChartedSpace
  exact
    { toEquiv := standardCapCoreHomeomorph.toEquiv
      contMDiff_toFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
        standardCapCoreHomeomorph (𝓡∂ 3) ∞
      contMDiff_invFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph
        standardCapCoreHomeomorph (𝓡∂ 3) ∞ }

theorem standardCapCore_induced :
    letI := standardCapCoreChartedSpace
    IsSmoothEmbedding (𝓡∂ 3) Background.ThreeModel ∞
      (Subtype.val : standardCapClosedCore → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := by
  let := standardCapCoreChartedSpace
  let := standardCapCore_isManifold
  exact isSmoothEmbedding_diffeomorph_precomp Subtype.val
    (isSmoothEmbedding_closedBall_inclusion DifferentialGeometry.Geometry.Neck.transitionEnd_pos)
    standardCapCoreDiffeomorph

section

attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold
attribute [local instance] Topology.ThreeManifold.Surgery.threeBallChartedSpace Topology.ThreeManifold.Surgery.threeBall_isManifold

def standardCapBallDiffeomorph :
    ThreeBall ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖x‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd} :=
  Topology.ThreeManifold.Surgery.threeBallDiffeomorph.symm.trans
    (closedBallUnitDiffeomorph DifferentialGeometry.Geometry.Neck.transitionEnd_pos).symm

@[simp] theorem standardCapBallDiffeomorph_apply_val (x : ThreeBall) :
    (standardCapBallDiffeomorph x).val = DifferentialGeometry.Geometry.Neck.transitionEnd • x.val := rfl

@[simp] theorem standardCapBallDiffeomorph_boundary (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    standardCapBallDiffeomorph (sphereToThreeBall y) =
      radialCapBoundary DifferentialGeometry.Geometry.Neck.transitionEnd_pos y := rfl

end

end

section

instance instChartedSpaceCanonicalStaticCollapse {B : ℝ} {hB : 0 < B} :
    ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
instance instIsManifoldCanonicalStaticCollapse {B : ℝ} {hB : 0 < B} :
    IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
  {d : normalizedDatum g x₀ δ k}
  {A : ℝ} {hA : 0 < A} {D : ℝ} {m : ℕ} {ε : ℝ}

def centralOpenMap (δ : ℝ) : C(neckCentralDomain δ, openCylinder δ⁻¹) :=
  ⟨fun q => ⟨q.1.1, q.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

def centralImageMap (d : normalizedDatum g x₀ δ k) :
    C(neckCentralDomain δ, d.oriented.controlledImage) :=
  ⟨fun q => ⟨d.oriented.controlledMap (centralOpenMap δ q),
    d.oriented.controlledMap_mem_controlledImage _⟩,
    (d.oriented.controlledMap_smooth.continuous.comp (centralOpenMap δ).continuous).subtype_mk _⟩

namespace CanonicalStaticInsertionWitness

variable (w : CanonicalStaticInsertionWitness d A hA D m ε)

def retainedMap : C(neckRetainedCollar δ, InsertionQuotient (inv_pos.mpr d.precision_pos)) := by
  letI := halfClosedIntervalChartedSpace (inv_pos.mpr d.precision_pos)
  exact ⟨w.data.retainedInclusion ∘ neckRetainedCollarHomeomorph δ,
    w.properties.retained_embedding.contMDiff.continuous.comp
      (neckRetainedCollarHomeomorph δ).continuous⟩

@[simp] theorem retainedMap_apply (x : neckRetainedCollar δ) :
    w.retainedMap x = w.data.retainedInclusion (x.1.1, ⟨x.1.2, x.2⟩) := rfl

theorem retainedMap_range : range w.retainedMap = range w.data.retainedInclusion :=
  (neckRetainedCollarHomeomorph δ).surjective.range_comp w.data.retainedInclusion

theorem retainedMap_contMDiff :
    letI := neckRetainedCollarChartedSpace d.precision_pos
    ContMDiff (𝓡∂ 3) (𝓡 3) ∞ w.retainedMap := by
  let := halfClosedIntervalChartedSpace (inv_pos.mpr d.precision_pos)
  let := neckRetainedCollarChartedSpace d.precision_pos
  exact w.properties.retained_embedding.contMDiff.comp
    (neckRetainedCollarDiffeomorph d.precision_pos).contMDiff

theorem retainedMap_mfderiv_injective :
    letI := neckRetainedCollarChartedSpace d.precision_pos
    ∀ x, Injective (mfderiv (𝓡∂ 3) (𝓡 3) w.retainedMap x) := by
  let := halfClosedIntervalChartedSpace (inv_pos.mpr d.precision_pos)
  let := halfClosedInterval_isManifold (inv_pos.mpr d.precision_pos)
  let := neckRetainedCollarChartedSpace d.precision_pos
  let := neckRetainedCollar_isManifold d.precision_pos
  let Hd := neckRetainedCollarDiffeomorph d.precision_pos
  intro x
  change Injective (mfderiv (𝓡∂ 3) (𝓡 3) (w.data.retainedInclusion ∘ Hd) x)
  rw [mfderiv_comp x
    (w.properties.retained_embedding.contMDiff.mdifferentiableAt (by simp))
    (Hd.contMDiff.mdifferentiableAt (by simp))]
  exact ((w.properties.retained_embedding.isImmersion.isImmersionAt (Hd x)).mfderiv_injective
    (by simp)).comp ((Hd.mfderivToContinuousLinearEquiv (by simp) x).injective)

theorem retainedMap_isSmoothEmbedding :
    letI := neckRetainedCollarChartedSpace d.precision_pos
    IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ w.retainedMap := by
  let := halfClosedIntervalChartedSpace (inv_pos.mpr d.precision_pos)
  let := halfClosedInterval_isManifold (inv_pos.mpr d.precision_pos)
  let : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1))
      (neckRetainedCollar δ) := chartedSpaceOfHomeomorph (neckRetainedCollarHomeomorph δ)
  let : IsManifold ((𝓡 2).prod (𝓡∂ 1)) ∞ (neckRetainedCollar δ) :=
    isManifoldOfHomeomorph ((𝓡 2).prod (𝓡∂ 1)) (neckRetainedCollarHomeomorph δ)
  let Hd : neckRetainedCollar δ ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), (𝓡 2).prod (𝓡∂ 1)⟯
      DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Ico (0 : ℝ) δ⁻¹ :=
    { toEquiv := (neckRetainedCollarHomeomorph δ).toEquiv
      contMDiff_toFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
        (neckRetainedCollarHomeomorph δ) ((𝓡 2).prod (𝓡∂ 1)) ∞
      contMDiff_invFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph
        (neckRetainedCollarHomeomorph δ) ((𝓡 2).prod (𝓡∂ 1)) ∞ }
  have hh := isSmoothEmbedding_diffeomorph_precomp _ w.properties.retained_embedding Hd
  exact (isSmoothEmbedding_chartedSpaceTransHomeomorph_source_iff ((𝓡 2).prod (𝓡∂ 1)) (𝓡∂ 3)
    euclideanHalfSpaceProdHomeomorph euclideanHalfSpaceProdCoordinates
    euclideanHalfSpaceProdHomeomorph_model (𝓡 3)).mpr hh

def retainedMetric :
    letI := neckRetainedCollarChartedSpace d.precision_pos
    letI := neckRetainedCollar_isManifold d.precision_pos
    SmoothRiemannianMetric (𝓡∂ 3) (neckRetainedCollar δ) := by
  letI := neckRetainedCollarChartedSpace d.precision_pos
  letI := neckRetainedCollar_isManifold d.precision_pos
  exact w.data.outMetric.pullback w.retainedMap w.retainedMap_contMDiff
    w.retainedMap_mfderiv_injective

theorem retained_metric_output :
    letI := neckRetainedCollarChartedSpace d.precision_pos
    letI := neckRetainedCollar_isManifold d.precision_pos
    ∀ x V W, w.retainedMetric.inner x V W =
      w.data.outMetric.inner (w.retainedMap x)
        (mfderiv (𝓡∂ 3) (𝓡 3) w.retainedMap x V)
        (mfderiv (𝓡∂ 3) (𝓡 3) w.retainedMap x W) := by
  let := neckRetainedCollarChartedSpace d.precision_pos
  let := neckRetainedCollar_isManifold d.precision_pos
  intro x V W
  rfl

theorem retained_metric_input :
    letI := neckRetainedCollarChartedSpace d.precision_pos
    letI := neckRetainedCollar_isManifold d.precision_pos
    ∀ x V W, w.retainedMetric.inner x V W =
      g.inner ((d.oriented.positiveRetainedMap ∘ neckRetainedCollarHomeomorph δ) x)
        (mfderiv (𝓡∂ 3) I (d.oriented.positiveRetainedMap ∘ neckRetainedCollarHomeomorph δ) x V)
        (mfderiv (𝓡∂ 3) I
          (d.oriented.positiveRetainedMap ∘ neckRetainedCollarHomeomorph δ) x W) := by
  let := halfClosedIntervalChartedSpace (inv_pos.mpr d.precision_pos)
  let := halfClosedInterval_isManifold (inv_pos.mpr d.precision_pos)
  let := neckRetainedCollarChartedSpace d.precision_pos
  let := neckRetainedCollar_isManifold d.precision_pos
  let Hd := neckRetainedCollarDiffeomorph d.precision_pos
  intro x V W
  rw [w.retained_metric_output]
  change w.data.outMetric.inner ((w.data.retainedInclusion ∘ Hd) x)
    (mfderiv (𝓡∂ 3) (𝓡 3) (w.data.retainedInclusion ∘ Hd) x V)
    (mfderiv (𝓡∂ 3) (𝓡 3) (w.data.retainedInclusion ∘ Hd) x W) =
      g.inner ((d.oriented.positiveRetainedMap ∘ Hd) x)
        (mfderiv (𝓡∂ 3) I (d.oriented.positiveRetainedMap ∘ Hd) x V)
        (mfderiv (𝓡∂ 3) I (d.oriented.positiveRetainedMap ∘ Hd) x W)
  rw [mfderiv_comp x (w.properties.retained_embedding.contMDiff.mdifferentiableAt (by simp))
      (Hd.contMDiff.mdifferentiableAt (by simp)),
    mfderiv_comp x (d.oriented.positiveRetainedMap_smooth.mdifferentiableAt (by simp))
      (Hd.contMDiff.mdifferentiableAt (by simp))]
  exact w.properties.retained_metric (Hd x)
    (mfderiv (𝓡∂ 3) ((𝓡 2).prod (𝓡∂ 1)) Hd x V) (mfderiv (𝓡∂ 3) ((𝓡 2).prod (𝓡∂ 1)) Hd x W)

def capChart : C(standardCapClosedCore, InsertionQuotient (inv_pos.mpr d.precision_pos)) :=
  ⟨w.data.capMap ∘ standardCapCoreHomeomorph,
    w.properties.capMap_embedding.contMDiff.continuous.comp standardCapCoreHomeomorph.continuous⟩

theorem capChart_smooth :
    letI := standardCapCoreChartedSpace
    IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ w.capChart := by
  let := standardCapCoreChartedSpace
  let := standardCapCore_isManifold
  exact isSmoothEmbedding_diffeomorph_precomp w.data.capMap w.properties.capMap_embedding
    standardCapCoreDiffeomorph

theorem capChart_range : range w.capChart = range w.data.capInclusion := by
  change range (w.data.capMap ∘ standardCapCoreHomeomorph) = range w.data.capInclusion
  rw [standardCapCoreHomeomorph.surjective.range_comp]
  exact w.properties.capMap_image

theorem capChart_boundary (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
    (hx : DifferentialGeometry.Geometry.Neck.standardCapL • y.val ∈ standardCapClosedCore) :
    w.capChart ⟨DifferentialGeometry.Geometry.Neck.standardCapL • y.val, hx⟩ =
      w.data.retainedInclusion (retainedBoundary (inv_pos.mpr d.precision_pos) y) := by
  exact w.properties.capMap_boundary y

theorem capChart_tip (hx : (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ standardCapClosedCore) :
    w.capChart ⟨0, hx⟩ = w.data.tip := by
  exact w.properties.capMap_tip

theorem windowMap_eq_capChart (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (hx : ‖x‖ < D + 1)
    (hc : x ∈ standardCapClosedCore) :
    w.data.windowMap ⟨x, hx⟩ = w.capChart ⟨x, hc⟩ := by
  rw [w.properties.windowMap_eq]
  change modelWindowMap (inv_pos.mpr d.precision_pos) w.properties.window_fit ⟨x, hx⟩ =
    w.data.capMap (standardCapCoreHomeomorph ⟨x, hc⟩)
  rw [w.properties.capMap_eq, w.properties.capInclusion_eq]
  exact modelWindowMap_agrees_cap _ _ (standardCapCoreHomeomorph ⟨x, hc⟩) hx

section

attribute [local instance] Topology.ThreeManifold.Surgery.threeBallChartedSpace Topology.ThreeManifold.Surgery.threeBall_isManifold

def cap : C(ThreeBall, InsertionQuotient (inv_pos.mpr d.precision_pos)) :=
  ⟨w.data.capInclusion ∘ standardCapBallDiffeomorph,
    w.properties.cap_embedding.contMDiff.continuous.comp standardCapBallDiffeomorph.continuous⟩

theorem cap_smooth : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ w.cap :=
  isSmoothEmbedding_diffeomorph_precomp w.data.capInclusion w.properties.cap_embedding
    standardCapBallDiffeomorph

theorem cap_range : range w.cap = range w.data.capInclusion :=
  standardCapBallDiffeomorph.surjective.range_comp w.data.capInclusion

theorem cap_boundary (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    w.cap (sphereToThreeBall y) =
      w.retainedMap ⟨(y, 0), le_rfl, inv_pos.mpr d.precision_pos⟩ := by
  change w.data.capInclusion (standardCapBallDiffeomorph (sphereToThreeBall y)) = _
  rw [standardCapBallDiffeomorph_boundary]
  rw [← w.properties.capMap_eq]
  exact w.properties.capMap_boundary y

theorem cap_tip_interior : ∃ x : ThreeBall, ‖x.val‖ < 1 ∧ w.cap x = w.data.tip := by
  let z : ThreeBall := ⟨0, by simp [ThreeBall]⟩
  refine ⟨z, by simp [z], ?_⟩
  rw [w.properties.tip_eq]
  apply congrArg w.data.capInclusion
  apply Subtype.ext
  simp [standardCapBallDiffeomorph_apply_val, z]
  rfl

theorem capChart_range_cap : range w.capChart = range w.cap :=
  w.capChart_range.trans w.cap_range.symm

theorem exists_window_preimage_cap (w : CanonicalStaticInsertionWitness d A hA D m ε)
    (hD : transitionEnd < D + 1) (z : ThreeBall) :
    ∃ u : standardCapWindow D, ‖u.val‖ ≤ transitionEnd ∧ w.window u = w.cap z := by
  have hz : w.cap z ∈ range w.cap := ⟨z, rfl⟩
  rw [← w.capChart_range_cap] at hz
  obtain ⟨x, hx⟩ := hz
  have hxnorm : ‖x.val‖ ≤ transitionEnd := by
    simpa only [standardCapClosedCore, Metric.mem_closedBall, dist_zero_right,
      DifferentialGeometry.Geometry.Neck.standardCapL_eq_transitionEnd] using x.property
  refine ⟨⟨x.val, hxnorm.trans_lt hD⟩, hxnorm, ?_⟩
  exact (w.windowMap_eq_capChart x.val (hxnorm.trans_lt hD) x.property).trans hx

end

def collapse : C(neckCentralDomain δ, InsertionQuotient (inv_pos.mpr d.precision_pos)) :=
  ⟨w.data.collapse ∘ centralImageMap d, by
    have h : Continuous w.data.collapse := by
      rw [w.properties.collapse_eq]
      exact d.oriented.continuous_positiveSideQuotientCollapseMap hA w.properties.cut_fit
    exact h.comp (centralImageMap d).continuous⟩

theorem collapse_retained (x : neckCentralDomain δ) (hz : 0 ≤ x.1.1.2) :
    w.collapse x = w.retainedMap ⟨x.1.1, hz, x.2.2⟩ := by
  exact w.properties.collapse_retained (x.1.1.1, ⟨x.1.1.2, hz, x.2.2⟩)

theorem collapse_tip (x : neckCentralDomain δ) (hz : x.1.1.2 ≤ w.data.profileTip) :
    w.collapse x = w.data.tip :=
  w.properties.collapse_collapsed (centralOpenMap δ x) hz

theorem collapse_radial (x : neckCentralDomain δ)
    (hlo : w.data.profileTip < x.1.1.2) (hhi : x.1.1.2 ≤ 0)
    (hx : w.data.profile x.1.1.2 • x.1.1.1.1 ∈ standardCapClosedCore) :
    w.collapse x = w.capChart ⟨w.data.profile x.1.1.2 • x.1.1.1.1, hx⟩ := by
  exact w.properties.collapse_radial (centralOpenMap δ x) ⟨hlo.le, hhi⟩

theorem collapse_length (γ : ℝ → neckCentralDomain δ) (a b : ℝ)
    (hγ : ContinuousOn γ (Icc a b)) :
    Geometry.Metric.CurveVariation.riemannianCurveLength w.data.outMetric (w.collapse ∘ γ) a b ≤
      Geometry.Metric.CurveVariation.riemannianCurveLength g (fun t => d.oriented.map (γ t).1) a b := by
  exact w.collapse_length_of_toNormalizedNeck γ a b hγ

theorem collapse_locallyLipschitz (x : neckCentralDomain δ) :
    ∃ U ∈ 𝓝 x, ∃ L : ℝ≥0, ∀ y ∈ U, ∀ z ∈ U,
      riemannianEDistOf w.data.outMetric (w.collapse y) (w.collapse z) ≤
        L * riemannianEDistOf g (d.oriented.map y.1) (d.oriented.map z.1) := by
  let : RegularSpace M := DifferentialGeometry.Topology.Manifold.regularSpace_of_chartedSpace I
  obtain ⟨L, V, hV, hL⟩ := w.properties.collapse_locallyLipschitz (centralImageMap d x)
  obtain ⟨W, hW, hdist⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq
      g d.oriented.controlledImage (centralImageMap d x)
  refine ⟨(centralImageMap d) ⁻¹' V ∩
      (fun y => (centralImageMap d y).val) ⁻¹' W, ?_, L, ?_⟩
  · exact inter_mem ((centralImageMap d).continuous.continuousAt.preimage_mem_nhds hV)
      ((continuous_subtype_val.comp
        (centralImageMap d).continuous).continuousAt.preimage_mem_nhds hW)
  · intro y hy z hz
    have h := hL (centralImageMap d y) hy.1 (centralImageMap d z) hz.1
    rw [hdist (centralImageMap d y) (centralImageMap d z) hy.2 hz.2] at h
    exact h

end CanonicalStaticInsertionWitness

end



variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold Background.ThreeModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric Background.ThreeModel M} {x₀ : M} {δ : ℝ} {k : ℕ}
  {d : normalizedDatum g x₀ δ k}
  {A : ℝ} {hA : 0 < A} {D : ℝ} {m : ℕ} {ε : ℝ}

private def retainedBufferInclusion {δ : ℝ} (hδ : 0 < δ) :
    neckRetainedCollar δ → neckBuffer δ := fun y =>
  ⟨y.1, by
    have := inv_pos.mpr hδ
    constructor <;> linarith [y.2.1, y.2.2]⟩

theorem CanonicalStaticInsertionWitness.retained_metric_input_neck
    (w : CanonicalStaticInsertionWitness d A hA D m ε) :
    letI := neckRetainedCollarChartedSpace d.precision_pos
    letI := neckRetainedCollar_isManifold d.precision_pos
    ∀ x V W,
      let inclusion : neckRetainedCollar δ → neckBuffer δ := fun y =>
        ⟨y.1, by
          have := inv_pos.mpr d.precision_pos
          constructor <;> linarith [y.2.1, y.2.2]⟩
      w.retainedMetric.inner x V W =
        g.inner (d.oriented.toNormalizedNeck.chart (inclusion x))
          (mfderiv (𝓡∂ 3) Background.ThreeModel (d.oriented.toNormalizedNeck.chart ∘ inclusion) x V)
          (mfderiv (𝓡∂ 3) Background.ThreeModel (d.oriented.toNormalizedNeck.chart ∘ inclusion) x W) := by
  let := neckRetainedCollarChartedSpace d.precision_pos
  let := neckRetainedCollar_isManifold d.precision_pos
  have he : d.oriented.positiveRetainedMap ∘ neckRetainedCollarHomeomorph δ =
      d.oriented.toNormalizedNeck.chart ∘ retainedBufferInclusion d.precision_pos := by
    funext y
    rfl
  intro x V W
  change w.retainedMetric.inner x V W =
    g.inner ((d.oriented.toNormalizedNeck.chart ∘ retainedBufferInclusion d.precision_pos) x)
      (mfderiv (𝓡∂ 3) Background.ThreeModel
        (d.oriented.toNormalizedNeck.chart ∘ retainedBufferInclusion d.precision_pos) x V)
      (mfderiv (𝓡∂ 3) Background.ThreeModel
        (d.oriented.toNormalizedNeck.chart ∘ retainedBufferInclusion d.precision_pos) x W)
  rw [← he]
  exact w.retained_metric_input x V W



end DifferentialGeometry.RicciFlow.Surgery.StandardCap
