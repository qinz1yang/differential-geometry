module

public import DifferentialGeometry.Topology.Manifold.Attachment.RadialCollarOrientation
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates
public import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpaceProd
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreOrientation
import all DifferentialGeometry.Topology.Manifold.Attachment.RadialCollarOrientation
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.CuttingCollarOrientation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCap.CuttingCollarOrientation.S2 := Metric.sphere (0 : CuttingCollarOrientation.E3) 1
abbrev FiniteCap.CuttingCollarOrientation.halfSpaceProdModel := (𝓡 2).prod (𝓡∂ 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph SphereCylinderModel I ∞ (f i))

include hs in
theorem cuttingCollarMap_mfderiv_bijective (b : ι × Bool)
    (q : FiniteCap.CuttingCollarOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :
    letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    Bijective (mfderiv FiniteCap.CuttingCollarOrientation.halfSpaceProdModel FiniteCap.CuttingCollarOrientation.halfSpaceProdModel (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b) q) := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  exact ((cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b q).mfderivToContinuousLinearEquiv
    (by simp)).bijective

def cuttingCollarSmoothOrientation (b : ι × Bool) (o : SmoothOrientation I M) :
    letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
    SmoothOrientation FiniteCap.CuttingCollarOrientation.halfSpaceProdModel (FiniteCap.CuttingCollarOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
  let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold FiniteCap.CuttingCollarOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  exact pullbackSmoothOrientation FiniteCap.CuttingCollarOrientation.halfSpaceProdModel FiniteCap.CuttingCollarOrientation.halfSpaceProdModel
    (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b)
    (cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b).contMDiff
    (cuttingCollarMap_mfderiv_bijective I hdim hδ f hf hdisj hs b)
    (cutCoreSmoothOrientation I hdim hδ f hf hdisj hs o)

theorem cuttingCollarSmoothOrientation_apply (b : ι × Bool) (o : SmoothOrientation I M)
    (q : FiniteCap.CuttingCollarOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :
    letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
    let : ChartedSpace DifferentialGeometry.Manifold.ProdModel (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : IsManifold FiniteCap.CuttingCollarOrientation.halfSpaceProdModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
    (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q =
      tangentOrientationEquiv (differentialEquivOfBijective FiniteCap.CuttingCollarOrientation.halfSpaceProdModel FiniteCap.CuttingCollarOrientation.halfSpaceProdModel
        (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b)
        (cuttingCollarMap_mfderiv_bijective I hdim hδ f hf hdisj hs b) q).symm.toLinearEquiv
          ((cutCoreSmoothOrientation I hdim hδ f hf hdisj hs o).val
            (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q)) := rfl

theorem exists_radialOrientation_matching_cuttingCollar {L : ℝ} (hL : 0 < L)
    (b : ι × Bool) (o : SmoothOrientation I M) :
    letI := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    letI := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
    ∃ oE : Orientation ℝ FiniteCap.CuttingCollarOrientation.E3 (Fin (Module.finrank ℝ FiniteCap.CuttingCollarOrientation.E3)),
      (oE = (Module.finBasis ℝ FiniteCap.CuttingCollarOrientation.E3).orientation ∨ oE = -(Module.finBasis ℝ FiniteCap.CuttingCollarOrientation.E3).orientation) ∧
      ∀ q : FiniteCap.CuttingCollarOrientation.S2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)),
        (radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1)) oE).val q =
          (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o).val q := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let := halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
  exact exists_radialCollarSmoothOrientation hL (cuttingCollarWidth_pos (hδ b.1))
    (cuttingCollarSmoothOrientation I hdim hδ f hf hdisj hs b o)
end DifferentialGeometry.Topology.ThreeManifold.Surgery
