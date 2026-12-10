module

public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
public import DifferentialGeometry.Topology.Manifold.SphereOrientation
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapQuotient
public import DifferentialGeometry.Topology.Manifold.WorldBridges
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.ClosedThreeBall
public import DifferentialGeometry.Topology.Attachment.CappingComponents
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

universe u

noncomputable def _root_.DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection.ofSmoothOrientation {M : Type u} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    (o : DifferentialGeometry.Topology.Manifold.SmoothOrientation DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) :
    DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M :=
  DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection.ofManifoldOrientation
    (cast (congrArg (fun n => DifferentialGeometry.ManifoldOrientation DifferentialGeometry.Topology.Manifold.Background.ThreeModel M n)
        Topology.Manifold.finrank_threeSpace_eq_three)
      (Classical.choose
        (DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation
          DifferentialGeometry.Topology.Manifold.Background.ThreeModel o)))

noncomputable def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation (M : Type u) [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    (o : DifferentialGeometry.Topology.Manifold.SmoothOrientation DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) :
    EventData.OrientedThreeStage.{u} where
  Carrier := M
  orientation := DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection.ofSmoothOrientation o

noncomputable def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofFiniteCapQuotient {M : Type u} [TopologicalSpace M]
    {ι : Type u} {precision : ι → ℝ} {L : ℝ}
    (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
    (f : ∀ i : ι, DifferentialGeometry.Geometry.Neck.bufferedCylinder (precision i) → M)
    (hf : ∀ i, Topology.IsOpenEmbedding (f i))
    (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
    [charts : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
      (DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCapQuotient hL hδ f
        (fun i => (hf i).injective) hdisj)]
    [smooth : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCapQuotient hL hδ f
        (fun i => (hf i).injective) hdisj)]
    [hausdorff : T2Space
      (DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCapQuotient hL hδ f
        (fun i => (hf i).injective) hdisj)]
    [compact : CompactSpace
      (DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCapQuotient hL hδ f
        (fun i => (hf i).injective) hdisj)]
    (o : DifferentialGeometry.Topology.Manifold.SmoothOrientation DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCapQuotient hL hδ f
        (fun i => (hf i).injective) hdisj)) : EventData.OrientedThreeStage.{u} :=
  EventData.OrientedThreeStage.ofSmoothOrientation
    (DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCapQuotient hL hδ f
      (fun i => (hf i).injective) hdisj) o

end DifferentialGeometry.Topology.ThreeManifold.Surgery

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.ThreeManifold (TubeDomain)
open DifferentialGeometry.Topology.Homotopy.LoopModel (Sphere)

private def sphereTwoPoint : Sphere 2 :=
  ⟨EuclideanSpace.single 0 1, by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, PiLp.norm_single]
    norm_num⟩

def tubeDomainCoord (z : TubeDomain) : Sphere 2 × ℝ := (z.1, z.2.1)

private theorem continuous_tubeDomainCoord : Continuous tubeDomainCoord :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

theorem tubeDomainCoord_mem_bufferedCylinder (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (z : TubeDomain) :
    tubeDomainCoord z ∈ (DifferentialGeometry.Geometry.Neck.bufferedCylinder δ :
      Set (Sphere 2 × ℝ)) := by
  have hδinv : 1 < δ⁻¹ := (one_lt_inv₀ hδ).mpr hδ1
  have hlow : (-2 : ℝ) ≤ z.2.1 := z.2.2.1
  have hhigh : z.2.1 ≤ (2 : ℝ) := z.2.2.2
  change (-δ⁻¹ - 1 : ℝ) < z.2.1 ∧ z.2.1 < δ⁻¹ + 1
  exact ⟨by linarith, by linarith⟩

def tubeDomainToBufferedCylinder (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    TubeDomain → DifferentialGeometry.Geometry.Neck.bufferedCylinder δ := fun z =>
  ⟨tubeDomainCoord z, tubeDomainCoord_mem_bufferedCylinder δ hδ hδ1 z⟩

theorem tubeDomainToBufferedCylinder_injective (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    Injective (tubeDomainToBufferedCylinder δ hδ hδ1) := by
  intro z w hzw
  have hcoord : tubeDomainCoord z = tubeDomainCoord w := congrArg Subtype.val hzw
  have hfst : z.1 = w.1 := congrArg (fun p : Sphere 2 × ℝ => p.1) hcoord
  have hsnd : z.2.1 = w.2.1 := congrArg (fun p : Sphere 2 × ℝ => p.2) hcoord
  exact Prod.ext hfst (Subtype.ext hsnd)

theorem not_exists_levelPreserving_bufferedCylinder_to_tubeDomain (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ < 1 / 2) :
    ¬∃ g : DifferentialGeometry.Geometry.Neck.bufferedCylinder δ → TubeDomain,
      ∀ q, ((g q).2 : ℝ) = q.val.2 := by
  rintro ⟨g, hg⟩
  have hδinv : 2 < δ⁻¹ := by
    rw [← one_div, lt_div_iff₀ hδ]
    linarith
  have hmem : (sphereTwoPoint, 3) ∈
      (DifferentialGeometry.Geometry.Neck.bufferedCylinder δ : Set (Sphere 2 × ℝ)) :=
    ⟨by linarith [inv_pos.mpr hδ], by linarith⟩
  have hle : ((g ⟨(sphereTwoPoint, 3), hmem⟩).2 : ℝ) ≤ 2 := (g _).2.2.2
  have heq : ((g ⟨(sphereTwoPoint, 3), hmem⟩).2 : ℝ) = 3 := hg _
  linarith

end DifferentialGeometry.Topology.ThreeManifold.Surgery

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

private noncomputable def threeSpaceSmoothOrientation :
    DifferentialGeometry.Topology.Manifold.SmoothOrientation DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace :=
  DifferentialGeometry.Topology.Manifold.euclideanSmoothOrientation DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
    (Orientation.reindex ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (finCongr Topology.Manifold.finrank_threeSpace_eq_three).symm
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation))


private noncomputable def sphereThreeSmoothOrientation :
    DifferentialGeometry.Topology.Manifold.SmoothOrientation DifferentialGeometry.Topology.Manifold.Background.ThreeModel (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3) :=
  DifferentialGeometry.Topology.Manifold.smoothOrientationOfManifoldOrientation DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    (cast (congrArg (fun n => DifferentialGeometry.ManifoldOrientation DifferentialGeometry.Topology.Manifold.Background.ThreeModel (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3) n)
        Topology.Manifold.finrank_threeSpace_eq_three.symm)
      (DifferentialGeometry.sphereOrientation 3 (by decide)))

theorem nonempty_orientedThreeStage : Nonempty EventData.OrientedThreeStage.{0} :=
  ⟨EventData.OrientedThreeStage.ofSmoothOrientation (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3) sphereThreeSmoothOrientation⟩

end DifferentialGeometry.Topology.ThreeManifold.Surgery

end

end

section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

universe u

@[simp]
theorem _root_.DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection.ofSmoothOrientation_apply
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    (o : DifferentialGeometry.Topology.Manifold.SmoothOrientation DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (x : M) :
    (DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection.ofSmoothOrientation o).orientation x =
      Orientation.reindex ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x)
        (finCongr Topology.Manifold.finrank_threeSpace_eq_three) (o.val x) := by
  unfold DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection.ofSmoothOrientation
  rw [DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection.ofManifoldOrientation_apply, Topology.Manifold.manifoldOrientation_cast_orientation]
  exact congrArg
    (Orientation.reindex ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) (finCongr Topology.Manifold.finrank_threeSpace_eq_three))
    (congrFun (Classical.choose_spec
      (DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation
        DifferentialGeometry.Topology.Manifold.Background.ThreeModel o)) x)

end DifferentialGeometry.Topology.ThreeManifold.Surgery

end

section
noncomputable section
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
universe u
def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.smoothOrientation (P : EventData.OrientedThreeStage.{u}) :
    SmoothOrientation Background.ThreeModel P.Carrier :=
  smoothOrientationOfManifoldOrientation Background.ThreeModel
    (cast (congrArg (fun n => DifferentialGeometry.ManifoldOrientation Background.ThreeModel P.Carrier n)
      finrank_threeSpace_eq_three.symm) P.toClosedOrientedManifold.orientation)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofSmoothOrientation_smoothOrientation (P : EventData.OrientedThreeStage.{u}) :
    EventData.OrientedThreeStage.ofSmoothOrientation P.Carrier P.smoothOrientation = P := by
  have ho : Background.TangentOrientationSection.ofSmoothOrientation P.smoothOrientation = P.orientation := by
    have heq : (Background.TangentOrientationSection.ofSmoothOrientation P.smoothOrientation).orientation =
        P.orientation.orientation := by
      funext x
      rw [Background.TangentOrientationSection.ofSmoothOrientation_apply]
      change Orientation.reindex ℝ (TangentSpace Background.ThreeModel x) (finCongr finrank_threeSpace_eq_three)
        ((cast (congrArg (fun n => DifferentialGeometry.ManifoldOrientation Background.ThreeModel P.Carrier n)
          finrank_threeSpace_eq_three.symm) P.toClosedOrientedManifold.orientation).orientation x) = _
      dsimp only [EventData.OrientedThreeStage.toClosedOrientedManifold]
      rw [manifoldOrientation_cast_orientation (h := finrank_threeSpace_eq_three.symm)]
      exact (Orientation.reindex ℝ (TangentSpace Background.ThreeModel x) (finCongr finrank_threeSpace_eq_three)).apply_symm_apply
        (P.orientation.orientation x)
    cases ha : Background.TangentOrientationSection.ofSmoothOrientation P.smoothOrientation with
    | mk oa hlocalA =>
      cases hb : P.orientation with
      | mk ob hlocalB =>
        simp only [ha, hb] at heq
        cases heq
        rfl
  exact congrArg (fun orientation : Background.TangentOrientationSection P.Carrier =>
    { P with orientation := orientation }) ho

end DifferentialGeometry.Topology.ThreeManifold.Surgery
end

end

section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

open DifferentialGeometry.Topology.ThreeManifold.EventData

universe u

abbrev ClosedOrientedManifold.ofSmoothOrientation (M : Type u) [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    (o : DifferentialGeometry.Topology.Manifold.SmoothOrientation DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) :
    ClosedOrientedManifold.{u} 3 :=
  (OrientedThreeStage.ofSmoothOrientation M o).toClosedOrientedManifold

abbrev ClosedOrientedManifold.smoothOrientation (P : ClosedOrientedManifold.{u} 3) :
    DifferentialGeometry.Topology.Manifold.SmoothOrientation DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier :=
  (OrientedThreeStage.ofClosedOrientedManifold P).smoothOrientation

theorem ClosedOrientedManifold.ofSmoothOrientation_smoothOrientation
    (P : ClosedOrientedManifold.{u} 3) :
    ClosedOrientedManifold.ofSmoothOrientation P.Carrier P.smoothOrientation = P := by
  have h := congrArg OrientedThreeStage.toClosedOrientedManifold
    (OrientedThreeStage.ofSmoothOrientation_smoothOrientation
      (OrientedThreeStage.ofClosedOrientedManifold P))
  rwa [OrientedThreeStage.ofClosedOrientedManifold_toClosedOrientedManifold] at h

end DifferentialGeometry.Topology

end

end
