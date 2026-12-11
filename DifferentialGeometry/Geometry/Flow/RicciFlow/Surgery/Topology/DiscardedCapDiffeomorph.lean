module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DiscardedCapGluing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DiscardedCapInterior
public import DifferentialGeometry.Topology.Manifold.SmoothTwoSidedCollar
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

public section

noncomputable section
open Set Function Manifold
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord

universe u

section
variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)
  {V HY Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace HY] [TopologicalSpace Y] [ChartedSpace HY Y]
  (J : ModelWithCorners ℝ V HY)

variable [hCompact : CompactSpace {x : (H.event i).transition.trace.tubes.core // x ∉ (H.event i).transition.trace.retainedCore}]
  (fCore : C({x : (H.event i).transition.trace.tubes.core // x ∉ (H.event i).transition.trace.retainedCore}, Y))
  (fCap : (b : {b : (H.event i).transition.trace.tubes.Boundary // (H.event i).transition.trace.capDiscarded b}) → C(Topology.Manifold.ThreeBall, Y))
  (hboundary : ∀ (b : {b : (H.event i).transition.trace.tubes.Boundary // (H.event i).transition.trace.capDiscarded b}) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2),
    fCap b (Topology.Manifold.sphereToThreeBall y) = fCore
      ⟨(H.event i).transition.trace.tubes.coreBoundarySphere b.1 ((H.event i).transition.trace.capping.attaching b.1 y),
        (H.event i).transition.trace.capDiscarded_coreBoundarySphere_not_mem_retainedCore b.1 b.2 _⟩)

include hCompact

theorem discardedDesc_contMDiffOn_of_collar_profile
    (b : (H.event i).transition.trace.tubes.Boundary) (hb : (H.event i).transition.trace.capDiscarded b)
    (c : DifferentialGeometry.Topology.SmoothTwoSidedCollar (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (H.event i).transition.trace.discardedCap b hb (Topology.Manifold.sphereToThreeBall y)))
    (hwidth : c.radius ≤ cuttingCollarWidth (G.delta b.1))
    (capSide : {q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × DifferentialGeometry.Topology.symmetricOpenInterval c.radius //
        q.2.1 ≤ 0} → Topology.Manifold.ThreeBall)
    (hcore : ∀ q (hq : 0 ≤ q.2.1), c.toFun q = G.discardedCoreCollar b hb
      ((H.event i).transition.trace.capping.attaching b q.1, ⟨q.2.1, hq, lt_of_lt_of_le q.2.2.2 hwidth⟩))
    (hcap : ∀ q (hq : q.2.1 ≤ 0), c.toFun q = (H.event i).transition.trace.discardedCap b hb (capSide ⟨q, hq⟩))
    (profile : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × DifferentialGeometry.Topology.symmetricOpenInterval c.radius → Y)
    (hsmooth : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) J ∞ profile)
    (hprofileCore : ∀ q (hq : 0 ≤ q.2.1), profile q = fCore
      ⟨G.coreCollar b ((H.event i).transition.trace.capping.attaching b q.1,
          ⟨q.2.1, hq, lt_of_lt_of_le q.2.2.2 hwidth⟩),
        G.coreCollar_not_mem_retainedCore_of_capDiscarded b hb Topology.SphericalCapping.sphereNorth _⟩)
    (hprofileCap : ∀ q (hq : q.2.1 ≤ 0), profile q = fCap ⟨b, hb⟩ (capSide ⟨q, hq⟩)) :
    ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel J ∞ ((H.event i).transition.trace.discardedDesc fCore fCap hboundary) c.neighborhood := by
  have hcomp : ((H.event i).transition.trace.discardedDesc fCore fCap hboundary : (H.event i).discarded.Carrier → Y) ∘ c.toFun = profile := by
    funext q
    rcases le_total 0 q.2.1 with hq | hq
    · change (H.event i).transition.trace.discardedDesc fCore fCap hboundary (c.toFun q) = profile q
      rw [hcore q hq]
      change (H.event i).transition.trace.discardedDesc fCore fCap hboundary ((H.event i).transition.trace.discardedCoreInclusion _) = profile q
      rw [(H.event i).transition.trace.discardedDesc_core]
      exact (hprofileCore q hq).symm
    · change (H.event i).transition.trace.discardedDesc fCore fCap hboundary (c.toFun q) = profile q
      rw [hcap q hq, (H.event i).transition.trace.discardedDesc_cap fCore fCap hboundary ⟨b, hb⟩]
      exact (hprofileCap q hq).symm
  have hrestriction : (fun z : c.neighborhood => (H.event i).transition.trace.discardedDesc fCore fCap hboundary z.1) =
      profile ∘ c.toDiffeomorph.symm := by
    funext z
    have h := congrFun hcomp (c.toDiffeomorph.symm z)
    simpa only [Function.comp_apply, DifferentialGeometry.Topology.SmoothTwoSidedCollar.toFun,
      c.toDiffeomorph.apply_symm_apply] using h
  have hlocal : ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel J ∞
      (fun z : c.neighborhood => (H.event i).transition.trace.discardedDesc fCore fCap hboundary z.1) := by
    rw [hrestriction]
    exact hsmooth.comp c.toDiffeomorph.symm.contMDiff
  intro d hd
  exact (contMDiffAt_subtype_iff.mp (hlocal ⟨d, hd⟩)).contMDiffWithinAt

end

end DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

namespace SmoothCutCapTransition

universe u

variable {P Q D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.discardedCoreInclusion_eq_discardedCap_boundary_of_isBoundaryPoint
    (x : {x : E.trace.tubes.core // x ∉ E.trace.retainedCore})
    (hx : let : ChartedSpace (EuclideanHalfSpace 3) {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} :=
        E.coreOpensCharts E.trace.discardedCoreOpen
      (𝓡∂ 3).IsBoundaryPoint x) :
    ∃ (b : E.trace.tubes.Boundary) (hb : E.trace.capDiscarded b) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2),
      E.trace.discardedCoreInclusion x = E.trace.discardedCap b hb (Topology.Manifold.sphereToThreeBall y) := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.trace.tubes.core := E.coreCharts
  let : ChartedSpace (EuclideanHalfSpace 3) {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} :=
    E.coreOpensCharts E.trace.discardedCoreOpen
  let xOpen : E.trace.discardedCoreOpen := x
  have hxOpen : (𝓡∂ 3).IsBoundaryPoint xOpen := hx
  have hxCore : (𝓡∂ 3).IsBoundaryPoint x.1 :=
    (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val
      (I := 𝓡∂ 3) (u := E.trace.discardedCoreOpen) (x := xOpen)).mp hxOpen
  have hmem : x.1 ∈ (𝓡∂ 3).boundary E.trace.tubes.core := hxCore
  rw [E.core_boundary] at hmem
  obtain ⟨b, y, hy⟩ := mem_iUnion.mp hmem
  have hb : E.trace.capDiscarded b :=
    (E.trace.capDiscarded_iff_not_capRetained b).mpr fun h =>
      x.2 (hy ▸ E.trace.capRetained_coreBoundarySphere_mem_retainedCore b h y)
  refine ⟨b, hb, (E.trace.capping.attaching b).symm y, ?_⟩
  rw [E.trace.discardedCap_boundary]
  apply congrArg E.trace.discardedCoreInclusion
  apply Subtype.ext
  change x.1 = E.trace.tubes.coreBoundarySphere b
    (E.trace.capping.attaching b ((E.trace.capping.attaching b).symm y))
  rw [(E.trace.capping.attaching b).apply_symm_apply, hy]

end SmoothCutCapTransition

namespace GeometricCutoffRecord

universe u

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)
  {V HY Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace HY] [TopologicalSpace Y] [ChartedSpace HY Y]
  (J : ModelWithCorners ℝ V HY)
  [hCompact : CompactSpace {x : (H.event i).transition.trace.tubes.core //
    x ∉ (H.event i).transition.trace.retainedCore}]
  (fCore : C({x : (H.event i).transition.trace.tubes.core //
    x ∉ (H.event i).transition.trace.retainedCore}, Y))
  (fCap : (b : {b : (H.event i).transition.trace.tubes.Boundary //
    (H.event i).transition.trace.capDiscarded b}) → C(Topology.Manifold.ThreeBall, Y))
  (hboundary : ∀ (b : {b : (H.event i).transition.trace.tubes.Boundary //
      (H.event i).transition.trace.capDiscarded b}) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2),
    fCap b (Topology.Manifold.sphereToThreeBall y) = fCore
      ⟨(H.event i).transition.trace.tubes.coreBoundarySphere b.1
          ((H.event i).transition.trace.capping.attaching b.1 y),
        (H.event i).transition.trace.capDiscarded_coreBoundarySphere_not_mem_retainedCore
          b.1 b.2 _⟩)

include hCompact

theorem discardedDesc_contMDiff_of_collar_profiles
    (hfCore : let : ChartedSpace (EuclideanHalfSpace 3) {x : (H.event i).transition.trace.tubes.core //
          x ∉ (H.event i).transition.trace.retainedCore} :=
        (H.event i).transition.coreOpensCharts (H.event i).transition.trace.discardedCoreOpen
      ∀ x, (𝓡∂ 3).IsInteriorPoint x → ContMDiffAt (𝓡∂ 3) J ∞ fCore x)
    (hfCap : let : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall := (H.event i).transition.ballCharts
      ∀ b x, (𝓡∂ 3).IsInteriorPoint x → ContMDiffAt (𝓡∂ 3) J ∞ (fCap b) x)
    (c : (b : {b : (H.event i).transition.trace.tubes.Boundary //
        (H.event i).transition.trace.capDiscarded b}) →
      DifferentialGeometry.Topology.SmoothTwoSidedCollar (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 =>
          (H.event i).transition.trace.discardedCap b.1 b.2 (Topology.Manifold.sphereToThreeBall y)))
    (hwidth : ∀ b, (c b).radius ≤ cuttingCollarWidth (G.delta b.1.1))
    (capSide : (b : {b : (H.event i).transition.trace.tubes.Boundary //
        (H.event i).transition.trace.capDiscarded b}) →
      {q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × DifferentialGeometry.Topology.symmetricOpenInterval (c b).radius //
        q.2.1 ≤ 0} → Topology.Manifold.ThreeBall)
    (hcore : ∀ b q (hq : 0 ≤ q.2.1), (c b).toFun q = G.discardedCoreCollar b.1 b.2
      ((H.event i).transition.trace.capping.attaching b.1 q.1,
        ⟨q.2.1, hq, lt_of_lt_of_le q.2.2.2 (hwidth b)⟩))
    (hcap : ∀ b q (hq : q.2.1 ≤ 0), (c b).toFun q =
      (H.event i).transition.trace.discardedCap b.1 b.2 (capSide b ⟨q, hq⟩))
    (profile : (b : {b : (H.event i).transition.trace.tubes.Boundary //
        (H.event i).transition.trace.capDiscarded b}) →
      DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × DifferentialGeometry.Topology.symmetricOpenInterval (c b).radius → Y)
    (hsmooth : ∀ b, ContMDiff ((𝓡 2).prod 𝓘(ℝ)) J ∞ (profile b))
    (hprofileCore : ∀ b q (hq : 0 ≤ q.2.1), profile b q = fCore
      ⟨G.coreCollar b.1 ((H.event i).transition.trace.capping.attaching b.1 q.1,
          ⟨q.2.1, hq, lt_of_lt_of_le q.2.2.2 (hwidth b)⟩),
        G.coreCollar_not_mem_retainedCore_of_capDiscarded b.1 b.2 Topology.SphericalCapping.sphereNorth _⟩)
    (hprofileCap : ∀ b q (hq : q.2.1 ≤ 0), profile b q = fCap b (capSide b ⟨q, hq⟩)) :
    ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel J ∞ ((H.event i).transition.trace.discardedDesc fCore fCap hboundary) := by
  let : ChartedSpace (EuclideanHalfSpace 3) {x : (H.event i).transition.trace.tubes.core //
        x ∉ (H.event i).transition.trace.retainedCore} :=
    (H.event i).transition.coreOpensCharts (H.event i).transition.trace.discardedCoreOpen
  let : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall := (H.event i).transition.ballCharts
  have hseam : ∀ (b : {b : (H.event i).transition.trace.tubes.Boundary //
        (H.event i).transition.trace.capDiscarded b}) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2),
      ContMDiffAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel J ∞ ((H.event i).transition.trace.discardedDesc fCore fCap hboundary)
        ((H.event i).transition.trace.discardedCap b.1 b.2 (Topology.Manifold.sphereToThreeBall y)) := by
    intro b y
    have hs := G.discardedDesc_contMDiffOn_of_collar_profile J fCore fCap hboundary
      b.1 b.2 (c b) (hwidth b) (capSide b) (hcore b) (hcap b)
      (profile b) (hsmooth b) (hprofileCore b) (hprofileCap b)
    have hy : (H.event i).transition.trace.discardedCap b.1 b.2 (Topology.Manifold.sphereToThreeBall y) ∈
        (c b).neighborhood := by
      rw [← (c b).zero_eq y]
      exact ((c b).toDiffeomorph
        (y, ⟨0, neg_lt_zero.mpr (c b).radius_pos, (c b).radius_pos⟩)).2
    exact hs.contMDiffAt ((c b).neighborhood.isOpen.mem_nhds hy)
  intro d
  have hd : d ∈ range (H.event i).transition.trace.discardedCoreInclusion ∪
      (⋃ b : {b : (H.event i).transition.trace.tubes.Boundary //
        (H.event i).transition.trace.capDiscarded b},
        range ((H.event i).transition.trace.discardedCap b.1 b.2)) := by
    rw [(H.event i).transition.trace.discardedCoreInclusion_union_discardedCaps]
    exact mem_univ d
  rcases hd with ⟨x, rfl⟩ | hd
  · rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint x with hx | hx
    · exact (H.event i).transition.discardedDesc_contMDiffAt_core_of_isInteriorPoint
        J fCore fCap hboundary le_rfl x hx (hfCore x hx)
    · obtain ⟨b, hb, y, hy⟩ :=
        (H.event i).transition.discardedCoreInclusion_eq_discardedCap_boundary_of_isBoundaryPoint
          x hx
      rw [hy]
      exact hseam ⟨b, hb⟩ y
  · obtain ⟨b, x, rfl⟩ := mem_iUnion.mp hd
    rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint x with hx | hx
    · exact (H.event i).transition.discardedDesc_contMDiffAt_cap_of_isInteriorPoint
        J fCore fCap hboundary le_rfl b x hx (hfCap b x hx)
    · have hxBoundary : x ∈ (𝓡∂ 3).boundary Topology.Manifold.ThreeBall := hx
      rw [(H.event i).transition.ball_boundary] at hxBoundary
      obtain ⟨y, rfl⟩ := hxBoundary
      exact hseam b y

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord

universe u

private theorem injective_mfderiv_of_comp_isSmoothEmbedding
    {B D Y : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 3) B]
    [TopologicalSpace D] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace D]
    [TopologicalSpace Y] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Y]
    {f : D → Y} (hf : ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f)
    (j : B → D) (k : B → Y)
    (hj : IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ j)
    (hk : IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ k)
    (heq : f ∘ j = k) (x : B) :
    Injective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f (j x)) := by
  have hd : (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (f ∘ j) x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel k x := by rw [heq]
  rw [mfderiv_comp x (hf.mdifferentiable (by simp) _) (hj.contMDiff.mdifferentiable (by simp) _)] at hd
  have hi : Injective ((mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f (j x)).comp
      (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel j x)) := by
    rw [hd]
    exact hk.isImmersion.isImmersionAt x |>.mfderiv_injective (by simp)
  change Injective ((mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f (j x)) ∘
    (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel j x)) at hi
  exact Function.Injective.of_comp_right
    (f := (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f (j x)))
    (g := (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel j x)) hi
    (DifferentialGeometry.Topology.Manifold.bijective_mfderiv_of_isImmersionAt
      (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel j x (hj.isImmersion.isImmersionAt x) (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])).surjective

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Y] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Y]
  [hCompact : CompactSpace {x : (H.event i).transition.trace.tubes.core //
    x ∉ (H.event i).transition.trace.retainedCore}]
  (fCore : C({x : (H.event i).transition.trace.tubes.core //
    x ∉ (H.event i).transition.trace.retainedCore}, Y))
  (fCap : (b : {b : (H.event i).transition.trace.tubes.Boundary //
    (H.event i).transition.trace.capDiscarded b}) → C(Topology.Manifold.ThreeBall, Y))
  (hboundary : ∀ (b : {b : (H.event i).transition.trace.tubes.Boundary //
      (H.event i).transition.trace.capDiscarded b}) (s : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2),
    fCap b (Topology.Manifold.sphereToThreeBall s) = fCore
      ⟨(H.event i).transition.trace.tubes.coreBoundarySphere b.1
          ((H.event i).transition.trace.capping.attaching b.1 s),
        (H.event i).transition.trace.capDiscarded_coreBoundarySphere_not_mem_retainedCore
          b.1 b.2 _⟩)

include hCompact in
theorem exists_discardedDesc_diffeomorph_of_collar_profiles
    (hfCore : let : ChartedSpace (EuclideanHalfSpace 3) {x : (H.event i).transition.trace.tubes.core //
          x ∉ (H.event i).transition.trace.retainedCore} :=
        (H.event i).transition.coreOpensCharts (H.event i).transition.trace.discardedCoreOpen
      IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ fCore)
    (hfCap : let : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall := (H.event i).transition.ballCharts
      ∀ b, IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fCap b))
    (hinter : ∀ b, range fCore ∩ range (fCap b) = range (fCap b ∘ Topology.Manifold.sphereToThreeBall))
    (hdisj : Pairwise fun b c => Disjoint (range (fCap b)) (range (fCap c)))
    (hcover : range fCore ∪ (⋃ b, range (fCap b)) = univ)
    (c : (b : {b : (H.event i).transition.trace.tubes.Boundary //
        (H.event i).transition.trace.capDiscarded b}) →
      DifferentialGeometry.Topology.SmoothTwoSidedCollar (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (fun s : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 =>
          (H.event i).transition.trace.discardedCap b.1 b.2 (Topology.Manifold.sphereToThreeBall s)))
    (hwidth : ∀ b, (c b).radius ≤ cuttingCollarWidth (G.delta b.1.1))
    (capSide : (b : {b : (H.event i).transition.trace.tubes.Boundary //
        (H.event i).transition.trace.capDiscarded b}) →
      {q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × DifferentialGeometry.Topology.symmetricOpenInterval (c b).radius //
        q.2.val ≤ 0} → Topology.Manifold.ThreeBall)
    (hcore : ∀ b q (hq : 0 ≤ q.2.val), (c b).toFun q = G.discardedCoreCollar b.1 b.2
      ((H.event i).transition.trace.capping.attaching b.1 q.1,
        ⟨q.2.val, hq, q.2.property.2.trans_le (hwidth b)⟩))
    (hcap : ∀ b q (hq : q.2.val ≤ 0), (c b).toFun q =
      (H.event i).transition.trace.discardedCap b.1 b.2 (capSide b ⟨q, hq⟩))
    (profile : (b : {b : (H.event i).transition.trace.tubes.Boundary //
        (H.event i).transition.trace.capDiscarded b}) →
      DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × DifferentialGeometry.Topology.symmetricOpenInterval (c b).radius → Y)
    (hsmooth : ∀ b, ContMDiff ((𝓡 2).prod 𝓘(ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (profile b))
    (hprofileCore : ∀ b q (hq : 0 ≤ q.2.val), profile b q = fCore
      ⟨G.coreCollar b.1 ((H.event i).transition.trace.capping.attaching b.1 q.1,
          ⟨q.2.val, hq, q.2.property.2.trans_le (hwidth b)⟩),
        G.coreCollar_not_mem_retainedCore_of_capDiscarded b.1 b.2 Topology.SphericalCapping.sphereNorth _⟩)
    (hprofileCap : ∀ b q (hq : q.2.val ≤ 0), profile b q = fCap b (capSide b ⟨q, hq⟩)) :
    ∃ e : Diffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).discarded.Carrier Y ∞,
      (e : (H.event i).discarded.Carrier → Y) =
        (H.event i).transition.trace.discardedDesc fCore fCap hboundary ∧
      (∀ x, e ((H.event i).transition.trace.discardedCoreInclusion x) = fCore x) ∧
      ∀ b x, e ((H.event i).transition.trace.discardedCap b.1 b.2 x) = fCap b x := by
  let : ChartedSpace (EuclideanHalfSpace 3) (H.event i).transition.trace.tubes.core :=
    (H.event i).transition.coreCharts
  let : IsManifold (𝓡∂ 3) ∞ (H.event i).transition.trace.tubes.core :=
    (H.event i).transition.coreSmooth
  let : ChartedSpace (EuclideanHalfSpace 3) {x : (H.event i).transition.trace.tubes.core //
      x ∉ (H.event i).transition.trace.retainedCore} :=
    (H.event i).transition.coreOpensCharts (H.event i).transition.trace.discardedCoreOpen
  let : IsManifold (𝓡∂ 3) ∞ {x : (H.event i).transition.trace.tubes.core //
      x ∉ (H.event i).transition.trace.retainedCore} :=
    inferInstanceAs (IsManifold (𝓡∂ 3) ∞ (H.event i).transition.trace.discardedCoreOpen)
  let : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall := (H.event i).transition.ballCharts
  let : IsManifold (𝓡∂ 3) ∞ Topology.Manifold.ThreeBall := (H.event i).transition.ballSmooth
  let f := (H.event i).transition.trace.discardedDesc fCore fCap hboundary
  have hf : ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f :=
    G.discardedDesc_contMDiff_of_collar_profiles DifferentialGeometry.Topology.Manifold.Background.ThreeModel fCore fCap hboundary
      (fun x _ => hfCore.contMDiff x) (fun b x _ => (hfCap b).contMDiff x)
      c hwidth capSide hcore hcap profile hsmooth hprofileCore hprofileCap
  have hD : ∀ y, Injective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f y) := by
    intro y
    have hy : y ∈ range (H.event i).transition.trace.discardedCoreInclusion ∪
        ⋃ b : {b : (H.event i).transition.trace.tubes.Boundary //
          (H.event i).transition.trace.capDiscarded b},
          range ((H.event i).transition.trace.discardedCap b.1 b.2) := by
      rw [(H.event i).transition.trace.discardedCoreInclusion_union_discardedCaps]
      exact mem_univ _
    rcases hy with ⟨x, rfl⟩ | hy
    · exact injective_mfderiv_of_comp_isSmoothEmbedding hf _ _ (H.event i).transition.discardedCoreInclusion_isSmoothEmbedding hfCore
        (funext ((H.event i).transition.trace.discardedDesc_core fCore fCap hboundary)) x
    · obtain ⟨b, x, rfl⟩ := mem_iUnion.mp hy
      exact injective_mfderiv_of_comp_isSmoothEmbedding hf _ _ ((H.event i).transition.discardedCap_isSmoothEmbedding b.1 b.2) (hfCap b)
        (funext ((H.event i).transition.trace.discardedDesc_cap fCore fCap hboundary b)) x
  have hlocal : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv f hf hD rfl
  have hbij : Bijective f :=
    ⟨(H.event i).transition.trace.discardedDesc_injective_of_cap_intersections fCore fCap hboundary
      hfCore.isEmbedding.injective (fun b => (hfCap b).isEmbedding.injective) hinter hdisj,
      (H.event i).transition.trace.discardedDesc_surjective_of_cover fCore fCap hboundary hcover⟩
  exact ⟨hlocal.diffeomorphOfBijective hbij, rfl,
    (H.event i).transition.trace.discardedDesc_core fCore fCap hboundary,
    (H.event i).transition.trace.discardedDesc_cap fCore fCap hboundary⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord
