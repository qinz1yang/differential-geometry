module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DiscardedCapModelTransport
public import DifferentialGeometry.Topology.ThreeManifold.ProjectiveCapGluing
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric Manifold
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem exists_discardedCap_model_collar_of_projective_cap_cover
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Z]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Z] [T2Space Z] [CompactSpace Z]
    (pr : DifferentialGeometry.Topology.ThreeManifold.ProjectivePresentation Z)
    (component : ConnectedComponents D.Carrier)
    (b : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Z ∞)
    (F : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Z
      (D.toClosedOrientedManifold.component component).Carrier ∞)
    (B : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
      (D.toClosedOrientedManifold.component component).Carrier ∞)
    (hb : closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 ⊆ b.source)
    (hF : (b '' ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1)ᶜ ⊆ F.source)
    (hB : closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 ⊆ B.source)
    (hcover : B '' closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 ∪ F '' (b '' ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1)ᶜ = univ)
    (boundary : E.trace.tubes.Boundary) (hdiscarded : E.trace.capDiscarded boundary)
    (hcomponent : ConnectedComponents.mk
      (E.trace.discardedCap boundary hdiscarded (0 : Manifold.ThreeBall)) = component)
    (c : SmoothTwoSidedCollar (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => E.trace.discardedCap boundary hdiscarded (Manifold.sphereToThreeBall z)))
    (capSide : {q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × symmetricOpenInterval c.radius // q.2.val ≤ 0} → Manifold.ThreeBall)
    (hcap : ∀ q (hq : q.2.val ≤ 0),
      c.toFun q = E.trace.discardedCap boundary hdiscarded (capSide ⟨q,hq⟩)) :
    let : ChartedSpace (EuclideanHalfSpace 3) Manifold.ThreeBall := E.ballCharts
    (∃ (e : (D.toClosedOrientedManifold.component component).Carrier ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel,DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ S3)
      (a : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace S3 ∞)
      (fCap : C(Manifold.ThreeBall,S3)) (profile : C(DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × symmetricOpenInterval c.radius,S3)),
      a.source = univ ∧ IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ fCap ∧
      (∀ x : Manifold.ThreeBall, (e.symm (fCap x)).val = E.trace.discardedCap boundary hdiscarded x) ∧
      (∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, (e.symm (fCap (Manifold.sphereToThreeBall z))).val =
        E.trace.discardedCoreInclusion
          ⟨E.trace.tubes.coreBoundarySphere boundary (E.trace.capping.attaching boundary z),
            E.trace.capDiscarded_coreBoundarySphere_not_mem_retainedCore boundary hdiscarded _⟩) ∧
      ContMDiff ((𝓡 2).prod 𝓘(ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ profile ∧
      (∀ q, (e.symm (profile q)).val = c.toFun q) ∧
      (∀ q (hq : q.2.val ≤ 0), profile q = fCap (capSide ⟨q,hq⟩)) ∧
      ∃ U : Set (D.toClosedOrientedManifold.component component).Carrier,
        IsOpen U ∧ B '' closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 ⊆ U ∧
          U ⊆ (B.symm.trans a).source ∧ EqOn e (B.symm.trans a) U) ∨
    ∃ (e : (D.toClosedOrientedManifold.component component).Carrier ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel,DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ Z)
      (G : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Z ∞)
      (R : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₘ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
      (fCap : C(Manifold.ThreeBall,Z)) (profile : C(DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × symmetricOpenInterval c.radius,Z)),
      closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 ⊆ G.source ∧
      (G '' ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1)ᶜ ⊆ F.source ∧
      R '' closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 = closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 ∧
      (∀ z ∈ closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1, e (B (R z)) = G z) ∧
      IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ fCap ∧
      (∀ x : Manifold.ThreeBall, (e.symm (fCap x)).val = E.trace.discardedCap boundary hdiscarded x) ∧
      (∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, (e.symm (fCap (Manifold.sphereToThreeBall z))).val =
        E.trace.discardedCoreInclusion
          ⟨E.trace.tubes.coreBoundarySphere boundary (E.trace.capping.attaching boundary z),
            E.trace.capDiscarded_coreBoundarySphere_not_mem_retainedCore boundary hdiscarded _⟩) ∧
      ContMDiff ((𝓡 2).prod 𝓘(ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ profile ∧
      (∀ q, (e.symm (profile q)).val = c.toFun q) ∧
      (∀ q (hq : q.2.val ≤ 0), profile q = fCap (capSide ⟨q,hq⟩)) ∧
      EqOn e.symm F (G '' ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1)ᶜ ∧
      e '' (B '' ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1) = G '' ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 ∧
      ∃ U : Set Z, IsOpen U ∧ (G '' ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1)ᶜ ⊆ U ∧
        U ⊆ F.source ∧ EqOn e.symm F U := by
  let : ChartedSpace (EuclideanHalfSpace 3) Manifold.ThreeBall := E.ballCharts
  have hp : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ pr.quotient :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
      pr.quotient pr.smooth (fun x => (pr.local_diffeo x).injective) rfl
  obtain h | h := DifferentialGeometry.Topology.ThreeManifold.exists_sphere_or_projective_diffeomorph_of_cap_cover
    pr.quotient hp pr.onto pr.fibers b F B hb hF hB hcover
  · obtain ⟨e,a,ha,hBe,U,hU,hBU,hUs,hEq⟩ := h
    obtain ⟨fCap,profile,hf,hfe,hfb,hps,hpval,hpcap⟩ :=
      E.exists_discardedCap_model_collar_of_component_diffeomorph component e boundary hdiscarded hcomponent c capSide hcap
    exact Or.inl ⟨e,a,fCap,profile,ha,hf,hfe,hfb,hps,hpval,hpcap,U,hU,hBU,hUs,hEq⟩
  · obtain ⟨e,G,R,hG,hGF,hR,hBe,heF,heBall,hFc,hFs,U,hU,hGU,hUF,hEq⟩ := h
    obtain ⟨fCap,profile,hf,hfe,hfb,hps,hpval,hpcap⟩ :=
      E.exists_discardedCap_model_collar_of_component_diffeomorph component e boundary hdiscarded hcomponent c capSide hcap
    exact Or.inr ⟨e,G,R,fCap,profile,hG,hGF,hR,hBe,hf,hfe,hfb,hps,hpval,hpcap,heF,heBall,U,hU,hGU,hUF,hEq⟩

end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
