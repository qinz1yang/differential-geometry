module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DiscardedCapModelTransport
public import DifferentialGeometry.Topology.ThreeManifold.SphericalModelOrientation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DiscardedModelGeometry
public import DifferentialGeometry.Topology.ThreeManifold.AntipodalPresentation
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
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem exists_oriented_discardedCap_model_collar_of_projective_cap_cover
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
    ∃ (G : SphericalSpaceFormGroup)
      (e : (D.toClosedOrientedManifold.component component).Carrier
        ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ G.manifold.Carrier)
      (H : SphericalSpaceFormGroup)
      (τ : G.manifold.Carrier ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ H.manifold.Carrier)
      (f : ClosedOrientedManifold.OrientedDiffeomorph
        (D.toClosedOrientedManifold.component component).toClosedOrientedManifold H.manifold.toClosedOrientedManifold)
      (fCap : C(Manifold.ThreeBall,G.manifold.Carrier))
      (profile : C(DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × symmetricOpenInterval c.radius,G.manifold.Carrier))
      (fCap' : C(Manifold.ThreeBall,H.manifold.Carrier))
      (profile' : C(DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × symmetricOpenInterval c.radius,H.manifold.Carrier)),
      (G = SphericalSpaceFormGroup.trivial ∨ G = SphericalSpaceFormGroup.antipodal) ∧
      f.1 = e.trans τ ∧
      ((H = G ∧ HEq τ (Diffeomorph.refl DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.manifold.Carrier ∞)) ∨
        τ.preservesOrientation G.manifold.orientation.opposite H.manifold.orientation) ∧
      (∀ x, fCap' x = τ (fCap x)) ∧ (∀ q, profile' q = τ (profile q)) ∧
      (∀ x : Manifold.ThreeBall, (e.symm (fCap x)).val = E.trace.discardedCap boundary hdiscarded x) ∧
      (∀ q, (e.symm (profile q)).val = c.toFun q) ∧
      IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ fCap' ∧
      (∀ x : Manifold.ThreeBall, (f.1.symm (fCap' x)).val = E.trace.discardedCap boundary hdiscarded x) ∧
      (∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, (f.1.symm (fCap' (Manifold.sphereToThreeBall z))).val =
        E.trace.discardedCoreInclusion
          ⟨E.trace.tubes.coreBoundarySphere boundary (E.trace.capping.attaching boundary z),
            E.trace.capDiscarded_coreBoundarySphere_not_mem_retainedCore boundary hdiscarded _⟩) ∧
      ContMDiff ((𝓡 2).prod 𝓘(ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ profile' ∧
      (∀ q, (f.1.symm (profile' q)).val = c.toFun q) ∧
      (∀ q (hq : q.2.val ≤ 0), profile' q = fCap' (capSide ⟨q,hq⟩)) ∧
      isStandardFactor (D.toClosedOrientedManifold.component component) := by
  let : ChartedSpace (EuclideanHalfSpace 3) Manifold.ThreeBall := E.ballCharts
  have hp : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ pr.quotient :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
      pr.quotient pr.smooth (fun x => (pr.local_diffeo x).injective) rfl
  obtain h | h := DifferentialGeometry.Topology.ThreeManifold.exists_sphere_or_projective_diffeomorph_of_cap_cover
    pr.quotient hp pr.onto pr.fibers b F B hb hF hB hcover
  · obtain ⟨e₀,a,ha,hBe,U,hU,hBU,hUs,hEq⟩ := h
    obtain ⟨d⟩ := exists_orientedDiffeomorph_standardThreeSphere_of_subsingleton_group
      SphericalSpaceFormGroup.trivial SphericalSpaceFormGroup.subsingleton_trivial
    let e := (e₀.trans standardThreeSphereLiftDiffeomorph.{0}).trans d.1.symm
    obtain ⟨H,τ,f,fCap,profile,fCap',profile',h⟩ :=
      E.exists_oriented_discardedCap_model_collar_of_spherical_diffeomorph component
        SphericalSpaceFormGroup.trivial e boundary hdiscarded hcomponent c capSide hcap
    exact ⟨SphericalSpaceFormGroup.trivial,e,H,τ,f,fCap,profile,fCap',profile',Or.inl rfl,h⟩
  · obtain ⟨e₀,G,R,hG,hGF,hR,hBe,heF,heBall,hFc,hFs,U,hU,hGU,hUF,hEq⟩ := h
    obtain ⟨d,hd,hdi⟩ := SphericalSpaceFormGroup.exists_antipodal_diffeomorph_of_presentation
      pr.quotient hp pr.onto pr.fibers
    let e := e₀.trans d.symm
    obtain ⟨H,τ,f,fCap,profile,fCap',profile',h⟩ :=
      E.exists_oriented_discardedCap_model_collar_of_spherical_diffeomorph component
        SphericalSpaceFormGroup.antipodal e boundary hdiscarded hcomponent c capSide hcap
    exact ⟨SphericalSpaceFormGroup.antipodal,e,H,τ,f,fCap,profile,fCap',profile',Or.inr rfl,h⟩

end DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
