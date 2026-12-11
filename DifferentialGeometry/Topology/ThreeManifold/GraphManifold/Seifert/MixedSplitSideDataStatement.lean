module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MixedSplitCharts
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedSide

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace MixedStage

variable {Q : ConnectedClosedOrientedManifold.{u} 3} (σ : MixedStage Q)
  {j : Fin σ.toTorus.pairing.count} {b : Bool} {h : σ.IsSplitSeam j b} (S : σ.SplitData h)
  {T : SphericalTubeSystem Q.toClosedOrientedManifold} {N : ClosedOrientedManifold.{u} 3}
  (K : SphericalCapping Q.toClosedOrientedManifold N T) (a : T.Index)

def InSplitRegion (y : σ.toTorus.cutCarrier.Carrier) : Prop :=
  y ∈ σ.toTorus.components.piece (σ.seamPiece j b) ∨
    y ∈ σ.toTorus.components.piece (σ.hostPiece j b)

structure SideData (δ₂ : ℝ) where
  port : Bool → Fin 3
  port_ne : ∀ t, port t ≠ σ.hostSide h
  port_false_ne_true : port false ≠ port true
  holonomy : Bool → (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)
  solid : Bool → (discPlanarBase.{u} 1).surface.Carrier × Circle → N.Carrier
  smooth : ∀ t, ContMDiff ((Geometrization.GraphPresentation.SurfaceModel.model (discPlanarBase.{u} 1).surface.kind).prod (𝓡 1))
    (𝓡 3) ∞ (solid t)
  mfderiv_bijective : ∀ t q, Function.Bijective (mfderiv
    ((Geometrization.GraphPresentation.SurfaceModel.model (discPlanarBase.{u} 1).surface.kind).prod (𝓡 1)) (𝓡 3) (solid t) q)
  injective : ∀ t, Function.Injective (solid t)
  collar : ∀ t (p : Torus) (s : ℝ) (hs : 0 ≤ s), s < 1 →
    solid t ((discPlanarBase.{u} 1).collar 0 (p.1, halfSpacePoint s hs), p.2) =
      Seifert.coreMap K (σ.hostMap S (planarCollarFormula 3 (port t)
        (((holonomy t p).1 : ℂ), δ₂ * s), (holonomy t p).2))
  cap_mem : ∀ t w, ∃ q, solid t q = K.cap (a, t) w
  core_mem : ∀ y : σ.toTorus.cutCarrier.Carrier, σ.InSplitRegion (j := j) (b := b) y →
    σ.toTorus.cutMap y ∈ T.core → ∃ t q, solid t q = Seifert.coreMap K (σ.toTorus.cutMap y)
  image : ∀ t q, (∃ w, solid t q = K.cap (a, t) w) ∨ ∃ y : σ.toTorus.cutCarrier.Carrier,
    σ.InSplitRegion (j := j) (b := b) y ∧ σ.toTorus.cutMap y ∈ T.core ∧
      solid t q = Seifert.coreMap K (σ.toTorus.cutMap y)
  boundary_of_eq : ∀ q q', solid false q = solid true q' →
    ElementaryPresentation.OnSolidBoundary q ∧ ElementaryPresentation.OnSolidBoundary q'

end MixedStage

def ExistsMixedSideData : Prop :=
  ∀ (Q : ConnectedClosedOrientedManifold.{u} 3) (σ : MixedStage Q)
    {j : Fin σ.toTorus.pairing.count} {b : Bool} (h : σ.IsSplitSeam j b)
    (S : σ.SplitData h) (hlin : σ.IsLinearSeam j)
    {T : SphericalTubeSystem Q.toClosedOrientedManifold} (_ : T = σ.splitSeamTube S hlin)
    {N : ClosedOrientedManifold.{u} 3}
    (K : SphericalCapping Q.toClosedOrientedManifold N T) (a : T.Index),
      ∃ δ₀ > (0 : ℝ), ∀ δ₂, 0 < δ₂ → δ₂ ≤ δ₀ → Nonempty (σ.SideData S K a δ₂)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
