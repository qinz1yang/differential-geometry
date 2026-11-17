module

public import DifferentialGeometry.Topology.Embedding.CrossModelHalfSpace
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopModel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeCircleRestriction
public import DifferentialGeometry.Topology.Connected.OpenMap
public import DifferentialGeometry.Topology.Manifold.Submersion.CircleFiber
public import DifferentialGeometry.Analysis.Calculus.Manifold.Diffeomorph
public import DifferentialGeometry.Geometry.Manifold.SmoothEmbedding

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

section Connected

variable {X : Type} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold I3 ∞ X]

end Connected

section Transport

variable {X : Type} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold I3 ∞ X]
  {W : CompactCarrier.{0}}

omit [IsManifold I3 ∞ X] in
theorem isSmoothEmbedding_sphere_comp_carrier74 (ψ : X ≃ₘ⟮I3, W.model⟯ W.Carrier)
    {φ : ClosureSphere.{0} → X} (hφ : IsSmoothEmbedding (𝓡 2) I3 ∞ φ) :
    IsSmoothEmbedding (𝓡 2) W.model ∞ (ψ ∘ φ) :=
  DifferentialGeometry.Geometry.Manifold.isSmoothEmbedding_comp_diffeomorph_of_closed (EuclideanSpace.single 0 1)
    (by
      intro h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
      simp at h1)
    (fun v => modelWithCornersSelf_shift_range _) ψ hφ

variable (ψ : X ≃ₘ⟮I3, W.model⟯ W.Carrier) (hW : W.model.boundary W.Carrier = ∅)

def loopRegionOfDiffeo {O : Set X} (hO : IsOpen O) (hc : IsCompact O)
    (hconn : IsPreconnected O) : LoopRegion W where
  O := ψ '' O
  isClopen := ⟨(hc.image ψ.continuous).isClosed, ψ.toHomeomorph.isOpenMap _ hO⟩
  interior := fun y _ => by
    have : BoundarylessManifold W.model W.Carrier :=
      ModelWithCorners.Boundaryless.of_boundary_eq_empty hW
    exact BoundarylessManifold.isInteriorPoint
  connected := hconn.image _ ψ.continuous.continuousOn

omit [IsManifold I3 ∞ X] in
theorem loopProjOfDiffeo_smooth {O : Set X} {p : X → Circle}
    (hp : ContMDiffOn I3 (𝓡 1) ∞ p O) :
    ContMDiffOn W.model (𝓡 1) ∞ (p ∘ ψ.symm) (ψ '' O) :=
  hp.comp ψ.symm.contMDiff.contMDiffOn (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    simpa using hx)

def SphereLoopExit.ofDiffeo {O : Set X} (hO : IsOpen O) (hc : IsCompact O)
    (hconn : IsPreconnected O) {p : X → Circle} (hp : ContMDiffOn I3 (𝓡 1) ∞ p O)
    (hsub : ∀ x ∈ O, Surjective (mfderiv I3 (𝓡 1) p x)) {emb : ClosureSphere.{0} → X}
    (hemb : IsSmoothEmbedding (𝓡 2) I3 ∞ emb) (hrange : range emb = {x | x ∈ O ∧ p x = 1}) :
    SphereLoopExit W where
  region := loopRegionOfDiffeo ψ hW hO hc hconn
  p := p ∘ ψ.symm
  fibre := ψ ∘ emb
  p_smooth := loopProjOfDiffeo_smooth ψ hp
  p_sub := DifferentialGeometry.Analysis.surjective_mfderiv_comp_diffeomorph_symm ψ hO hp hsub
  fibre_embedding := isSmoothEmbedding_sphere_comp_carrier74 ψ hemb
  fibre_range := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      have hz : emb z ∈ {x | x ∈ O ∧ p x = 1} := hrange ▸ mem_range_self z
      exact ⟨⟨emb z, hz.1, rfl⟩, by simpa using hz.2⟩
    · rintro ⟨⟨x, hxO, rfl⟩, hp1⟩
      have hx : x ∈ range emb := by
        rw [hrange]
        exact ⟨hxO, by simpa using hp1⟩
      obtain ⟨z, rfl⟩ := hx
      exact ⟨z, rfl⟩

def TorusLoopExit.ofDiffeo {O : Set X} (hO : IsOpen O) (hc : IsCompact O)
    (hconn : IsPreconnected O) {p : X → Circle} (hp : ContMDiffOn I3 (𝓡 1) ∞ p O)
    (hsub : ∀ x ∈ O, Surjective (mfderiv I3 (𝓡 1) p x)) {emb : Torus → X}
    (hemb : IsSmoothEmbedding torusModel I3 ∞ emb) (hrange : range emb = {x | x ∈ O ∧ p x = 1}) :
    TorusLoopExit W where
  region := loopRegionOfDiffeo ψ hW hO hc hconn
  p := p ∘ ψ.symm
  fibre := ψ ∘ emb
  p_smooth := loopProjOfDiffeo_smooth ψ hp
  p_sub := DifferentialGeometry.Analysis.surjective_mfderiv_comp_diffeomorph_symm ψ hO hp hsub
  fibre_embedding := DifferentialGeometry.Geometry.Manifold.isSmoothEmbedding_torus_comp_diffeomorph ψ hemb
  fibre_range := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      have hz : emb z ∈ {x | x ∈ O ∧ p x = 1} := hrange ▸ mem_range_self z
      exact ⟨⟨emb z, hz.1, rfl⟩, by simpa using hz.2⟩
    · rintro ⟨⟨x, hxO, rfl⟩, hp1⟩
      have hx : x ∈ range emb := by
        rw [hrange]
        exact ⟨hxO, by simpa using hp1⟩
      obtain ⟨z, rfl⟩ := hx
      exact ⟨z, rfl⟩

omit [IsManifold I3 ∞ X] in
theorem SphereLoopExit.ofDiffeo_O {O : Set X} (hO : IsOpen O) (hc : IsCompact O)
    (hconn : IsPreconnected O) {p : X → Circle} (hp : ContMDiffOn I3 (𝓡 1) ∞ p O)
    (hsub : ∀ x ∈ O, Surjective (mfderiv I3 (𝓡 1) p x)) {emb : ClosureSphere.{0} → X}
    (hemb : IsSmoothEmbedding (𝓡 2) I3 ∞ emb) (hrange : range emb = {x | x ∈ O ∧ p x = 1}) :
    (SphereLoopExit.ofDiffeo ψ hW hO hc hconn hp hsub hemb hrange).region.O = ψ '' O :=
  rfl

omit [IsManifold I3 ∞ X] in
theorem TorusLoopExit.ofDiffeo_O {O : Set X} (hO : IsOpen O) (hc : IsCompact O)
    (hconn : IsPreconnected O) {p : X → Circle} (hp : ContMDiffOn I3 (𝓡 1) ∞ p O)
    (hsub : ∀ x ∈ O, Surjective (mfderiv I3 (𝓡 1) p x)) {emb : Torus → X}
    (hemb : IsSmoothEmbedding torusModel I3 ∞ emb) (hrange : range emb = {x | x ∈ O ∧ p x = 1}) :
    (TorusLoopExit.ofDiffeo ψ hW hO hc hconn hp hsub hemb hrange).region.O = ψ '' O :=
  rfl

end Transport

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
