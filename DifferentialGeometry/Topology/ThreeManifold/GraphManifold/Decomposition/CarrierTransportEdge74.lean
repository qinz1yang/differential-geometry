import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportCircle74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeCircleBinderECM

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section Generic

variable {EN HN EN' HN' : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [NormedAddCommGroup EN'] [NormedSpace ℝ EN'] [TopologicalSpace HN']
  {I : ModelWithCorners ℝ EN HN} {I' : ModelWithCorners ℝ EN' HN'} {N N' : Type*}
  [TopologicalSpace N] [ChartedSpace HN N] [TopologicalSpace N'] [ChartedSpace HN' N']

theorem _root_.Diffeomorph.image_restrictOpens74 (Φ : N ≃ₘ⟮I, I'⟯ N') (U : Opens N)
    (Q : U → Prop) :
    Subtype.val '' {x : Φ.imageOpens74 U | Q (Φ.restrictOpens74 U x)} =
      Φ '' (Subtype.val '' {y : U | Q y}) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Φ.restrictOpens74 U x, ⟨_, hx, rfl⟩, Φ.apply_symm_apply x.1⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨(Φ.restrictOpens74 U).symm y, ?_, rfl⟩
    change Q (Φ.restrictOpens74 U ((Φ.restrictOpens74 U).symm y))
    rw [Diffeomorph.apply_symm_apply]
    exact hy

end Generic

variable {W₀ W₁ : CompactCarrier.{u}}

theorem isSmoothEmbedding_comp_carrier {EQ HQ : Type*} [NormedAddCommGroup EQ]
    [NormedSpace ℝ EQ] [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ} {Q : Type*}
    [TopologicalSpace Q] [ChartedSpace HQ Q]
    (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier) (hk : W₀.kind = W₁.kind)
    {φ : Q → W₀.Carrier} (hφ : IsSmoothEmbedding IQ W₀.model ∞ φ) :
    IsSmoothEmbedding IQ W₁.model ∞ (e ∘ φ) := by
  cases W₀
  cases W₁
  dsimp only at hk
  subst hk
  exact hφ.diffeomorph_comp e

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

attribute [local instance] diskChartsBase

variable {W₀ W₁ : CompactCarrier.{u}}

def EdgeBundle.mapCarrier74 (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (hk : W₀.kind = W₁.kind) (P : EdgeBundle W₀) : EdgeBundle W₁ where
  Base := P.Base
  source := e.imageOpens74 P.source
  source_interior := by
    rw [← image_interior_carrier e]
    exact image_mono P.source_interior
  proj := P.proj.comp ⟨e.restrictOpens74 P.source, (e.restrictOpens74 P.source).continuous⟩
  proj_smooth := P.proj_smooth.comp (e.restrictOpens74 P.source).contMDiff
  proj_submersion x := by
    have hp : MDifferentiableAt W₀.model (𝓡 1) P.proj (e.restrictOpens74 P.source x) :=
      (P.proj_smooth _).mdifferentiableAt (by simp)
    have hr : MDifferentiableAt W₁.model W₀.model (e.restrictOpens74 P.source) x :=
      (e.restrictOpens74 P.source).mdifferentiable (by simp) x
    change Surjective (mfderiv W₁.model (𝓡 1) (P.proj ∘ e.restrictOpens74 P.source) x)
    rw [mfderiv_comp x hp hr]
    exact (P.proj_submersion _).comp (mfderiv_diffeo_bijective _ x).2
  height := P.height ∘ e.restrictOpens74 P.source
  height_smooth := P.height_smooth.comp (e.restrictOpens74 P.source).contMDiff
  level := P.level
  rank_two x hx := by
    have hp : MDifferentiableAt W₀.model (𝓡 1) P.proj (e.restrictOpens74 P.source x) :=
      (P.proj_smooth _).mdifferentiableAt (by simp)
    have hh : MDifferentiableAt W₀.model 𝓘(ℝ, ℝ) P.height (e.restrictOpens74 P.source x) :=
      (P.height_smooth _).mdifferentiableAt (by simp)
    have hr : MDifferentiableAt W₁.model W₀.model (e.restrictOpens74 P.source) x :=
      (e.restrictOpens74 P.source).mdifferentiable (by simp) x
    have e1 := mfderiv_comp x hp hr
    have e2 := mfderiv_comp x hh hr
    intro ab
    obtain ⟨w, hw⟩ := P.rank_two (e.restrictOpens74 P.source x) hx ab
    obtain ⟨v, rfl⟩ := (mfderiv_diffeo_bijective (e.restrictOpens74 P.source) x).2 w
    refine ⟨v, ?_⟩
    change (mfderiv W₁.model (𝓡 1) (P.proj ∘ e.restrictOpens74 P.source) x v,
      mfderiv W₁.model 𝓘(ℝ, ℝ) (P.height ∘ e.restrictOpens74 P.source) x v) = ab
    rw [e1, e2]
    exact hw
  proper K hK := by
    have h := e.image_restrictOpens74 P.source (fun y => P.proj y ∈ K ∧ P.height y ≤ P.level)
    change IsCompact (Subtype.val '' {x : e.imageOpens74 P.source |
      P.proj (e.restrictOpens74 P.source x) ∈ K ∧
        P.height (e.restrictOpens74 P.source x) ≤ P.level})
    rw [h]
    exact (P.proper K hK).image e.continuous
  fibre_disk c := by
    obtain ⟨φ, hφ, hr⟩ := P.fibre_disk c
    refine ⟨e ∘ φ, isSmoothEmbedding_comp_carrier e hk hφ, ?_⟩
    have h := e.image_restrictOpens74 P.source (fun y => P.proj y = c ∧ P.height y ≤ P.level)
    change range (e ∘ φ) = Subtype.val '' {x : e.imageOpens74 P.source |
      P.proj (e.restrictOpens74 P.source x) = c ∧
        P.height (e.restrictOpens74 P.source x) ≤ P.level}
    rw [h, range_comp, hr]
  cbase := P.cbase
  cbase_compact := P.cbase_compact
  cbase_domain := P.cbase_domain

theorem EdgeBundle.mapCarrier74_edgePiece (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (hk : W₀.kind = W₁.kind) (P : EdgeBundle W₀) :
    (P.mapCarrier74 e hk).edgePiece = e '' P.edgePiece :=
  e.image_restrictOpens74 P.source (fun y => P.proj y ∈ P.cbase ∧ P.height y ≤ P.level)

theorem EdgeBundle.mapCarrier74_height (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (hk : W₀.kind = W₁.kind) (P : EdgeBundle W₀) (x : (P.mapCarrier74 e hk).source) :
    (P.mapCarrier74 e hk).height x = P.height (e.restrictOpens74 P.source x) ∧
      (P.mapCarrier74 e hk).proj x = P.proj (e.restrictOpens74 P.source x) :=
  ⟨rfl, rfl⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
