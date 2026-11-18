module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransport

@[expose] public section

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

def _root_.Diffeomorph.imageOpens (Φ : N ≃ₘ⟮I, I'⟯ N') (U : Opens N) : Opens N' :=
  ⟨Φ '' U, Φ.toHomeomorph.isOpenMap _ U.isOpen⟩

def _root_.Diffeomorph.restrictOpens (Φ : N ≃ₘ⟮I, I'⟯ N') (U : Opens N) :
    Φ.imageOpens U ≃ₘ⟮I', I⟯ U where
  toFun y := ⟨Φ.symm y.1, by
    obtain ⟨x, hx, hxy⟩ := y.2
    rw [← hxy, Φ.symm_apply_apply]
    exact hx⟩
  invFun x := ⟨Φ x.1, ⟨x.1, x.2, rfl⟩⟩
  left_inv y := Subtype.ext (Φ.apply_symm_apply y.1)
  right_inv x := Subtype.ext (Φ.symm_apply_apply x.1)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff U _).mp
    (Φ.symm.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (Φ.imageOpens U) _).mp
    (Φ.contMDiff.comp contMDiff_subtype_val)

theorem _root_.Diffeomorph.restrictOpens_val (Φ : N ≃ₘ⟮I, I'⟯ N') (U : Opens N)
    (y : Φ.imageOpens U) : (Φ.restrictOpens U y : N) = Φ.symm y :=
  rfl

def _root_.Diffeomorph.restrictPreimage (Φ : N ≃ₘ⟮I, I'⟯ N') (V : Opens N') :
    Opens.comap ⟨Φ, Φ.continuous⟩ V ≃ₘ⟮I, I'⟯ V where
  toFun x := ⟨Φ x.1, x.2⟩
  invFun y := ⟨Φ.symm y.1, by
    change Φ (Φ.symm y.1) ∈ V
    rw [Φ.apply_symm_apply]
    exact y.2⟩
  left_inv x := Subtype.ext (Φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (Φ.apply_symm_apply y.1)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff V _).mp
    (Φ.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (Opens.comap ⟨Φ, Φ.continuous⟩ V) _).mp
    (Φ.symm.contMDiff.comp contMDiff_subtype_val)

end Generic

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W₀ W₁ : CompactCarrier.{u}}

def CircleBundle.mapCarrier (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier)
    (R : CircleBundle W₀) : CircleBundle W₁ where
  Base := R.Base
  domain := e.imageOpens R.domain
  domain_interior := by
    exact (image_mono R.domain_interior).trans (le_of_eq
      (show e '' (W₀.interior : Set W₀.Carrier) = (W₁.interior : Set W₁.Carrier) from
        e.image_interior (by simp)))
  proj := R.proj.comp ⟨e.restrictOpens R.domain, (e.restrictOpens R.domain).continuous⟩
  proj_smooth := R.proj_smooth.comp (e.restrictOpens R.domain).contMDiff
  proj_submersion x := by
    have hp : MDifferentiableAt W₀.model (𝓡 2) R.proj (e.restrictOpens R.domain x) :=
      (R.proj_smooth _).mdifferentiableAt (by simp)
    have hr : MDifferentiableAt W₁.model W₀.model (e.restrictOpens R.domain) x :=
      (e.restrictOpens R.domain).mdifferentiable (by simp) x
    change Surjective (mfderiv W₁.model (𝓡 2) (R.proj ∘ e.restrictOpens R.domain) x)
    rw [mfderiv_comp x hp hr]
    exact (R.proj_submersion _).comp (mfderiv_diffeo_bijective _ x).2
  neighborhood := R.neighborhood
  mem_neighborhood := R.mem_neighborhood
  trivialization c := ((e.restrictOpens R.domain).restrictPreimage
    (Opens.comap R.proj (R.neighborhood c))).trans (R.trivialization c)
  projection_trivialization c x := R.projection_trivialization c _
  cbase := R.cbase
  cbase_compact := R.cbase_compact

section CircleTransport

variable (e : W₀.Carrier ≃ₘ⟮W₀.model, W₁.model⟯ W₁.Carrier) (R : CircleBundle W₀)

theorem CircleBundle.mapCarrier_domain :
    ((R.mapCarrier e).domain : Set W₁.Carrier) = e '' R.domain :=
  rfl

theorem CircleBundle.mapCarrier_proj (x : (R.mapCarrier e).domain) :
    (R.mapCarrier e).proj x = R.proj (e.restrictOpens R.domain x) :=
  rfl

theorem CircleBundle.mapCarrier_region :
    (R.mapCarrier e).region = e '' R.region := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e.restrictOpens R.domain x, ⟨_, hx, rfl⟩, e.apply_symm_apply x.1⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨(e.restrictOpens R.domain).symm z, ?_, rfl⟩
    change R.proj (e.restrictOpens R.domain ((e.restrictOpens R.domain).symm z)) ∈ R.cbase
    rw [Diffeomorph.apply_symm_apply]
    exact hz

theorem CircleBundle.mapCarrier_fibre (c : R.Base) :
    (R.mapCarrier e).fibre c = e '' R.fibre c := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e.restrictOpens R.domain x, ⟨_, hx, rfl⟩, e.apply_symm_apply x.1⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨(e.restrictOpens R.domain).symm z, ?_, rfl⟩
    change R.proj (e.restrictOpens R.domain ((e.restrictOpens R.domain).symm z)) = c
    rw [Diffeomorph.apply_symm_apply]
    exact hz

end CircleTransport

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
