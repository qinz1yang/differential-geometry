module

public import DifferentialGeometry.Analysis.Calculus.Inverse.HalfSpaceLocalOnto
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFinitePatch
public import DifferentialGeometry.Geometry.Hyperbolic.Cusp
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspBoundaryGeometry
public import DifferentialGeometry.Topology.Manifold.Diffeomorph.InvFunOnSmooth
public import DifferentialGeometry.Geometry.Collapse.CuspEmbeddingOpenImage
public import DifferentialGeometry.Geometry.Collapse.CuspEmbeddingFiniteJet

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {δ : ℝ} {X : Set W.Carrier}

theorem CuspEmbedding.injOn_cuspDomain (e : CuspEmbedding W g K δ X) :
    InjOn e.toFun cuspDomain := by
  intro x hx y hy hxy
  have h := e.isEmbedding.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy
  exact congrArg Subtype.val h

theorem CuspEmbedding.contMDiffOn_invFunOn (e : CuspEmbedding W g K δ X) :
    ContMDiffOn W.model halfCollarModel 1 (invFunOn e.toFun cuspDomain)
      (e.toFun '' cuspDomain) :=
  Topology.Manifold.contMDiffOn_invFunOn_of_isInvertible_mfderiv isOpen_cuspDomain
    (e.contMDiffOn.of_le (by exact_mod_cast Nat.le_add_left 1 K)) e.injOn_cuspDomain
    (fun _ hV hVo => e.isOpen_image hVo hV) fun _ hp => e.isInvertible_mfderiv hp

theorem CuspEmbedding.contMDiffOn_height (e : CuspEmbedding W g K δ X) :
    ContMDiffOn W.model 𝓘(ℝ, ℝ) 1 (fun y => (invFunOn e.toFun cuspDomain y).2.val 0)
      (e.toFun '' cuspDomain) := by
  have hz : ContMDiff halfCollarModel 𝓘(ℝ, ℝ) 1
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∘ (𝓡∂ 1) ∘
        Prod.snd) :=
    (ContinuousLinearMap.contMDiff _).comp ((𝓡∂ 1).contMDiff.comp
      (contMDiff_snd (M := Topology.Torus) (N := EuclideanHalfSpace 1)))
  exact hz.comp_contMDiffOn e.contMDiffOn_invFunOn

theorem CuspEmbedding.exists_partialDiffeomorph_cuspDomain (e : CuspEmbedding W g K δ X) :
    ∃ Φ : PartialDiffeomorph halfCollarModel W.model CuspHalfSpace W.Carrier 1,
      Φ.source = cuspDomain ∧ Φ.target = e.toFun '' cuspDomain ∧ EqOn e.toFun Φ cuspDomain ∧
      EqOn Φ.symm (invFunOn e.toFun cuspDomain) (e.toFun '' cuspDomain) :=
  ⟨{ toFun := e.toFun
     invFun := invFunOn e.toFun cuspDomain
     source := cuspDomain
     target := e.toFun '' cuspDomain
     map_source' := fun _ hx => mem_image_of_mem _ hx
     map_target' := fun _ hy => invFunOn_mem hy
     left_inv' := fun _ hx => e.injOn_cuspDomain.leftInvOn_invFunOn hx
     right_inv' := fun _ hy => invFunOn_eq hy
     open_source := isOpen_cuspDomain
     open_target := e.isOpen_image_openness
     contMDiffOn_toFun := e.contMDiffOn.of_le (by exact_mod_cast Nat.le_add_left 1 K)
     contMDiffOn_invFun := e.contMDiffOn_invFunOn }, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem CuspEmbedding.exists_lift (e : CuspEmbedding W g K δ X) {γ : ℝ → W.Carrier}
    {s : Set ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) W.model 1 γ s)
    (hγU : MapsTo γ s (e.toFun '' cuspDomain)) :
    ∃ c : ℝ → CuspHalfSpace, ContMDiffOn 𝓘(ℝ, ℝ) halfCollarModel 1 c s ∧ MapsTo c s cuspDomain ∧
      ∀ t ∈ s, e.toFun (c t) = γ t :=
  ⟨invFunOn e.toFun cuspDomain ∘ γ, e.contMDiffOn_invFunOn.comp hγ hγU,
    fun _ ht => invFunOn_mem (hγU ht), fun _ ht => invFunOn_eq (hγU ht)⟩

end DifferentialGeometry.Geometry.Collapse
