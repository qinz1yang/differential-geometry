module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLCompactModelEmbedding
public import DifferentialGeometry.Topology.PiecewiseLinear.InwardPushStages
public import DifferentialGeometry.Topology.PiecewiseLinear.LocallyFiniteSupportedModification

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLOn.symm_of_supported_homeomorph {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {P : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → M}
    (hu : IsPLHomeomorphInto n u P) (hP : IsPLBall n P) (ψ : M ≃ₜ M) {K : Set M}
    (hK : IsClosed K) (hKP : K ⊆ interior (u '' P)) (hfix : EqOn ψ id Kᶜ)
    (hψ : IsPLOn n n ψ (interior (u '' P))) :
    IsPLOn n n ψ.symm (interior (u '' P)) := by
  have hplu : IsPLOn n n (ψ ∘ u) P := by
    intro x hx
    by_cases hxO : u x ∈ interior (u '' P)
    · exact (hψ.isPLAt_of_isOpen isOpen_interior hxO).comp_isPLWithinAt (hu.isPLOn x hx)
    · have hxK : u x ∉ K := fun h => hxO (hKP h)
      apply piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_eventuallyEq_of_mem
        (hu.isPLOn x hx) _ hx
      filter_upwards [(hu.continuousOn x hx).preimage_mem_nhdsWithin
        (hK.isOpen_compl.mem_nhds hxK)] with y hy
      exact hfix hy
  have hψu : IsPLHomeomorphInto n (ψ ∘ u) P :=
    IsPLOn.isPLHomeomorphInto_model hplu hP.isPolyhedron.isCompact
      (fun x hx y hy hxy => hu.injOn hx hy (ψ.injective hxy))
  have hψP : ψ '' (u '' P) = u '' P :=
    image_eq_of_homeomorph_eqOn_compl_of_subset ψ hfix (hKP.trans interior_subset)
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hψsP : MapsTo ψ.symm (u '' P) (u '' P) := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hψP.symm.subset hx
    rw [← hyx, ψ.symm_apply_apply]
    exact hy
  have hgleft : LeftInvOn (τ ∘ ψ.symm) (ψ ∘ u) P := by
    intro x hx
    change τ (ψ.symm (ψ (u x))) = x
    rw [ψ.symm_apply_apply]
    exact hleft hx
  have hg : IsPLOn n n (τ ∘ ψ.symm) (u '' P) := by
    have hg := hψu.isPLOn_inverse hgleft
    rwa [image_comp, hψP] at hg
  have hmap : MapsTo (τ ∘ ψ.symm) (u '' P) P :=
    hu.injOn.bijOn_image.surjOn.mapsTo_invFunOn.comp hψsP
  have hinv : IsPLOn n n ψ.symm (u '' P) :=
    piecewiseAffineProperty_localInvariantProp.liftPropOn_congr
      (hu.isPLOn.comp_of_mapsTo hg hmap) (fun x hx => (hright (hψsP hx)).symm)
  exact hinv.mono_of_isOpen isOpen_interior interior_subset

end DifferentialGeometry.Topology.PiecewiseLinear
