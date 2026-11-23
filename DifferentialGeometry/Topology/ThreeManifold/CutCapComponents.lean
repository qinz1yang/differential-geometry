module

public import DifferentialGeometry.Topology.ThreeManifold.CutCapCappedPresentationRealization
public import DifferentialGeometry.Topology.ThreeManifold.CapComponentDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.PairedBallFinite
public import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FreeFactor
public import DifferentialGeometry.Topology.FundamentalGroup.SigmaFundamentalGroup
public import DifferentialGeometry.Topology.Manifold.Components
public import DifferentialGeometry.Topology.VanKampen.FiniteConnectedSumFreeProduct

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology

universe u

theorem component_orientedDiffeomorph_sum_component {n : ℕ}
    {X Y Z : ClosedOrientedManifold.{u} n}
    (e : X.OrientedDiffeomorph (Y.sum Z)) (K : ConnectedComponents X.Carrier) :
    (∃ y : Y.Carrier,
      e.1.continuous.connectedComponentsMap K = ConnectedComponents.mk (Sum.inl y) ∧
      Nonempty ((X.component K).OrientedDiffeomorph
        (Y.component (ConnectedComponents.mk y)).toClosedOrientedManifold)) ∨
    (∃ z : Z.Carrier,
      e.1.continuous.connectedComponentsMap K = ConnectedComponents.mk (Sum.inr z) ∧
      Nonempty ((X.component K).OrientedDiffeomorph
        (Z.component (ConnectedComponents.mk z)).toClosedOrientedManifold)) := by
  obtain ⟨w, hw⟩ := ClosedOrientedManifold.componentSet_nonempty (Y.sum Z)
    (e.1.continuous.connectedComponentsMap K)
  have hmap : ConnectedComponents.mk w = e.1.continuous.connectedComponentsMap K := hw
  rcases w with y | z
  · left
    refine ⟨y, hmap.symm, ?_⟩
    refine ⟨(e.component K).trans ?_⟩
    rw [hmap.symm]
    exact ClosedOrientedManifold.sumComponentInlOrientedDiffeomorph y
  · right
    refine ⟨z, hmap.symm, ?_⟩
    refine ⟨(e.component K).trans ?_⟩
    rw [hmap.symm]
    exact ClosedOrientedManifold.sumComponentInrOrientedDiffeomorph z

end DifferentialGeometry.Topology.ThreeManifold

section CutCapConnectedSumSmooth

noncomputable section
open Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u
variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem exists_diffeomorph_finiteConnectedSum_capComponents :
    ∃ (W : Type u) (_ : Finite W)
      (assign : ConnectedComponents E.capped.Carrier → W)
      (L : W → List (ConnectedComponents E.capped.Carrier)) (k : W → ℕ),
      (∀ w K, K ∈ L w ↔ assign K = w) ∧ (∀ w, (L w).Nodup) ∧ (∀ w, L w ≠ []) ∧
      Nonempty (Diffeomorph (𝓡 3) (𝓡 3) M.Carrier
        (Σ w, (finiteConnectedSum ((L w).map E.capped.component ++
          List.replicate (k w) (sphereTwoTimesCircleLift.ulift.{0, u}))).Carrier) ∞) := by
  classical
  let N := E.capped.component
  let ep := E.cutCapVertex
  let ch := fun a t => E.capComponentBallChart (a,t)
  let hd := E.pairwise_disjoint_capComponentBallChart_image
  let := E.capped.finite_components
  choose C _ using fun K => PairedBallGluing.exists_smoothBoundaryAtlas_puncturedFactor N ep ch hd K
  obtain ⟨W,hW,assign,L,k,hm,hn,hne,Qcharts,hman,hcore,hseam,⟨D⟩⟩ :=
    PairedBallGluing.exists_finite_connectedSum_diffeomorph N ep ch hd C
  let _ := Qcharts
  obtain ⟨U⟩ := E.exists_pairedBallQuotient_diffeomorph C Qcharts hcore
    (fun a z => hseam a ⟨(z,0),Set.mem_univ _,by
      norm_num [SelfAttachment.directSeamDomain]⟩)
  exact ⟨W,hW,assign,L,k,hm,hn,hne,⟨U.symm.trans D⟩⟩


theorem finiteConnectedSum_factor
    (L : List (ConnectedClosedOrientedManifold.{u} 3)) (i : Fin L.length)
    (x : (L.get i).Carrier) (y : (finiteConnectedSum L).Carrier) :
    DifferentialGeometry.GroupTheory.IsFreeFactor (FundamentalGroup (L.get i).Carrier x)
      (FundamentalGroup (finiteConnectedSum L).Carrier y) := by
  let xs := fun j : Fin L.length => chosenPoint (L.get j)
  obtain ⟨e⟩ := fundamentalGroup_finiteConnectedSum_freeProduct L xs y
  exact (DifferentialGeometry.GroupTheory.isFreeFactor_coprodI
    (fun j : Fin L.length => FundamentalGroup (L.get j).Carrier (xs j)) i).congr
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (xs i) x) e.symm

theorem retained_freeFactor
    {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)
    (q : Q.Carrier) :
    ∃ p : M.Carrier,
      DifferentialGeometry.GroupTheory.IsFreeFactor (FundamentalGroup Q.Carrier q)
        (FundamentalGroup M.Carrier p) := by
  classical
  obtain ⟨W, hW, assign, L, k, hm, hn, hne, ⟨D⟩⟩ :=
    E.exists_diffeomorph_finiteConnectedSum_capComponents
  let Lm : W → List (ConnectedClosedOrientedManifold.{u} 3) := fun w =>
    (L w).map E.capped.component ++
      List.replicate (k w) (sphereTwoTimesCircleLift.ulift.{0, u})
  let V : W → Type u := fun w => (finiteConnectedSum (Lm w)).Carrier
  have hcomp : ∀ (K : ConnectedComponents E.capped.Carrier)
      (x : (E.capped.component K).Carrier),
      ∃ p : M.Carrier,
        DifferentialGeometry.GroupTheory.IsFreeFactor
          (FundamentalGroup (E.capped.component K).Carrier x)
          (FundamentalGroup M.Carrier p) := by
    intro K x
    let w := assign K
    have hmem : E.capped.component K ∈ Lm w :=
      List.mem_append_left _ (List.mem_map.mpr ⟨K, (hm w K).mpr rfl, rfl⟩)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    let y : V w := chosenPoint (finiteConnectedSum (Lm w))
    have hf : DifferentialGeometry.GroupTheory.IsFreeFactor
        (FundamentalGroup (E.capped.component K).Carrier x)
        (FundamentalGroup (V w) y) := by
      have h := finiteConnectedSum_factor (Lm w) i
      rw [hi] at h
      exact h x y
    let a := DifferentialGeometry.Topology.fundamentalGroupSigmaEquiv V w y
    let D' : (Σ v, V v) ≃ₜ M.Carrier := D.toHomeomorph.symm
    let b := DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
      D'.toHomotopyEquiv (⟨w, y⟩ : Σ v, V v) (D' ⟨w, y⟩) rfl
    exact ⟨D' ⟨w, y⟩, hf.congr (MulEquiv.refl _) (a.trans b)⟩
  let e : ClosedOrientedManifold.OrientedDiffeomorph E.capped
      (ClosedOrientedManifold.sum Q E.discarded) :=
    ⟨E.presentation, E.presentation_preservesOrientation⟩
  let z := E.presentation.symm (Sum.inl q)
  have hc : e.1.continuous.connectedComponentsMap (ConnectedComponents.mk z) =
      ConnectedComponents.mk (Sum.inl q) := by
    rw [Continuous.connectedComponentsMap_mk]
    exact congrArg ConnectedComponents.mk (E.presentation.apply_symm_apply (Sum.inl q))
  have hd : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (E.capped.component (ConnectedComponents.mk z)).toClosedOrientedManifold
      (Q.component (ConnectedComponents.mk q)).toClosedOrientedManifold) := by
    refine ⟨(e.component (ConnectedComponents.mk z)).trans ?_⟩
    rw [hc]
    exact ClosedOrientedManifold.sumComponentInlOrientedDiffeomorph q
  obtain ⟨Dq⟩ := hd
  let y : (Q.component (ConnectedComponents.mk q)).Carrier := ⟨q, rfl⟩
  let x := Dq.val.symm y
  obtain ⟨p, hp⟩ := hcomp (ConnectedComponents.mk z) x
  let a := DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
    Dq.val.toHomeomorph.toHomotopyEquiv x y (Dq.val.apply_symm_apply y)
  let c := (DifferentialGeometry.Topology.fundamentalGroupSigmaEquiv
    (fun K => (Q.component K).Carrier) (ConnectedComponents.mk q) y).trans
    (DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
      Q.componentUnionHomeomorph.toHomotopyEquiv
      (⟨ConnectedComponents.mk q, y⟩ : Σ K, (Q.component K).Carrier) y.val rfl)
  exact ⟨p, hp.congr (a.trans c) (MulEquiv.refl _)⟩

end DifferentialGeometry.Topology.SphericalCutCapTransition
end
end CutCapConnectedSumSmooth
