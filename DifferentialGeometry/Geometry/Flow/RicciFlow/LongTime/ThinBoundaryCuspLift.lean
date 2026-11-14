module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NoLeftNonCore
public import DifferentialGeometry.Geometry.Collapse.CuspNaturality
public import DifferentialGeometry.Topology.Manifold.ComponentLift
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.PieceLift
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

open DifferentialGeometry.Geometry.Collapse

set_option autoImplicit false

noncomputable section

open Set Function Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

theorem exists_compLift {Q : OrientedThreeStage.{u}} (C : ConnectedComponents Q.toClosedOrientedManifold.Carrier)
    (L : CuspHalfSpace → Q.toClosedOrientedManifold.Carrier) (hL : ContMDiffOn halfCollarModel (𝓡 3) ∞ L cuspDomain)
    (q₀ : CuspHalfSpace) (hq₀ : q₀ ∈ cuspDomain)
    (hq₀C : ConnectedComponents.mk (L q₀) = C) :
    ∃ L' : CuspHalfSpace → (Q.toClosedOrientedManifold.component C).Carrier,
      (∀ p ∈ cuspDomain, (L' p).val = L p) ∧
      ContMDiffOn halfCollarModel (𝓡 3) ∞ L' cuspDomain := by
  have hC : (Q.toClosedOrientedManifold.componentOpen C :
      Set Q.toClosedOrientedManifold.Carrier) = connectedComponent (L q₀) := by
    rw [DifferentialGeometry.Topology.ClosedOrientedManifold.componentOpen_coe, ← hq₀C,
      DifferentialGeometry.Topology.ClosedOrientedManifold.componentSet_mk]
  exact DifferentialGeometry.exists_contMDiffOn_componentLift
    (C := Q.toClosedOrientedManifold.componentOpen C) (s := cuspDomain) (f := L)
    (x₀ := q₀) isPreconnected_cuspDomain hL hq₀ hC

section Producer

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K} {t : ℝ}
  (D : TruncatedCutData cores t) (ht : cores.start ≤ t)

theorem contMDiffOn_stageCusp (x : SliceIdx D) :
    ContMDiffOn halfCollarModel (𝓡 3) ∞
      (fun p => cores.map x.1 t ht ((D.truncation x.1).cuspMap x.2 p)) cuspDomain := by
  refine ((cores.smooth x.1 t ht).comp
    (((D.truncation x.1).cuspEmbedding x.2).isImmersion.contMDiff).contMDiffOn ?_)
  intro p hp
  have h := D.deep_domain x.1 x.2 (p.1, halfSpaceOneLift (p.2.val 0 + D.level)) (by
    have h1 : p.2.val 0 < 100 := hp
    have h2 : 0 ≤ p.2.val 0 + D.level := by linarith [p.2.2, D.two_le]
    rw [DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg h2]; linarith)
  exact h

theorem exists_phi
    (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier)
    (x : CIdx D ht C) :
    ∃ φ : CuspHalfSpace → (sliceM C).Carrier,
      (∀ p ∈ cuspDomain, (φ p).val =
        cores.map x.1.1 t ht ((D.truncation x.1.1).cuspMap x.1.2 p)) ∧
      ContMDiffOn halfCollarModel (𝓡 3) ∞ φ cuspDomain := by
  refine exists_compLift C _ (contMDiffOn_stageCusp D ht x.1) (halfZero.1.1 |> fun _ => ((1, 1), halfZero))
    (by change (0 : ℝ) < 100; norm_num) ?_
  have h0 := stageCollar_zero D ht x.1 (1, 1)
  have hsrc : ((1, 1), (0 : ℝ)) ∈ (stageCollar D ht x.1).source := by
    rw [stageCollar_source]; exact GraphManifold.TwistedCover.zero_mem_signedCollarSource _
  have hmem := stageCollar_target_subset_comp D ht x.1 ((stageCollar D ht x.1).map_source hsrc)
  rw [h0] at hmem
  exact hmem.trans x.2

theorem phi_col
    (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier)
    (i : Fin (componentFamily D ht C).count)
    (φ : CuspHalfSpace → (sliceM C).Carrier)
    (hφ : ∀ p ∈ cuspDomain, (φ p).val =
      cores.map ((cidxEquiv D ht C).symm i).1.1 t ht
        ((D.truncation ((cidxEquiv D ht C).symm i).1.1).cuspMap
          ((cidxEquiv D ht C).symm i).1.2 p))
    (p : CuspHalfSpace) (hp : p.2.val 0 < 1) :
    φ p = (componentFamily D ht C).collar i (p.1, p.2.val 0) := by
  have hp0 : 0 ≤ p.2.val 0 := p.2.2
  have hsrc : (p.1, p.2.val 0) ∈ (stageCollar D ht ((cidxEquiv D ht C).symm i).1).source := by
    rw [stageCollar_source]; exact mem_signedSource p.1 (by linarith) hp
  apply Subtype.ext
  rw [hφ p (by change p.2.val 0 < 100; linarith)]
  have h1 : (((componentFamily D ht C).collar i (p.1, p.2.val 0)).val :
      (postStage F.observation t).Carrier) =
      stageCollar D ht ((cidxEquiv D ht C).symm i).1 (p.1, p.2.val 0) :=
    restrictCollar_apply _ _ _ (cidx_target_subset D ht _) (p.1, p.2.val 0) hsrc
  rw [h1, stageCollar_pos D ht _ p.1 (p.2.val 0) hp0 hp]
  have h2 : halfSpacePoint (p.2.val 0) hp0 = p.2 := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.halfPoint_coord_eq p.2
  rw [h2]

theorem stageCusp_mem_domain (x : SliceIdx D) {p : CuspHalfSpace} (hp : p ∈ cuspDomain) :
    (D.truncation x.1).cuspMap x.2 p ∈ (cores.domain x.1 t : Set (cores.model x.1).Carrier) := by
  have h1 : p.2.val 0 < 100 := hp
  have h2 : 0 ≤ p.2.val 0 + D.level := by linarith [p.2.2, D.two_le]
  exact D.deep_domain x.1 x.2 (p.1, halfSpaceOneLift (p.2.val 0 + D.level)) (by
    rw [DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg h2]; linarith)

theorem phi_emb
    (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier)
    (x : CIdx D ht C) (φ : CuspHalfSpace → (sliceM C).Carrier)
    (hφ : ∀ p ∈ cuspDomain, (φ p).val =
      cores.map x.1.1 t ht ((D.truncation x.1.1).cuspMap x.1.2 p))
    (hsm : ContMDiffOn halfCollarModel (𝓡 3) ∞ φ cuspDomain) :
    _root_.Topology.IsEmbedding (fun p : cuspDomain => φ p.val) := by
  have hcont : Continuous (fun p : cuspDomain => φ p.val) := hsm.continuousOn.domRestrict
  have hinner : _root_.Topology.IsEmbedding (fun p : cuspDomain =>
      (⟨(D.truncation x.1.1).cuspMap x.1.2 p.val, stageCusp_mem_domain D x.1 p.2⟩ :
        cores.domain x.1.1 t)) := by
    refine _root_.Topology.IsEmbedding.of_comp ?_ continuous_subtype_val ?_
    · exact (((D.truncation x.1.1).cuspEmbedding x.1.2).isImmersion.contMDiff.continuous.comp
        continuous_subtype_val).subtype_mk _
    · exact ((D.truncation x.1.1).cuspEmbedding x.1.2).isEmbedding.comp
        _root_.Topology.IsEmbedding.subtypeVal
  have hG : _root_.Topology.IsEmbedding (fun p : cuspDomain =>
      cores.map x.1.1 t ht ((D.truncation x.1.1).cuspMap x.1.2 p.val)) :=
    (cores.embedding x.1.1 t ht).isEmbedding.comp hinner
  refine _root_.Topology.IsEmbedding.of_comp hcont continuous_subtype_val ?_
  have heq : (fun p : cuspDomain => ((φ p.val).val : (postStage F.observation t).Carrier)) =
      fun p : cuspDomain =>
        cores.map x.1.1 t ht ((D.truncation x.1.1).cuspMap x.1.2 p.val) :=
    funext fun p : cuspDomain => hφ p.val p.2
  exact (heq.symm ▸ hG : _root_.Topology.IsEmbedding
    (fun p : cuspDomain => ((φ p.val).val : (postStage F.observation t).Carrier)))

theorem phi_imm
    (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier)
    (x : CIdx D ht C) (φ : CuspHalfSpace → (sliceM C).Carrier)
    (hφ : ∀ p ∈ cuspDomain, (φ p).val =
      cores.map x.1.1 t ht ((D.truncation x.1.1).cuspMap x.1.2 p))
    (hsm : ContMDiffOn halfCollarModel (𝓡 3) ∞ φ cuspDomain) :
    ∀ p ∈ cuspDomain, Function.Injective (mfderiv halfCollarModel (𝓡 3) φ p) := by
  intro p hp
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have hnhds : cuspDomain ∈ nhds p := DifferentialGeometry.Geometry.Collapse.isOpen_cuspDomain.mem_nhds hp
  have hφd : MDifferentiableAt halfCollarModel (𝓡 3) φ p :=
    (hsm.contMDiffAt hnhds).mdifferentiableAt hn
  have hy := stageCusp_mem_domain D x.1 hp
  have hcd : MDifferentiableAt halfCollarModel (𝓡 3) ((D.truncation x.1.1).cuspMap x.1.2) p :=
    ((((D.truncation x.1.1).cuspEmbedding x.1.2).isImmersion.contMDiff) p).mdifferentiableAt hn
  have hfd : MDifferentiableAt (𝓡 3) (𝓡 3) (cores.map x.1.1 t ht)
      ((D.truncation x.1.1).cuspMap x.1.2 p) :=
    ((cores.smooth x.1.1 t ht).contMDiffAt ((cores.domain x.1.1 t).isOpen.mem_nhds hy)).mdifferentiableAt hn
  have hvd : MDifferentiableAt (𝓡 3) (𝓡 3)
      (Subtype.val : (sliceM C).Carrier → (postStage F.observation t).Carrier) (φ p) :=
    (isLocalDiffeomorph_subtype_val (I := 𝓡 3)
      ((postStage F.observation t).toClosedOrientedManifold.componentOpen C) (φ p)).mdifferentiableAt hn
  have hev : (fun q => (φ q).val) =ᶠ[nhds p]
      fun q => cores.map x.1.1 t ht ((D.truncation x.1.1).cuspMap x.1.2 q) :=
    Filter.eventuallyEq_of_mem hnhds (fun q hq => hφ q hq)
  have hder : ∀ a, mfderiv (𝓡 3) (𝓡 3) (cores.map x.1.1 t ht) ((D.truncation x.1.1).cuspMap x.1.2 p)
      (mfderiv halfCollarModel (𝓡 3) ((D.truncation x.1.1).cuspMap x.1.2) p a) =
      mfderiv halfCollarModel (𝓡 3) φ p a := fun a => by
    have h1 := mfderiv_comp p hfd hcd
    have h2 := mfderiv_comp p hvd hφd
    have h3 : mfderiv halfCollarModel (𝓡 3) (fun q => (φ q).val) p =
        mfderiv halfCollarModel (𝓡 3)
          (fun q => cores.map x.1.1 t ht ((D.truncation x.1.1).cuspMap x.1.2 q)) p :=
      hev.mfderiv_eq
    have h4 : mfderiv halfCollarModel (𝓡 3) (fun q => (φ q).val) p a =
        mfderiv halfCollarModel (𝓡 3) φ p a := by
      change mfderiv halfCollarModel (𝓡 3) ((Subtype.val : (sliceM C).Carrier → _) ∘ φ) p a = _
      rw [h2]
      exact mfderiv_subtype_val_apply (I := 𝓡 3) _ (φ p) _
    rw [← h4, h3]
    exact (congrArg (fun L => L a) h1).symm
  have hinjf : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (cores.map x.1.1 t ht)
      ((D.truncation x.1.1).cuspMap x.1.2 p)) := by
    exact (((isLocalDiffeomorphAt_map ht x.1.1 hy).mfderivToContinuousLinearEquiv (by simp))).injective
  intro a b hab
  exact cuspMap_immersion (D.truncation x.1.1) x.1.2 p
    (hinjf ((hder a).trans (hab.trans (hder b).symm)))

end Producer

end DifferentialGeometry.RicciFlow.LongTime
