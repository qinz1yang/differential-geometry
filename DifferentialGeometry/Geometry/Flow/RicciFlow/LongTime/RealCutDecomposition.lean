module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BlockCoreSlice
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluingCollar

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

section Port

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K} {t : ℝ}
  (D : TruncatedCutData cores t) (ht : cores.start ≤ t)

theorem exists_torus_decomposition :
    ∃ port : (Σ C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier,
        Fin (sliceDec D ht C).boundary.count) ≃
          Σ i : Fin cores.count, Fin (D.truncation i).count,
      ∀ C (s : Fin (sliceDec D ht C).boundary.count) (p : Torus),
        ((sliceDec D ht C).reconstructionAtlas.torusInPrime
            (sliceDec D ht C).reconstruction s p).val =
          cores.map (port ⟨C, s⟩).1 t ht
            ((D.truncation (port ⟨C, s⟩).1).cuspMap (port ⟨C, s⟩).2 (p, halfZero)) := by
  have hex : ∀ C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier,
      ∃ e : CIdx D ht C ≃ Fin (sliceDec D ht C).boundary.count,
        ∀ (x : CIdx D ht C) (p : Torus),
          (((sliceDec D ht C).reconstructionAtlas.torusInPrime
            (sliceDec D ht C).reconstruction (e x) p).val :
              (postStage F.observation t).Carrier) = stageCollar D ht x.1 (p, 0) := by
    intro C
    refine ⟨cidxEquiv D ht C, fun x p => ?_⟩
    have h := (cutPresentation (sliceM C)
      (componentFamily D ht C)).toTorusDecomposition_torusInPrime (cidxEquiv D ht C x) p
    have key : ∀ k : Fin (componentFamily D ht C).count,
        ((((componentFamily D ht C).collar k) (p, 0)).val :
          (postStage F.observation t).Carrier) =
          stageCollar D ht ((cidxEquiv D ht C).symm k).1 (p, 0) := fun k =>
      restrictCollar_apply _ _ _ (cidx_target_subset D ht _) (p, 0)
        (by rw [stageCollar_source]; exact DifferentialGeometry.Topology.ThreeManifold.zero_mem_signedCollarSource p)
    have key' := key (cidxEquiv D ht C x)
    rw [Equiv.symm_apply_apply] at key'
    exact (congrArg Subtype.val h).trans key'
  choose e he using hex
  refine ⟨(Equiv.sigmaCongrRight fun C => (e C).symm).trans
    (Equiv.sigmaFiberEquiv (comp D ht)), fun C s p => ?_⟩
  have h := he C ((e C).symm s) p
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  exact stageCollar_zero D ht _ p

end Port

section Complement

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K} {t : ℝ}
  (D : TruncatedCutData cores t) (ht : cores.start ≤ t)
  (hdom : ∀ i, range (D.truncation i).inclusion ⊆ (cores.domain i t : Set (cores.model i).Carrier))
include hdom

omit hdom in
theorem core_interior_nonempty (c : Fin cores.count) :
    ((D.truncation c).core.interior : Set (D.truncation c).core.Carrier).Nonempty := by
  have hne : Nonempty (D.truncation c).core.Carrier := (D.truncation c).connected.toNonempty
  have := hne
  exact (ModelWithCorners.dense_interior (I := (D.truncation c).core.model)
    (M := (D.truncation c).core.Carrier)).nonempty

theorem blockCore_complement
    (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier)
    (j : Fin (sliceDec D ht C).components.count)
    (hj : ∀ c : Fin cores.count, coreComp D ht c = C →
      blockImage D ht C j ≠ corePhi D ht c '' ((D.truncation c).core.interior : Set _)) :
    ∀ c : Fin cores.count, coreComp D ht c = C →
      Disjoint (blockImage D ht C j)
        (corePhi D ht c '' ((D.truncation c).core.interior : Set _)) := by
  intro c hc
  subst hc
  obtain ⟨jc, -, himg, hdisj⟩ := blockCoreIdentification D ht hdom c
  by_cases hjj : j = jc
  · subst hjj
    exact absurd himg (hj c rfl)
  · exact hdisj j hjj

theorem block_core_or_complement
    (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier)
    (j : Fin (sliceDec D ht C).components.count) :
    (∀ c : Fin cores.count, coreComp D ht c = C →
        Disjoint (blockImage D ht C j)
          (corePhi D ht c '' ((D.truncation c).core.interior : Set _))) ∨
      ∃ c : Fin cores.count, coreComp D ht c = C ∧
        Nonempty (Diffeomorph (sliceDec D ht C).carrier.model (D.truncation c).core.model
          ((sliceDec D ht C).carrier.pieceInterior
            ((sliceDec D ht C).components.piece j))
          (D.truncation c).core.interior ∞) := by
  by_cases hall : ∀ c : Fin cores.count, coreComp D ht c = C →
      Disjoint (blockImage D ht C j)
        (corePhi D ht c '' ((D.truncation c).core.interior : Set _))
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨c, hc, hnd⟩ := hall
    subst hc
    obtain ⟨jc, hdiff, -, hdisj⟩ := blockCoreIdentification D ht hdom c
    by_cases hjj : j = jc
    · subst hjj
      exact ⟨c, rfl, hdiff⟩
    · exact absurd (hdisj j hjj) hnd

theorem blockCore_injective
    (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier)
    {c c' : Fin cores.count} (hcc : c ≠ c')
    (j j' : Fin (sliceDec D ht C).components.count)
    (hj : blockImage D ht C j = corePhi D ht c '' ((D.truncation c).core.interior : Set _))
    (hj' : blockImage D ht C j' =
      corePhi D ht c' '' ((D.truncation c').core.interior : Set _)) :
    j ≠ j' := by
  rintro rfl
  obtain ⟨x, hx⟩ := core_interior_nonempty D c
  have h1 : corePhi D ht c x ∈ blockImage D ht C j := by
    rw [hj]; exact ⟨x, hx, rfl⟩
  rw [hj'] at h1
  obtain ⟨y, -, hy⟩ := h1
  exact corePhi_ne D ht hdom hcc x y hy.symm

end Complement

end DifferentialGeometry.RicciFlow.LongTime
