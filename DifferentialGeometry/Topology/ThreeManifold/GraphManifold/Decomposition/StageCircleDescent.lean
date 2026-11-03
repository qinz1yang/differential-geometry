module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Geometry.Bundle.FibreConstant

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}}

def CircleBundle.sectionAt (R : CircleBundle W) (c : R.Base) :
    R.neighborhood c → W.Carrier :=
  fun b => (((R.trivialization c).symm (b, (1 : Circle))).1 : R.domain).1

theorem CircleBundle.proj_sectionAt (R : CircleBundle W) (c : R.Base) (b : R.neighborhood c) :
    ∃ h : R.sectionAt c b ∈ R.domain, R.proj ⟨R.sectionAt c b, h⟩ = b.1 := by
  refine ⟨((R.trivialization c).symm (b, (1 : Circle))).1.2, ?_⟩
  have h := R.projection_trivialization c ((R.trivialization c).symm (b, (1 : Circle)))
  rw [Diffeomorph.apply_symm_apply] at h
  exact h.symm

theorem CircleBundle.contMDiff_sectionAt (R : CircleBundle W) (c : R.Base) :
    ContMDiff (𝓡 2) W.model ∞ (R.sectionAt c) := by
  have h1 : ContMDiff (𝓡 2) ((𝓡 2).prod (𝓡 1)) ∞
      (fun b : R.neighborhood c => ((b, (1 : Circle)) : R.neighborhood c × Circle)) :=
    contMDiff_id.prodMk contMDiff_const
  have h2 := (R.trivialization c).symm.contMDiff.comp h1
  exact (contMDiff_subtype_val (I := W.model)).comp
    ((contMDiff_subtype_val (I := W.model)).comp h2)

theorem exists_descended_of_fibreConst (R : CircleBundle W)
    (N : TopologicalSpace.Opens R.Base) (f : W.Carrier → ℝ)
    (hf : ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ f (R.tube (N : Set R.Base)))
    (hconst : ∀ x y : R.domain, R.proj x ∈ N → R.proj y = R.proj x → f x.1 = f y.1) :
    ∃ hb : R.Base → ℝ, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ hb N ∧
      ∀ x : R.domain, R.proj x ∈ N → f x.1 = hb (R.proj x) := by
  classical
  have hf' : ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ (fun x : R.domain => f x.1)
      ((fun x : R.domain => R.proj x) ⁻¹' (N : Set R.Base)) := by
    intro x hx
    have hxmem : (x : W.Carrier) ∈ R.tube (N : Set R.Base) := ⟨x, hx, rfl⟩
    have hopen : IsOpen (R.tube (N : Set R.Base)) :=
      R.domain.isOpen.isOpenMap_subtype_val _ (N.isOpen.preimage R.proj.continuous)
    exact ((contMDiffAt_subtype_iff (U := R.domain) (f := f) (x := x)).mpr
      ((hf x.1 hxmem).contMDiffAt (hopen.mem_nhds hxmem))).contMDiffWithinAt
  have hsec : ∀ b ∈ N, ∃ (U : TopologicalSpace.Opens R.Base) (s : U → R.domain),
      b ∈ U ∧ ContMDiff (𝓡 2) W.model ∞ s ∧ ∀ c : U,
        (fun x : R.domain => R.proj x) (s c) = c := by
    intro b _
    let s : R.neighborhood b → R.domain := fun c =>
      ⟨R.sectionAt b c, (R.proj_sectionAt b c).choose⟩
    have hs : ContMDiff (𝓡 2) W.model ∞ s :=
      (ContMDiff.subtypeVal_comp_iff R.domain s).mp (R.contMDiff_sectionAt b)
    refine ⟨R.neighborhood b, s, R.mem_neighborhood b, hs, ?_⟩
    intro c
    exact (R.proj_sectionAt b c).choose_spec
  obtain ⟨hb, hbsm, hbdesc⟩ := DifferentialGeometry.Bundle.exists_contMDiffOn_descend_of_fibreConst
    (IE := W.model) (IB := 𝓡 2) (π := fun x : R.domain => R.proj x)
    (V := N) (hπ := R.proj_smooth) (hsec := hsec)
    (f := fun x : R.domain => f x.1) (hf := hf')
    (hconst := fun x y hx hy => hconst x y hx hy)
  exact ⟨hb, hbsm, hbdesc⟩

section Corner

variable {n : ℕ} {E : BoundaryTori W n} {A : SmoothDecompositionGeometry W E}
  {D : CutChoice A}

theorem cornerT_descends (R : CutRows A D) (N : TopologicalSpace.Opens R.circle.Base)
    (hsrc : ∀ x : R.circle.domain, R.circle.proj x ∈ N → (x : W.Carrier) ∈ R.edge.source)
    (hconst : ∀ x y : R.circle.domain, R.circle.proj x ∈ N → R.circle.proj y = R.circle.proj x →
      R.cornerT x = R.cornerT y) :
    ∃ Tb : R.circle.Base → ℝ, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ Tb N ∧
      ∀ x : R.circle.domain, R.circle.proj x ∈ N → R.cornerT x = Tb (R.circle.proj x) := by
  classical
  let f : W.Carrier → ℝ := fun z =>
    if hz : z ∈ R.edge.source then R.edge.height ⟨z, hz⟩ - R.edge.level else 0
  have hcT : ∀ x : R.circle.domain, (x : W.Carrier) ∈ R.edge.source →
      R.cornerT x = f x.1 := fun x hx => by
    simp only [CutRows.cornerT, f, hx, ↓reduceDIte]
  have hf : ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ f (R.circle.tube (N : Set R.circle.Base)) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hxs := hsrc x hx
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hsm : ContMDiffAt W.model 𝓘(ℝ, ℝ) ∞ (fun y : R.edge.source => f y) ⟨x.1, hxs⟩ := by
      have : (fun y : R.edge.source => f y) =
          fun y => R.edge.height y - R.edge.level := funext fun y => by
        simp only [f, y.2, ↓reduceDIte]
      rw [this]
      exact ((R.edge.height_smooth ⟨x.1, hxs⟩).sub contMDiffAt_const)
    exact (contMDiffAt_subtype_iff (U := R.edge.source) (x := ⟨x.1, hxs⟩)).mp hsm
  obtain ⟨Tb, hTb, hdesc⟩ := exists_descended_of_fibreConst R.circle N f hf
    (fun x y hx hy => by
      rw [← hcT x (hsrc x hx), ← hcT y (hsrc y (by rw [hy]; exact hx))]
      exact hconst x y hx hy)
  exact ⟨Tb, hTb, fun x hx => by rw [hcT x (hsrc x hx)]; exact hdesc x hx⟩

end Corner

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
