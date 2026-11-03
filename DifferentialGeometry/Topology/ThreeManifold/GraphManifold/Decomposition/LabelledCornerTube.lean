module

public import DifferentialGeometry.Geometry.Collapse.EdgeDisk.CornerTube
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

universe u

theorem labelledCornerTube_fields (W : CompactCarrier.{u}) (R : CircleBundle W)
    (hcl : IsClosedMap R.proj) (source : TopologicalSpace.Opens W.Carrier) (height : source → ℝ)
    (level : ℝ) (res : R.domain → ℝ) (near : Set W.Carrier) {Vtx Edg Reg : Set W.Carrier}
    (c₀ : R.Base) {T : R.domain → ℝ}
    (hT : ∀ (x : R.domain) (hx : (x : W.Carrier) ∈ source), T x = height ⟨x, hx⟩ - level)
    {V : TopologicalSpace.Opens R.Base} (hc₀ : c₀ ∈ V) {Tb hb : R.Base → ℝ}
    (hTb : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ Tb V) (hhb : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ hb V)
    (hdesc : ∀ x : R.domain, R.proj x ∈ V → T x = Tb (R.proj x) ∧ res x = hb (R.proj x))
    (hcen : Tb c₀ = 0 ∧ hb c₀ = 0) {x₀ : R.domain} (hx₀ : R.proj x₀ = c₀)
    (hrank : Surjective (mfderiv W.model 𝓘(ℝ, ℝ × ℝ) (fun z => (T z, res z)) x₀))
    {N : Set R.domain} (hN : IsOpen N) (hfib : R.proj ⁻¹' {c₀} ⊆ N)
    (hNs : ∀ x ∈ N, (x : W.Carrier) ∈ source ∧ (x : W.Carrier) ∈ near)
    (hsign : ∀ x ∈ N, ((x : W.Carrier) ∈ Vtx ↔ res x ≤ 0) ∧
      ((x : W.Carrier) ∈ Edg ↔ 0 ≤ res x ∧ T x ≤ 0) ∧
      ((x : W.Carrier) ∈ Reg ↔ 0 ≤ T x ∧ 0 ≤ res x)) :
    ∃ base : TopologicalSpace.Opens R.Base, c₀ ∈ base ∧
      ∃ chart : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℝ × ℝ) R.Base (ℝ × ℝ) ∞,
        chart.source = base ∧ chart c₀ = (0, 0) ∧
        R.tube base ⊆ source ∧ R.tube base ⊆ near ∧
        (∀ x : R.domain, R.proj x ∈ base → ∃ hx : (x : W.Carrier) ∈ source,
          (chart (R.proj x)).1 = height ⟨x, hx⟩ - level) ∧
        (∀ x : R.domain, R.proj x ∈ base → (chart (R.proj x)).2 = res x) ∧
        (∀ x : R.domain, R.proj x ∈ base →
          ((x : W.Carrier) ∈ Vtx ↔ (chart (R.proj x)).2 ≤ 0)) ∧
        (∀ x : R.domain, R.proj x ∈ base →
          ((x : W.Carrier) ∈ Edg ↔ 0 ≤ (chart (R.proj x)).2 ∧ (chart (R.proj x)).1 ≤ 0)) ∧
        (∀ x : R.domain, R.proj x ∈ base →
          ((x : W.Carrier) ∈ Reg ↔ 0 ≤ (chart (R.proj x)).1 ∧ 0 ≤ (chart (R.proj x)).2)) := by
  have hEB : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hf : MDifferentiableAt W.model (𝓡 2) R.proj x₀ :=
    (R.proj_smooth x₀).mdifferentiableAt (by simp)
  obtain ⟨Φ, hc₀Φ, -, hcen', htube, hcoord, hside⟩ :=
    DifferentialGeometry.Geometry.Collapse.EdgeDisk.exists_corner_chart_of_surjective_mfderiv hEB
      R.proj.continuous hcl hc₀ hTb hhb hdesc hcen hx₀ hf hrank hN hfib
      (Vtx := Subtype.val ⁻¹' Vtx) (Edg := Subtype.val ⁻¹' Edg) (Reg := Subtype.val ⁻¹' Reg)
      hsign
  refine ⟨⟨Φ.source, Φ.open_source⟩, hc₀Φ, Φ, rfl, hcen', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hNs x (htube hx)).1
  · rintro _ ⟨x, hx, rfl⟩
    exact (hNs x (htube hx)).2
  · intro x hx
    have hxs := (hNs x (htube hx)).1
    exact ⟨hxs, (hcoord x hx).1.trans (hT x hxs)⟩
  · intro x hx
    exact (hcoord x hx).2
  · intro x hx
    exact (hside x hx).1
  · intro x hx
    exact (hside x hx).2.1
  · intro x hx
    exact (hside x hx).2.2

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
