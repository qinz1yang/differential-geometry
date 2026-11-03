/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.DisjointSupportedHomeomorphs
public import DifferentialGeometry.Topology.PiecewiseLinear.IncidentEdgeFinite

@[expose] public section

open Set Function

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type*} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [PseudoMetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {ends : EdgeIndex 𝒦 𝒦' →
    VertexIndex 𝒦 𝒦' × VertexIndex 𝒦 𝒦'}
  {Ω : EdgeIndex 𝒦 𝒦' → Set M₂}
  {δ : VertexIndex 𝒦 𝒦' → ℝ}
  {φ : EdgeIndex 𝒦 𝒦' → M₂ ≃ₜ M₂}

theorem exists_section34_vertex_supported_moves
    (hends : ∀ e, (e.1 : Set Ea) =
      ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (hdis : Pairwise (Disjoint on Ω)) (hδ : ∀ w, 0 < δ w)
    (hφ : ∀ e, IsPL 3 3 (φ e)) (hφinv : ∀ e, IsPL 3 3 (φ e).symm)
    (hfix : ∀ e, EqOn (φ e) id (Ω e)ᶜ)
    (hdist : ∀ e, ∀ y ∈ Ω e, dist (φ e y) y < δ (ends e).1) :
    ∃ Φ : VertexIndex 𝒦 𝒦' → M₂ ≃ₜ M₂,
      (∀ w, IsPL 3 3 (Φ w)) ∧ (∀ w, IsPL 3 3 (Φ w).symm) ∧
      (∀ w y, dist (Φ w y) y < δ w) ∧
      (∀ e, EqOn (Φ (ends e).1) (φ e) (Ω e)) ∧
      (∀ w e, w ≠ (ends e).1 → EqOn (Φ w) id (Ω e)) ∧
      (∀ w e, Φ w '' Ω e = Ω e) ∧
      ∀ w, EqOn (Φ w) id (⋃ e : EdgeIndex 𝒦 𝒦', ⋃ (_ : (ends e).1 = w), Ω e)ᶜ := by
  classical
  have hfinite (w : VertexIndex 𝒦 𝒦') :
      {e : EdgeIndex 𝒦 𝒦' | (ends e).1 = w}.Finite := by
    have hi : {e : EdgeIndex 𝒦 𝒦' |
        w = (ends e).1 ∨ w = (ends e).2}.Finite :=
      Set.finite_coe_iff.mp (section34_incident_edges_finite hends w)
    exact hi.subset fun _ he => Or.inl he.symm
  let s (w : VertexIndex 𝒦 𝒦') := (hfinite w).toFinset
  have hmem (w : VertexIndex 𝒦 𝒦') (e : EdgeIndex 𝒦 𝒦') :
      e ∈ s w ↔ (ends e).1 = w := (hfinite w).mem_toFinset
  have hw (w : VertexIndex 𝒦 𝒦') :=
    exists_isPL_homeomorph_of_finite_disjoint_support (s w) Ω φ hdis
      (fun e _ => hφ e) (fun e _ => hφinv e) (fun e _ => hfix e)
  choose Φ hΦ hΦinv heq hΦfix using hw
  refine ⟨Φ, hΦ, hΦinv, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    apply dist_lt_of_disjoint_support (fun _ => hδ w) (heq w) (hΦfix w)
    intro e he y hy
    rw [← (hmem w e).mp he]
    exact hdist e y hy
  · intro e
    exact heq _ e ((hmem _ e).mpr rfl)
  · intro w e hwe
    exact homeomorph_eqOn_of_disjoint_support hdis (hΦfix w)
      (fun he => hwe ((hmem w e).mp he).symm)
  · intro w
    exact homeomorph_image_eq_of_disjoint_support hdis (fun e _ => hfix e) (heq w) (hΦfix w)
  · intro w
    simpa only [hmem] using hΦfix w

end DifferentialGeometry.Topology.PiecewiseLinear
