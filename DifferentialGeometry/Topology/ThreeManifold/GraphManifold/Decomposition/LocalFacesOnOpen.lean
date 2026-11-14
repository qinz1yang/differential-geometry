module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageLocalFacesClass
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CornerFacesOnOpen
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.HorizontalFacesOnOpen
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} {A : SmoothDecompositionGeometry W E}
  {D : CutChoice A}

namespace CutRows

variable (R : CutRows A D)

theorem localFaces_assemble_loc (F : JunctionFaceFacts A D R)
    (cov : CutCoverFacts A D)
    (hKR : ∀ F : NeighbourFace A.zero A.cusp, neighbourSet F ∩ D.slimSet ⊆
      Topology.relInterior (zeroCuspComplement A.zero A.cusp) D.slimSet)
    (rimBase : R.edge.Base → R.circle.Base)
    (hrim : ∀ c ∈ R.edge.cbase, R.edge.rim c = R.circle.fibre (rimBase c))
    (hreg : D.edgeSet ∩ D.M₃ = R.edge.vertical) (hsub : D.edgeSet ⊆ D.M₂)
    (hconstT : ∀ x y : R.circle.domain, (x : W.Carrier) ∈ R.edge.source →
      (y : W.Carrier) ∈ R.edge.source → R.circle.proj y = R.circle.proj x →
      R.cornerT x = R.cornerT y)
    (Ω : R.slimPieces.ResidualFace → Set W.Carrier) (hΩ : ∀ Fl, IsOpen (Ω Fl))
    (hΩF : ∀ Fl, R.slimPieces.residualSet Fl ⊆ Ω Fl)
    (hconstH : ∀ (Fl : R.slimPieces.ResidualFace) (x y : R.circle.domain),
      (x : W.Carrier) ∈ (R.slimPieces.residualNear Fl : Set W.Carrier) ∩ Ω Fl →
      (y : W.Carrier) ∈ (R.slimPieces.residualNear Fl : Set W.Carrier) ∩ Ω Fl →
      R.circle.proj y = R.circle.proj x →
      R.slimPieces.residualFn Fl x = R.slimPieces.residualFn Fl y)
    (hprim : ∀ e : R.edge.EdgeEnd, ∃ (b : R.edge.Base → ℝ) (U : TopologicalSpace.Opens R.edge.Base),
      e.1 ∈ U ∧ ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e.1 ≠ 0 ∧
      R.edge.cbase ∩ U = {c | c ∈ U ∧ 0 ≤ b c} ∧
      ∃ N' : Set W.Carrier, IsOpen N' ∧ R.edge.rim e.1 ⊆ N' ∧ ∀ x ∈ N',
        ∃ hx : x ∈ R.edge.source,
          R.slimPieces.residualFn (F.horizontal e) x = b (R.edge.proj ⟨x, hx⟩)) :
    ∀ c ∈ frontier R.circle.cbase, ∃ U : TopologicalSpace.Opens R.circle.Base, c ∈ U ∧
      ∃ (L : Finset (CircleFaceLabel R.slimPieces.ResidualFace R.edge.EdgeBaseComponent))
        (φ : CircleFaceLabel R.slimPieces.ResidualFace R.edge.EdgeBaseComponent →
          R.circle.Base → ℝ),
        1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
          {c' | c' ∈ U ∧ c' ∈ R.circle.cbase ∧ φ f c' = 0} =
            {c' | c' ∈ U ∧ c' ∈ R.circle.cbase ∧
              R.circle.fibre c' ⊆ circleFaceSet R.slimPieces R.edge f}) ∧
        (Surjective fun w : TangentSpace (𝓡 2) c =>
          fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c w) ∧
        R.circle.cbase ∩ U = {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} := by
  intro c hc
  rcases R.frontier_classification F rimBase hrim hreg hsub hc with
    ⟨c', hc', hnf, rfl⟩ | ⟨e, rfl⟩ | ⟨x₀, Fl, hx₀, hx₀F, hnoE⟩
  · exact R.localFaces_vertical F rimBase hrim hreg hsub hconstT hc' hnf
  · obtain ⟨b, U, heU, hb, hbreg, hCU, hNeq⟩ := hprim e
    exact R.localFaces_corner_loc F cov hKR rimBase hrim hreg hsub hconstT e
      (Ω (F.horizontal e)) (hΩ _) (hΩF _) (hconstH (F.horizontal e)) b U heU hb hbreg hCU hNeq
  · exact R.localFaces_horizontal_loc F cov hKR Fl (Ω Fl) (hΩ Fl) (hΩF Fl) (hconstH Fl) hx₀
      hx₀F hnoE

end CutRows

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
