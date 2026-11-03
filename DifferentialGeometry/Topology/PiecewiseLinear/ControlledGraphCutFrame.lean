/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ControlledGraphOuterTorusNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphCutFrame

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Leaves

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U W : Set M₁} {h : M₁ → M₂}
  {η ψ : M₁ → ℝ} {H : Finset Ea → Set M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : VertexIndex 𝒦 𝒦' → ℝ}
  {ct : SimplexIndex 𝒦 3 → OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3))}
  {Sd : SimplexIndex 𝒦 3 → Set (EuclideanSpace ℝ (Fin 3))}
  {ends : EdgeIndex 𝒦 𝒦' →
    VertexIndex 𝒦 𝒦' × VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34CutFrame [T2Space M₁] [SecondCountableTopology M₁]
    [SecondCountableTopology M₂] [HasGroupoid M₁ (plGroupoid 3)] [HasGroupoid M₂ (plGroupoid 3)]
    (hU : IsOpen U) (hh : Topology.IsEmbedding (U.domRestrict h))
    (𝒦 : LocallyFinitePLPieceIn Ea 3 M₁ U) (h𝒦 : IsCombinatorialManifold 3 𝒦.complex)
    (η : M₁ → ℝ) (H : Finset Ea → Set M₂) (hH : CarrierControl U 𝒦 h η H)
    (hW : IsOpen W) (hΓW : graphSkeletonSpace 𝒦 ⊆ W) (hWU : W ⊆ U)
    (ψ : M₁ → ℝ) (hψc : ContinuousOn ψ U) (hψpos : ∀ x ∈ U, 0 < ψ x) :
    ∃ (𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U)
      (src srcBd : CutLabelOf 𝒦 𝒦' → Set M₁)
      (car : VertexIndex 𝒦 𝒦' → Finset Ea)
      (Q : VertexIndex 𝒦 𝒦' → Set M₂)
      (ct : SimplexIndex 𝒦 3 → OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3)))
      (Sd : SimplexIndex 𝒦 3 → Set (EuclideanSpace ℝ (Fin 3))),
      CutFrame U 𝒦 𝒦' src srcBd ∧
        IsLocallyFiniteRegularNeighborhoodOf (n := 3) (section34CutNeighborhood src)
          (graphSkeletonSpace 𝒦) U ∧
        section34CutNeighborhood src ⊆ W ∧
        (∀ w, car w ∈ 𝒦.complex.faces) ∧
        (∀ w, src (.vertexBall w) ⊆ CarrierSupport 𝒦 (car w)) ∧
        (∀ t : Finset Ea, {w | car w = t}.Finite) ∧
        (∀ w, h '' src (.vertexBall w) ⊆ interior (Q w)) ∧
        (∀ w, Q w ⊆ H (car w)) ∧
        (∀ w, ∀ x ∈ src (.vertexBall w), ∀ y ∈ Q w, ∀ z ∈ Q w, dist y z < ψ x) ∧
        (∀ (w : VertexIndex 𝒦 𝒦') (s : SimplexIndex 𝒦 3),
          (Q w ∩ h '' simplexBody 𝒦 s.1).Nonempty → Incident w.1 s.1) ∧
        (∀ (w : VertexIndex 𝒦 𝒦') (s : SimplexIndex 𝒦 3),
          Incident w.1 s.1 → Q w ⊆ H s.1) ∧
        OuterTorus 𝒦 𝒦' h Q ct Sd := by
  let _ : SecondCountableTopology M₁ := inferInstance
  let _ : SecondCountableTopology M₂ := inferInstance
  let _ : HasGroupoid M₁ (plGroupoid 3) := inferInstance
  let _ : HasGroupoid M₂ (plGroupoid 3) := inferInstance
  obtain ⟨𝒦', car, Q, ct, Sd, hsub, hmap, hman, hcell, hN, hNW, hlf, hmarker, hcar,
    hsupport, hfinite, hQint, hQH, hdiam, hmeet, hincident, htorus⟩ :=
    exists_section34_controlled_graph_neighborhood_with_outer_tori hU hh 𝒦 h𝒦 hH
      (hW.inter hU) (fun x hx => ⟨hΓW hx, hWU (hΓW hx)⟩) ψ hψc hψpos
  let src := section34GraphCutFamily 𝒦 𝒦'
  let srcBd := fun l => ⋃ m ∈ section34Face src l \ {l}, src m
  have hcut : CutFrame U 𝒦 𝒦' src srcBd :=
    section34GraphCutFamily_isCutFrame hU h𝒦 hsub hmap hman
  have hNeq : section34CutNeighborhood src = ⋃ w, section34GraphVertexCell 𝒦 𝒦' w := rfl
  exact ⟨𝒦', src, srcBd, car, Q, ct, Sd, hcut, hNeq.symm ▸ hN,
    hNeq.symm ▸ hNW.trans inter_subset_left, hcar, hsupport, hfinite, hQint, hQH, hdiam,
    fun w s => (hmeet w s).mp, fun w s hws => (hincident w s hws).trans interior_subset,
    htorus⟩

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
