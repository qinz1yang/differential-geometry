module

public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.SublevelTypes
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedCoreOfDiscCore

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.VectorBundle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Manifold (morseHalfSpaceHomeomorphism morseHalfSpaceHomeomorphism_model
  morseEuclideanCoordinates morseHalfSpaceEuclideanChartedSpace morseHalfSpaceEuclidean_isManifold
  contMDiff_chartedSpaceTransHomeomorph_source_iff contMDiff_chartedSpaceTransHomeomorph_iff
  isSmoothEmbedding_chartedSpaceTransHomeomorph_source_iff)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] ballCharts ballSmooth

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

variable {X : Type} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold I3 ∞ X]
  {Nc : Type} [TopologicalSpace Nc] [T2Space Nc] [ChartedSpace E3 Nc] {A : Set X}

theorem nonempty_selectedSmoothCore_of_pointSoulCoreSublevel (h : PointSoulCoreSublevel Nc A) :
    Nonempty (SelectedSmoothCore.{0, 0} A) := by
  obtain ⟨F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, hd, T₀, hT₀, Ψ, hAs, hΨA, Φ, -, -⟩ :=
    h
  let := discCoreChartedSpace D hd T₀ hT₀
  let := DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2
  let S := SolidModel.ofDiscCore D hd T₀ hT₀ Ψ hAs hΨA
  have e : S.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3 :=
    Diffeomorph.ofMorseSource (M := {x : Nc // ‖(D.symm x).2‖ ≤ T₀}) Φ
  exact ⟨.ball S e⟩

theorem nonempty_selectedSmoothCore_of_circleSoulCoreSublevel (h : CircleSoulCoreSublevel Nc A) :
    Nonempty (SelectedSmoothCore.{0, 0} A) := by
  obtain ⟨F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, hd, T₀, hT₀, Ψ, hAs, hΨA, Φ, -⟩ := h
  let := discCoreChartedSpace D hd T₀ hT₀
  let S := SolidModel.ofDiscCore D hd T₀ hT₀ Ψ hAs hΨA
  have e : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{0}.Carrier ≃ₘ⟮
      DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{0}.model, 𝓡∂ 3⟯ S.Piece :=
    Diffeomorph.ofMorseTarget (M := {x : Nc // ‖(D.symm x).2‖ ≤ T₀}) Φ
  exact ⟨.solidTorus S e⟩

theorem nonempty_selectedSmoothCore_of_projectiveSoulCoreSublevel
    (h : ProjectiveSoulCoreSublevel Nc A) : Nonempty (SelectedSmoothCore.{0, 0} A) := by
  obtain ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, hd, T₀,
    hT₀, Ψ, hAs, hΨA, cb, f, hf, hrange, -⟩ := h
  let := discCoreChartedSpace D hd T₀ hT₀
  let S := SolidModel.ofDiscCore D hd T₀ hT₀ Ψ hAs hΨA
  have key := (isSmoothEmbedding_chartedSpaceTransHomeomorph_source_iff
      (morseModelWithCornersHalfSpace 2) (𝓡∂ 3)
      (morseHalfSpaceHomeomorphism 2)
      (morseEuclideanCoordinates 2)
      (morseHalfSpaceHomeomorphism_model 2) (𝓡 3)
      (f := f)).mpr hf
  let f' : S.Piece → projectiveThreeSpaceLift.{0}.Carrier := f
  have hf' : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f' := key
  exact ⟨.puncturedRP3 S cb f' hf' hrange⟩

theorem nonempty_selectedSmoothCore_of_kleinSoulCoreSublevel (h : KleinSoulCoreSublevel Nc A) :
    Nonempty (SelectedSmoothCore.{0, 0} A) := by
  obtain ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, hd, T₀,
    hT₀, Ψ, hAs, hΨA, Φ, -⟩ := h
  let := discCoreChartedSpace D hd T₀ hT₀
  let S := SolidModel.ofDiscCore D hd T₀ hT₀ Ψ hAs hΨA
  have e0 : S.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ DifferentialGeometry.Topology.ThreeManifold.Seifert.mobiusBundleSet.{0} :=
    Diffeomorph.ofMorseSource (M := {x : Nc // ‖(D.symm x).2‖ ≤ T₀}) Φ
  have e : DifferentialGeometry.Topology.ThreeManifold.Seifert.mobiusBundleCarrier.{0}.Carrier ≃ₘ⟮
      DifferentialGeometry.Topology.ThreeManifold.Seifert.mobiusBundleCarrier.{0}.model, 𝓡∂ 3⟯ S.Piece :=
    e0.symm
  exact ⟨.twistedIBundle S e⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
