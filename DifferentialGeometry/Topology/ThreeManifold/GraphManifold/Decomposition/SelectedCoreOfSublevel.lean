module

public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Thurston.FlatPrime
public import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedral
public import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CompactnessData
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusRefibration
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreTransport
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.SublevelTypesCore
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreEmbedding
public import DifferentialGeometry.Topology.Manifold.MorseHalfSpaceSmooth
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedSmoothCore
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreConnectedness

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

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

attribute [local instance] ballCharts ballSmooth

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

section ModelChange

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type} [TopologicalSpace M] [ChartedSpace (MorseHalfSpace 2) M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]

def Diffeomorph.ofMorseSource (Φ : Diffeomorph (morseModelWithCornersHalfSpace 2) J M Y ∞) :
    letI := morseHalfSpaceEuclideanChartedSpace 2 M
    Diffeomorph (𝓡∂ 3) J M Y ∞ :=
  letI := morseHalfSpaceEuclideanChartedSpace 2 M
  { toEquiv := Φ.toEquiv
    contMDiff_toFun :=
      (contMDiff_chartedSpaceTransHomeomorph_source_iff
        (morseModelWithCornersHalfSpace 2) (𝓡∂ 3) (morseHalfSpaceHomeomorphism 2)
        (morseEuclideanCoordinates 2)
        (morseHalfSpaceHomeomorphism_model 2) J).mpr Φ.contMDiff
    contMDiff_invFun :=
      (contMDiff_chartedSpaceTransHomeomorph_iff
        (morseModelWithCornersHalfSpace 2) (𝓡∂ 3) (morseHalfSpaceHomeomorphism 2)
        (morseEuclideanCoordinates 2)
        (morseHalfSpaceHomeomorphism_model 2) J).mpr Φ.symm.contMDiff }

def Diffeomorph.ofMorseTarget (Φ : Diffeomorph J (morseModelWithCornersHalfSpace 2) Y M ∞) :
    letI := morseHalfSpaceEuclideanChartedSpace 2 M
    Diffeomorph J (𝓡∂ 3) Y M ∞ :=
  letI := morseHalfSpaceEuclideanChartedSpace 2 M
  { toEquiv := Φ.toEquiv
    contMDiff_toFun :=
      (contMDiff_chartedSpaceTransHomeomorph_iff
        (morseModelWithCornersHalfSpace 2) (𝓡∂ 3) (morseHalfSpaceHomeomorphism 2)
        (morseEuclideanCoordinates 2)
        (morseHalfSpaceHomeomorphism_model 2) J).mpr Φ.contMDiff
    contMDiff_invFun :=
      (contMDiff_chartedSpaceTransHomeomorph_source_iff
        (morseModelWithCornersHalfSpace 2) (𝓡∂ 3) (morseHalfSpaceHomeomorphism 2)
        (morseEuclideanCoordinates 2)
        (morseHalfSpaceHomeomorphism_model 2) J).mpr
        Φ.symm.contMDiff }

end ModelChange

section DiscCore

variable {EB F : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {HB : Type} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [CompactSpace B] [ConnectedSpace B]
  {V : B → Type} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V IB]
  [IsContMDiffRiemannianBundle IB ∞ F V]
  {X : Type} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold I3 ∞ X]
  {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N]

omit [CompactSpace B] [ConnectedSpace B] [T2Space N] in
theorem discCore_isManifold
    (D : Diffeomorph (IB.prod 𝓘(ℝ, F)) I3 (TotalSpace F V) N ∞)
    (hd : Module.finrank ℝ (EB × F) = 2 + 1) (T : ℝ) (hT : 0 < T) :
    let := discCoreChartedSpace D hd T hT
    IsManifold (morseModelWithCornersHalfSpace 2) ∞ {x : N // ‖(D.symm x).2‖ ≤ T} := by
  let := normClosedDiscBundleChartedSpace (IB := IB) (V := V) hd T hT
  let := closedDiscBundleChartedSpace (IB := IB) (V := V) hd T hT
  let := closedDiscBundle_isManifold (IB := IB) (V := V) hd T hT
  let := normClosedDiscBundle_isManifold (IB := IB) (V := V) hd T hT
  let := discCoreChartedSpace D hd T hT
  exact DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback
    (I := morseModelWithCornersHalfSpace 2) (n := ∞) (discCoreHomeomorph D T).symm

def SolidModel.ofDiscCore {A : Set X}
    (D : Diffeomorph (IB.prod 𝓘(ℝ, F)) I3 (TotalSpace F V) N ∞)
    (hd : Module.finrank ℝ (EB × F) = 2 + 1) (T : ℝ) (hT : 0 < T)
    (Ψ : PartialDiffeomorph I3 I3 X N ∞) (hAs : A ⊆ Ψ.source)
    (hA : Ψ '' A = {y | ‖(D.symm y).2‖ ≤ T}) : SolidModel.{0, 0} A :=
  letI := discCoreChartedSpace D hd T hT
  haveI := discCore_isManifold D hd T hT
  letI := morseHalfSpaceEuclideanChartedSpace 2
    {x : N // ‖(D.symm x).2‖ ≤ T}
  haveI : IsManifold (𝓡∂ 3) ∞ {x : N // ‖(D.symm x).2‖ ≤ T} :=
    morseHalfSpaceEuclidean_isManifold 2 _
  haveI : CompactSpace {x : N // ‖(D.symm x).2‖ ≤ T} :=
    isCompact_iff_compactSpace.mp (isCompact_discCore D T)
  haveI : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : E3 // 0 ≤ x 0})
  haveI : SecondCountableTopology {x : N // ‖(D.symm x).2‖ ≤ T} :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3)
      {x : N // ‖(D.symm x).2‖ ≤ T}
  haveI : ConnectedSpace {x : N // ‖(D.symm x).2‖ ≤ T} :=
    connectedSpace_discCore D hT.le
  { Piece := {x : N // ‖(D.symm x).2‖ ≤ T}
    param := fun y => Ψ.symm y.1
    embedding :=
      (isSmoothEmbedding_chartedSpaceTransHomeomorph_source_iff
        (morseModelWithCornersHalfSpace 2) (𝓡∂ 3)
        (morseHalfSpaceHomeomorphism 2)
        (morseEuclideanCoordinates 2)
        (morseHalfSpaceHomeomorphism_model 2) I3).mpr
        (discCore_comp_isSmoothEmbedding D hd T hT Ψ (by
          intro y hy
          obtain ⟨a, ha, rfl⟩ : y ∈ Ψ '' A := by rw [hA]; exact hy
          exact Ψ.map_source (hAs ha)))
    range_eq := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨a, ha, hay⟩ : y.1 ∈ Ψ '' A := by rw [hA]; exact y.2
        change Ψ.symm y.1 ∈ A
        rw [← hay]
        have hl : Ψ.symm (Ψ a) = a := Ψ.left_inv (hAs ha)
        rw [hl]
        exact ha
      · intro hx
        refine ⟨⟨Ψ x, ?_⟩, Ψ.left_inv (hAs hx)⟩
        have : Ψ x ∈ Ψ '' A := ⟨x, hx, rfl⟩
        rw [hA] at this
        exact this }

end DiscCore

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
  have e0 : S.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleSet.{0} :=
    Diffeomorph.ofMorseSource (M := {x : Nc // ‖(D.symm x).2‖ ≤ T₀}) Φ
  have e : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleCarrier.{0}.Carrier ≃ₘ⟮
      DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleCarrier.{0}.model, 𝓡∂ 3⟯ S.Piece :=
    e0.symm
  exact ⟨.twistedIBundle S e⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
