/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.Frame

@[expose] public section

section FaceBallVocabularyDefs
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section CurveCrossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def HasPLCurveCrossingOnAt (S A B : Set E) (x : E) : Prop :=
  ∃ (U V : Set E) (φ : E → E) (T P Q : Submodule ℝ E),
    IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ IsPLHomeomorphOn φ U V ∧ φ x = 0 ∧
      Module.finrank ℝ T = 2 ∧ Module.finrank ℝ P = 1 ∧ Module.finrank ℝ Q = 1 ∧
      P ≤ T ∧ Q ≤ T ∧ P ⊓ Q = ⊥ ∧ ∀ᶠ y in 𝓝 x,
        (y ∈ S ↔ φ y ∈ T) ∧ (y ∈ A ↔ φ y ∈ P) ∧ (y ∈ B ↔ φ y ∈ Q)

end CurveCrossing

section FirstHomology

variable {Y : Type u} [TopologicalSpace Y]

def CarriesFirstHomologyOnto (J T : Set Y) : Prop :=
  J ⊆ T ∧ ∀ hJT : J ⊆ T,
    Function.Surjective
      (integralSingularHomologyMap 1 (⟨inclusion hJT, continuous_inclusion hJT⟩ : C(J, T)))

end FirstHomology

section FaceBalls

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}

def FaceBallCells (fbl fblBd : SimplexIndex 𝒦 3 → Set M₂) : Prop :=
  ∀ s, IsPLCellOn 3 (fbl s) (fblBd s)

def FaceBallRimInterior (h : M₁ → M₂) (fbl : SimplexIndex 𝒦 3 → Set M₂) : Prop :=
  ∀ s : SimplexIndex 𝒦 3, h '' simplexRim 𝒦 s.1 ⊆ interior (fbl s)

def FaceBallVertexAvoidance (tgtV : VertexIndex 𝒦 𝒦' → Set M₂)
    (fbl : SimplexIndex 𝒦 3 → Set M₂) : Prop :=
  ∀ (s : SimplexIndex 𝒦 3) (w : VertexIndex 𝒦 𝒦'),
    ¬ Incident w.1 s.1 → fbl s ∩ tgtV w = ∅

def FaceBallOverlap (tgtV : VertexIndex 𝒦 𝒦' → Set M₂)
    (fbl : SimplexIndex 𝒦 3 → Set M₂) : Prop :=
  ∀ s s', s ≠ s' → fbl s ∩ fbl s' ⊆ interior (⋃ w, tgtV w)

def FaceBallTraceCrossing (tgtV : VertexIndex 𝒦 𝒦' → Set M₂)
    (fblBd : SimplexIndex 𝒦 3 → Set M₂) : Prop :=
  ∀ s, ∀ y ∈ fblBd s ∩ frontier (⋃ w, tgtV w),
    ∃ c ∈ (plGroupoid 3).maximalAtlas M₂, y ∈ c.source ∧
      HasPLCrossingAt (c '' (fblBd s ∩ c.source))
        (c '' (frontier (⋃ w, tgtV w) ∩ c.source)) (c y)

def FaceBallEdgeCrossing (tgtV : VertexIndex 𝒦 𝒦' → Set M₂)
    (tgtEBd : EdgeIndex 𝒦 𝒦' → Set M₂) (fblBd : SimplexIndex 𝒦 3 → Set M₂) : Prop :=
  ∀ (s : SimplexIndex 𝒦 3) (e : EdgeIndex 𝒦 𝒦'),
    ∀ y ∈ fblBd s ∩ tgtEBd e,
    ∃ c ∈ (plGroupoid 3).maximalAtlas M₂, y ∈ c.source ∧
      HasPLCurveCrossingOnAt (c '' (frontier (⋃ w, tgtV w) ∩ c.source))
        (c '' (fblBd s ∩ frontier (⋃ w, tgtV w) ∩ c.source))
        (c '' (tgtEBd e ∩ c.source)) (c y)

def FaceBallTraceCarrying (tgtV : VertexIndex 𝒦 𝒦' → Set M₂)
    (fblBd : SimplexIndex 𝒦 3 → Set M₂) : Prop :=
  ∀ s, CarriesFirstHomologyOnto (fblBd s ∩ frontier (faceTorus tgtV s))
    (faceTorus tgtV s)

def FaceBallEdgeCrossingsFinite (tgtEBd : EdgeIndex 𝒦 𝒦' → Set M₂)
    (fblBd : SimplexIndex 𝒦 3 → Set M₂) : Prop :=
  ∀ s, (fblBd s ∩ ⋃ e : EdgeIndex 𝒦 𝒦', tgtEBd e).Finite

variable (𝒦 𝒦') in
structure FaceBallBigon (tgtV tgtVBd : VertexIndex 𝒦 𝒦' → Set M₂)
    (tgtE tgtEBd : EdgeIndex 𝒦 𝒦' → Set M₂)
    (fblBd : SimplexIndex 𝒦 3 → Set M₂) (s : SimplexIndex 𝒦 3) where
  vertex : VertexIndex 𝒦 𝒦'
  edge : EdgeIndex 𝒦 𝒦'
  faceArc : Set M₂
  edgeArc : Set M₂
  endpoints : Set M₂
  disk : Set M₂
  diskBoundary : Set M₂
  isPLCellOn_faceArc : IsPLCellOn 1 faceArc endpoints
  faceArc_subset_faceBallBoundary : faceArc ⊆ fblBd s
  faceArc_subset_vertexBallBoundary : faceArc ⊆ tgtVBd vertex
  endpoints_subset_edgeBoundary : endpoints ⊆ tgtEBd edge
  faceArc_inter_iUnion_eq : faceArc ∩ (⋃ e' : EdgeIndex 𝒦 𝒦', tgtE e') = endpoints
  isPLCellOn_edgeArc : IsPLCellOn 1 edgeArc endpoints
  edgeArc_subset_edgeBoundary : edgeArc ⊆ tgtEBd edge
  faceArc_inter_edgeArc : faceArc ∩ edgeArc = endpoints
  isPLCellOn_disk : IsPLCellOn 2 disk diskBoundary
  disk_subset : disk ⊆ tgtVBd vertex ∩ frontier (⋃ w, tgtV w)
  diskBoundary_eq : diskBoundary = faceArc ∪ edgeArc
  disjoint_faceBallBoundary : ∀ s' : SimplexIndex 𝒦 3, Disjoint (disk \ diskBoundary) (fblBd s')

end FaceBalls

section Trace

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] {U : Set M₁}

noncomputable def traceComponents {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
    (tgtV : VertexIndex 𝒦 𝒦' → Set M₂)
    (fblBd : SimplexIndex 𝒦 3 → Set M₂) (s : SimplexIndex 𝒦 3) :
    Set (Set M₂) :=
  (fun y => connectedComponentIn (fblBd s ∩ frontier (⋃ w, tgtV w)) y) ''
    (fblBd s ∩ frontier (⋃ w, tgtV w))

def FaceBallTraceComponentsFinite {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
    (tgtV : VertexIndex 𝒦 𝒦' → Set M₂) (fblBd : SimplexIndex 𝒦 3 → Set M₂) : Prop :=
  ∀ s, (traceComponents tgtV fblBd s).Finite

end Trace

end DifferentialGeometry.Topology.PiecewiseLinear
end FaceBallVocabularyDefs

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section FirstHomology

variable {Y : Type u} [TopologicalSpace Y]

theorem carriesFirstHomologyOnto_self (T : Set Y) : CarriesFirstHomologyOnto T T := by
  refine ⟨Subset.rfl, fun hJT => ?_⟩
  have hid : (⟨inclusion hJT, continuous_inclusion hJT⟩ : C(T, T)) = ContinuousMap.id T :=
    ContinuousMap.ext fun _ => rfl
  rw [hid, integralSingularHomologyMap_id]
  exact fun x => ⟨x, rfl⟩

end FirstHomology

section Vocabulary

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁}

def vertexBallImage {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
    (c : CutLabelOf 𝒦 𝒦' → Set M₁) (g : M₁ → M₂)
    (w : VertexIndex 𝒦 𝒦') : Set M₂ :=
  g '' c (Label.vertexBall w)

def splitDiskImage {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
    (c : CutLabelOf 𝒦 𝒦' → Set M₁) (g : M₁ → M₂)
    (e : EdgeIndex 𝒦 𝒦') : Set M₂ :=
  g '' c (Label.splitDisk e)

noncomputable def traceCount {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
    (tgtV : VertexIndex 𝒦 𝒦' → Set M₂)
    (fblBd : SimplexIndex 𝒦 3 → Set M₂) (s : SimplexIndex 𝒦 3) : ℕ :=
  (traceComponents tgtV fblBd s).ncard

noncomputable def faceBallBoundaryCrossingCount {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
    (tgtEBd : EdgeIndex 𝒦 𝒦' → Set M₂)
    (fblBd : SimplexIndex 𝒦 3 → Set M₂) (s : SimplexIndex 𝒦 3) : ℕ :=
  (fblBd s ∩ ⋃ e : EdgeIndex 𝒦 𝒦', tgtEBd e).ncard

noncomputable def faceBallRank {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
    (tgtV : VertexIndex 𝒦 𝒦' → Set M₂)
    (tgtEBd : EdgeIndex 𝒦 𝒦' → Set M₂)
    (fblBd : SimplexIndex 𝒦 3 → Set M₂) (s : SimplexIndex 𝒦 3) : ℕ :=
  traceCount tgtV fblBd s + faceBallBoundaryCrossingCount tgtEBd fblBd s

omit [FiniteDimensional ℝ Ea] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] in
theorem faceBallRank_congr {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
    {tgtV : VertexIndex 𝒦 𝒦' → Set M₂}
    {tgtEBd : EdgeIndex 𝒦 𝒦' → Set M₂}
    {fblBd fblBd' : SimplexIndex 𝒦 3 → Set M₂} {s : SimplexIndex 𝒦 3}
    (hs : fblBd s = fblBd' s) :
    faceBallRank tgtV tgtEBd fblBd s = faceBallRank tgtV tgtEBd fblBd' s := by
  simp only [faceBallRank, traceCount, faceBallBoundaryCrossingCount,
    traceComponents, hs]

omit [FiniteDimensional ℝ Ea] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] in
theorem faceBallRank_lt_of_compression {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
    {tgtV : VertexIndex 𝒦 𝒦' → Set M₂}
    {tgtEBd : EdgeIndex 𝒦 𝒦' → Set M₂}
    {fblBd fblBd' : SimplexIndex 𝒦 3 → Set M₂} {s : SimplexIndex 𝒦 3}
    (hc : traceCount tgtV fblBd' s + 1 ≤ traceCount tgtV fblBd s)
    (hp : faceBallBoundaryCrossingCount tgtEBd fblBd' s ≤ faceBallBoundaryCrossingCount tgtEBd fblBd s) :
    faceBallRank tgtV tgtEBd fblBd' s < faceBallRank tgtV tgtEBd fblBd s := by
  simp only [faceBallRank]
  omega

omit [FiniteDimensional ℝ Ea] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] in
theorem faceBallRank_lt_of_bigonSlide {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
    {tgtV : VertexIndex 𝒦 𝒦' → Set M₂}
    {tgtEBd : EdgeIndex 𝒦 𝒦' → Set M₂}
    {fblBd fblBd' : SimplexIndex 𝒦 3 → Set M₂} {s : SimplexIndex 𝒦 3}
    (hc : traceCount tgtV fblBd' s = traceCount tgtV fblBd s)
    (hp : faceBallBoundaryCrossingCount tgtEBd fblBd' s + 2 = faceBallBoundaryCrossingCount tgtEBd fblBd s) :
    faceBallRank tgtV tgtEBd fblBd' s < faceBallRank tgtV tgtEBd fblBd s := by
  simp only [faceBallRank]
  omega

def FaceBallInvariants (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U) (h : M₁ → M₂)
    (H : Finset Ea → Set M₂) (tgtV : VertexIndex 𝒦 𝒦' → Set M₂)
    (tgtEBd : EdgeIndex 𝒦 𝒦' → Set M₂)
    (fbl fblBd : SimplexIndex 𝒦 3 → Set M₂) : Prop :=
  FaceBallCells fbl fblBd ∧ FaceBallRimInterior h fbl ∧ FaceBallVertexAvoidance tgtV fbl ∧
    FaceBallOverlap tgtV fbl ∧ FaceBallTraceCrossing tgtV fblBd ∧
    FaceBallEdgeCrossing tgtV tgtEBd fblBd ∧ FaceBallTraceCarrying tgtV fblBd ∧
    FaceBallEdgeCrossingsFinite tgtEBd fblBd ∧ FaceBallTraceComponentsFinite tgtV fblBd ∧
    Exterior 𝒦 𝒦' h H tgtV fbl

def Compression (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U)
    (tgtVBd : VertexIndex 𝒦 𝒦' → Set M₂)
    (tgtE : EdgeIndex 𝒦 𝒦' → Set M₂)
    (fbl fblBd : SimplexIndex 𝒦 3 → Set M₂) (s : SimplexIndex 𝒦 3) : Prop :=
  ∃ (w : VertexIndex 𝒦 𝒦') (Dj Jd : Set M₂),
    IsPLCellOn 2 Dj Jd ∧ Dj ⊆ tgtVBd w ∧ Jd ⊆ fblBd s ∧ Dj ∩ fblBd s = Jd ∧
      (∀ e : EdgeIndex 𝒦 𝒦', Disjoint Dj (tgtE e)) ∧
      ∀ s' : SimplexIndex 𝒦 3, s' ≠ s → Disjoint (Dj \ Jd) (fbl s')

def BigonSlide (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U)
    (tgtV tgtVBd : VertexIndex 𝒦 𝒦' → Set M₂)
    (tgtE tgtEBd : EdgeIndex 𝒦 𝒦' → Set M₂)
    (fblBd : SimplexIndex 𝒦 3 → Set M₂) (s : SimplexIndex 𝒦 3) : Prop :=
  Nonempty (FaceBallBigon 𝒦 𝒦' tgtV tgtVBd tgtE tgtEBd fblBd s)

omit [FiniteDimensional ℝ Ea] in
theorem bigonSlide_iff {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
    {tgtV tgtVBd : VertexIndex 𝒦 𝒦' → Set M₂}
    {tgtE tgtEBd : EdgeIndex 𝒦 𝒦' → Set M₂}
    {fblBd : SimplexIndex 𝒦 3 → Set M₂} {s : SimplexIndex 𝒦 3} :
    BigonSlide 𝒦 𝒦' tgtV tgtVBd tgtE tgtEBd fblBd s ↔
      ∃ (w : VertexIndex 𝒦 𝒦') (e : EdgeIndex 𝒦 𝒦') (B B' Bb Dj Jd : Set M₂),
        IsPLCellOn 1 B Bb ∧ B ⊆ fblBd s ∧ B ⊆ tgtVBd w ∧ Bb ⊆ tgtEBd e ∧
          B ∩ (⋃ e' : EdgeIndex 𝒦 𝒦', tgtE e') = Bb ∧
          IsPLCellOn 1 B' Bb ∧ B' ⊆ tgtEBd e ∧ B ∩ B' = Bb ∧
          IsPLCellOn 2 Dj Jd ∧ Dj ⊆ tgtVBd w ∩ frontier (⋃ w, tgtV w) ∧ Jd = B ∪ B' ∧
          ∀ s' : SimplexIndex 𝒦 3, Disjoint (Dj \ Jd) (fblBd s') :=
  ⟨fun ⟨⟨w, e, B, B', Bb, Dj, Jd, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩⟩ =>
      ⟨w, e, B, B', Bb, Dj, Jd, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩,
    fun ⟨w, e, B, B', Bb, Dj, Jd, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ =>
      ⟨⟨w, e, B, B', Bb, Dj, Jd, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩⟩⟩

end Vocabulary

end DifferentialGeometry.Topology.PiecewiseLinear
