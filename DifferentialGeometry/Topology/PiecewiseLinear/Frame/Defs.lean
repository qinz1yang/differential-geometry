/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Logic.Relation
public import DifferentialGeometry.Topology.PiecewiseLinear.SpineInclusionFundamentalGroup
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
public import DifferentialGeometry.Topology.FundamentalGroup.Carrying

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v

section Annulus

variable {M : Type*} [TopologicalSpace M]

def IsAnnulusOn (A A₀ A₁ : Set M) : Prop :=
  ∃ φ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Icc (0 : ℝ) 1) ≃ₜ A,
    A₀ = Subtype.val '' (φ '' {p | (p.2 : ℝ) = 0}) ∧
    A₁ = Subtype.val '' (φ '' {p | (p.2 : ℝ) = 1})

theorem isAnnulusOn_univ_prod :
    IsAnnulusOn
        (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Icc (0 : ℝ) 1))
        {p | (p.2 : ℝ) = 0} {p | (p.2 : ℝ) = 1} ∧
      Disjoint
        {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Icc (0 : ℝ) 1 |
          (p.2 : ℝ) = 0}
        {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Icc (0 : ℝ) 1 |
          (p.2 : ℝ) = 1} := by
  have key : ∀ S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Icc (0 : ℝ) 1),
      Subtype.val '' ((Homeomorph.Set.univ
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Icc (0 : ℝ) 1)).symm '' S) = S := by
    intro S
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact hz
    · exact fun x hx => ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨⟨(Homeomorph.Set.univ _).symm, (key _).symm, (key _).symm⟩,
    Set.disjoint_left.mpr fun p hp hp' => ?_⟩
  exact absurd (hp.symm.trans hp') zero_ne_one

theorem IsAnnulusOn.first_subset {A A₀ A₁ : Set M} (h : IsAnnulusOn A A₀ A₁) : A₀ ⊆ A := by
  obtain ⟨φ, h₀, -⟩ := h
  rw [h₀]
  rintro _ ⟨z, -, rfl⟩
  exact z.2

theorem IsAnnulusOn.second_subset {A A₀ A₁ : Set M} (h : IsAnnulusOn A A₀ A₁) : A₁ ⊆ A := by
  obtain ⟨φ, -, h₁⟩ := h
  rw [h₁]
  rintro _ ⟨z, -, rfl⟩
  exact z.2

end Annulus

inductive Label (Vx Tt Ed Fc Pa Ar Eg Mk : Type v) : Type v
  | vertexBall (v : Vx)
  | tetraBall (t : Tt)
  | splitDisk (e : Ed)
  | faceDisk (s : Fc)
  | patch (x : Pa)
  | faceArc (a : Ar)
  | edgeArc (i : Eg)
  | markedPoint (p : Mk)

def dim {Vx Tt Ed Fc Pa Ar Eg Mk : Type v} :
    Label Vx Tt Ed Fc Pa Ar Eg Mk → ℕ
  | .vertexBall _ => 3
  | .tetraBall _ => 3
  | .splitDisk _ => 2
  | .faceDisk _ => 2
  | .patch _ => 2
  | .faceArc _ => 1
  | .edgeArc _ => 1
  | .markedPoint _ => 0

def labelCarrier {M : Type*} {Vx Tt Ed Fc Pa Ar Eg Mk : Type v}
    (cV : Vx → Set M) (cT : Tt → Set M) (cE : Ed → Set M) (cF : Fc → Set M)
    (cP : Pa → Set M) (cA : Ar → Set M) (cG : Eg → Set M) (cM : Mk → Set M) :
    Label Vx Tt Ed Fc Pa Ar Eg Mk → Set M
  | .vertexBall v => cV v
  | .tetraBall t => cT t
  | .splitDisk e => cE e
  | .faceDisk s => cF s
  | .patch x => cP x
  | .faceArc a => cA a
  | .edgeArc i => cG i
  | .markedPoint p => cM p

def faceCellsInCarrier {Λ : Type*} {M : Type*} (c : Λ → Set M) (l : Λ) : Set Λ :=
  {m | c m ⊆ c l}

theorem dim_eq_three {Vx Tt Ed Fc Pa Ar Eg Mk : Type v}
    {l : Label Vx Tt Ed Fc Pa Ar Eg Mk} (hl : dim l = 3) :
    (∃ v, l = .vertexBall v) ∨ ∃ t, l = .tetraBall t := by
  cases l with
  | vertexBall v => exact Or.inl ⟨v, rfl⟩
  | tetraBall t => exact Or.inr ⟨t, rfl⟩
  | splitDisk e => simp [dim] at hl
  | faceDisk s => simp [dim] at hl
  | patch x => simp [dim] at hl
  | faceArc a => simp [dim] at hl
  | edgeArc i => simp [dim] at hl
  | markedPoint p => simp [dim] at hl


section Triangulation

variable {Ea : Type*} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {U : Set X}

def simplexBody (𝒦 : LocallyFinitePLPieceIn Ea 3 X U) (t : Finset Ea) : Set X :=
  𝒦.map '' convexHull ℝ (t : Set Ea)

def simplexRim (𝒦 : LocallyFinitePLPieceIn Ea 3 X U) (t : Finset Ea) : Set X :=
  ⋃ s ∈ {s : Finset Ea | s ⊂ t}, simplexBody 𝒦 s

def graphSkeletonSpace (𝒦 : LocallyFinitePLPieceIn Ea 3 X U) : Set X :=
  ⋃ t ∈ {t : Finset Ea | t ∈ 𝒦.complex.faces ∧ t.card ≤ 2}, simplexBody 𝒦 t

def CarrierSupport (𝒦 : LocallyFinitePLPieceIn Ea 3 X U) (t : Finset Ea) : Set X :=
  ⋃ w ∈ (t : Set Ea), ⋃ s ∈ {s : Finset Ea | s ∈ 𝒦.complex.faces ∧ w ∈ s}, simplexBody 𝒦 s

def Incident (s t : Finset Ea) : Prop := (s : Set Ea) ⊆ convexHull ℝ (t : Set Ea)

abbrev SimplexIndex (𝒦 : LocallyFinitePLPieceIn Ea 3 X U) (k : ℕ) :=
  {t : Finset Ea // t ∈ 𝒦.complex.faces ∧ t.card = k}

abbrev GraphIndex (𝒦 : LocallyFinitePLPieceIn Ea 3 X U) (Γ : Set X) (k : ℕ) :=
  {t : Finset Ea // t ∈ 𝒦.complex.faces ∧ t.card = k ∧ simplexBody 𝒦 t ⊆ Γ}

abbrev VertexIndex (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 X U) :=
  GraphIndex 𝒦' (graphSkeletonSpace 𝒦) 1

abbrev EdgeIndex (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 X U) :=
  GraphIndex 𝒦' (graphSkeletonSpace 𝒦) 2

abbrev PatchIndex (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 X U) :=
  {p : SimplexIndex 𝒦 4 × VertexIndex 𝒦 𝒦' //
    Incident p.2.1 p.1.1}

abbrev ArcIndex (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 X U) :=
  {p : SimplexIndex 𝒦 3 × VertexIndex 𝒦 𝒦' //
    Incident p.2.1 p.1.1}

abbrev EdgeArcIndex (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 X U) :=
  {p : SimplexIndex 𝒦 4 × EdgeIndex 𝒦 𝒦' //
    Incident p.2.1 p.1.1}

abbrev MarkIndex (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 X U) :=
  {p : SimplexIndex 𝒦 3 × EdgeIndex 𝒦 𝒦' //
    Incident p.2.1 p.1.1}

abbrev CutLabelOf (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 X U) :=
  Label (VertexIndex 𝒦 𝒦') (SimplexIndex 𝒦 4)
    (EdgeIndex 𝒦 𝒦') (SimplexIndex 𝒦 3) (PatchIndex 𝒦 𝒦')
    (ArcIndex 𝒦 𝒦') (EdgeArcIndex 𝒦 𝒦') (MarkIndex 𝒦 𝒦')

def CutStep {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 X U} :
    CutLabelOf 𝒦 𝒦' → CutLabelOf 𝒦 𝒦' → Prop
  | .splitDisk e, .vertexBall w => w.1 ⊆ e.1
  | .patch x, .vertexBall w => x.1.2 = w
  | .faceDisk s, .tetraBall t => Incident s.1 t.1
  | .patch x, .tetraBall t => x.1.1 = t
  | .edgeArc i, .splitDisk e => i.1.2 = e
  | .faceArc a, .faceDisk s => a.1.1 = s
  | .faceArc a, .patch x => a.1.2 = x.1.2 ∧ Incident a.1.1.1 x.1.1.1
  | .edgeArc i, .patch x => i.1.1 = x.1.1 ∧ x.1.2.1 ⊆ i.1.2.1
  | .markedPoint p, .faceArc a => p.1.1 = a.1.1 ∧ a.1.2.1 ⊆ p.1.2.1
  | .markedPoint p, .edgeArc i => p.1.2 = i.1.2 ∧ Incident p.1.1.1 i.1.1.1
  | _, _ => False

def CutLe {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 X U} :
    CutLabelOf 𝒦 𝒦' → CutLabelOf 𝒦 𝒦' → Prop :=
  Relation.ReflTransGen CutStep

end Triangulation


section FrameData

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]

def cellThickening {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
    (h : M₁ → M₂) (Cp : VertexIndex 𝒦 𝒦' → Set M₁)
    (ε : VertexIndex 𝒦 𝒦' → ℝ) (w : VertexIndex 𝒦 𝒦') : Set M₂ :=
  ⋃ x ∈ Cp w, Metric.ball (h x) (ε w)


structure VertexCellData {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    {M₁ : Type u} [TopologicalSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
    {M₂ : Type u} [TopologicalSpace M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
    {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
    (Cp CpBd Cc CcBd Kcore : VertexIndex 𝒦 𝒦' → Set M₁)
    (h : M₁ → M₂) (src : CutLabelOf 𝒦 𝒦' → Set M₁)
    (Q : VertexIndex 𝒦 𝒦' → Set M₂) : Prop where
  isPLCellOn :
    (∀ w, IsPLCellOn 3 (Cc w) (CcBd w))
  subset :
    (∀ w, src (.vertexBall w) ⊆ Cc w ∧ Cp w ⊆ Cc w ∧ Cc w ⊆ U)
  exists_chart :
    (∀ w, ∃ c ∈ (plGroupoid 3).maximalAtlas M₂, h '' Cc w ⊆ c.source)
  isPLCellOnInterior :
    (∀ w, IsPLCellOn 3 (Cp w) (CpBd w))
  simplexBody_subset :
    (∀ w, simplexBody 𝒦' w.1 ⊆ interior (Cp w))
  image_subset :
    (∀ w, h '' Cc w ⊆ interior (Q w))
  locallyFinite :
    (∀ x ∈ ⋃ w, Cc w, ∃ V ∈ 𝓝 x, {w | (Cc w ∩ V).Nonempty}.Finite)
  isCompact :
    (∀ w, IsCompact (Kcore w) ∧ simplexBody 𝒦' w.1 ⊆ Kcore w ∧ Kcore w ⊆ Cp w \ CpBd w)
  graphSkeletonSpace_subset :
    graphSkeletonSpace 𝒦 ⊆ (⋃ w, Kcore w)


structure EdgeCollarData {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    {M₁ : Type u} [TopologicalSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
    {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
    (Cp CpBd Cc : VertexIndex 𝒦 𝒦' → Set M₁)
    (Sn Tn Aa Ab₀ Ab₁ : EdgeIndex 𝒦 𝒦' → Set M₁)
    (src : CutLabelOf 𝒦 𝒦' → Set M₁)
    (ends : EdgeIndex 𝒦 𝒦' → VertexIndex 𝒦 𝒦' × VertexIndex 𝒦 𝒦') : Prop where
  edgeEnds :
    (∀ e, (ends e).1 ≠ (ends e).2 ∧
    (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea) ∧
    src (.splitDisk e) = src (.vertexBall (ends e).1) ∩ src (.vertexBall (ends e).2))
  sphere :
    (∀ e, IsPolyhedralSphere (n := 3) 1 (CpBd (ends e).1 ∩ CpBd (ends e).2) ∧
    CpBd (ends e).1 ∩ CpBd (ends e).2 ⊆ src (.splitDisk e))
  isLocallyFiniteRegularNeighborhoodOf :
    (∀ e, IsLocallyFiniteRegularNeighborhoodOf (n := 3) (Sn e)
    (CpBd (ends e).1 ∩ CpBd (ends e).2) U ∧
    IsLocallyFiniteRegularNeighborhoodOf (n := 3) (Tn e)
    (CpBd (ends e).1 ∩ CpBd (ends e).2) U)
  solidTorus :
    (∀ e, Tn e ⊆ interior (Sn e) ∧ IsTopologicalSolidTorus (Sn e) ∧
    IsTopologicalSolidTorus (Tn e) ∧ Disjoint (Sn e) (graphSkeletonSpace 𝒦))
  subset_vertexCell :
    (∀ e, ∀ w, w = (ends e).1 ∨ w = (ends e).2 → Sn e ⊆ Cc w)
  disjoint :
    (∀ e d, e ≠ d → Disjoint (Sn e) (Sn d))
  annulus :
    (∀ e, Aa e = CpBd (ends e).1 ∩ Tn e ∧ IsAnnulusOn (Aa e) (Ab₀ e) (Ab₁ e))
  endpoint_subset :
    (∀ e, Ab₀ e ⊆ interior (Cp (ends e).2) ∧ Ab₁ e ∩ Cp (ends e).2 = ∅)
  carriesFundamentalGroupOnto :
    (∀ e, DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto (Ab₀ e) (Tn e) ∧
    DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto (Ab₁ e) (Tn e) ∧
    DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto (Ab₀ e) (Sn e))
  disjoint_interior :
    (∀ w w', w ≠ w' → (¬ ∃ e : EdgeIndex 𝒦 𝒦',
    (w = (ends e).1 ∧ w' = (ends e).2) ∨ (w = (ends e).2 ∧ w' = (ends e).1)) →
    Disjoint (Cp w) (Cp w'))


structure BandAnnulusData {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    {M₁ : Type u} [TopologicalSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
    {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
    (Cp CpBd : VertexIndex 𝒦 𝒦' → Set M₁)
    (Sn Tn : EdgeIndex 𝒦 𝒦' → Set M₁)
    (Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : EdgeIndex 𝒦 𝒦' → Set M₁)
    (ends : EdgeIndex 𝒦 𝒦' → VertexIndex 𝒦 𝒦' × VertexIndex 𝒦 𝒦') : Prop where
  subset_vertexCellBoundary :
    (∀ e, Bb e ⊆ CpBd (ends e).2 ∧ IsAnnulusOn (Bb e) (Bb₀ e) (Bb₁ e))
  inter_subset :
    (∀ e, Tn e ∩ CpBd (ends e).2 ⊆ Bb e \ (Bb₀ e ∪ Bb₁ e))
  subset_edgeCollar :
    (∀ e, Bb e ⊆ interior (Sn e) ∧ Bb₀ e ∪ Bb₁ e ⊆ Sn e \ Tn e)
  annulus :
    (∀ e, IsAnnulusOn (Bc e) (Bc₀ e) (Bc₁ e) ∧ Bc e ⊆ Bb e ∩ interior (Tn e))
  inter_subset_annulus :
    (∀ e, CpBd (ends e).1 ∩ CpBd (ends e).2 ⊆ Bc e \ (Bc₀ e ∪ Bc₁ e))
  connectedComponent :
    (∀ e, (∃ y₀ ∈ Bb e ∩ Cp (ends e).1, ∀ z ∈ Bb e ∩ Cp (ends e).1, z ∉ Tn e →
    z ∈ connectedComponentIn (Bb e ∩ Cp (ends e).1) y₀) ∧
    ∃ y₀ ∈ Bb e \ Cp (ends e).1, ∀ z ∈ Bb e \ Cp (ends e).1, z ∉ Tn e →
    z ∈ connectedComponentIn (Bb e \ Cp (ends e).1) y₀)


structure DistanceMargins {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    {M₁ M₂ : Type u} [TopologicalSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
    [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
    {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
    (Cp CpBd Cc CcBd Kcore : VertexIndex 𝒦 𝒦' → Set M₁)
    (Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc₀ Bc₁ : EdgeIndex 𝒦 𝒦' → Set M₁)
    (ε : VertexIndex 𝒦 𝒦' → ℝ) (h : M₁ → M₂) (Q : VertexIndex 𝒦 𝒦' → Set M₂)
    (ends : EdgeIndex 𝒦 𝒦' → VertexIndex 𝒦 𝒦' × VertexIndex 𝒦 𝒦') : Prop where
  epsilon_pos :
    (∀ w, 0 < ε w)
  ball_subset :
    (∀ w, ∀ x ∈ Cc w, Metric.ball (h x) (ε w) ⊆ interior (Q w))
  ball_subset_inter :
    (∀ e, ∀ x ∈ Sn e, Metric.ball (h x) (ε (ends e).1 + ε (ends e).2) ⊆
    interior (Q (ends e).1) ∩ interior (Q (ends e).2))
  dist_lt_epsilon_vertexBoundary :
    (∀ w, ∀ x ∈ CcBd w, ∀ y ∈ h '' simplexBody 𝒦' w.1, ε w < dist (h x) y)
  dist_lt_epsilon_cellBoundary :
    (∀ w, ∀ x ∈ CpBd w, ∀ y ∈ h '' simplexBody 𝒦' w.1, ε w < dist (h x) y)
  dist_lt_epsilon_band :
    (∀ e, ∀ x ∈ Bb₀ e ∪ Bb₁ e, ∀ y ∈ Tn e,
    ε (ends e).1 + ε (ends e).2 < dist (h x) (h y))
  dist_lt_epsilon_annulus :
    (∀ e, ∀ x ∈ CpBd (ends e).1 \ (Aa e \ (Ab₀ e ∪ Ab₁ e)), ∀ y ∈ CpBd (ends e).2,
    ε (ends e).1 + ε (ends e).2 < dist (h x) (h y))
  dist_lt_epsilon_bandBoundary :
    (∀ e, ∀ x ∈ CpBd (ends e).1, ∀ y ∈ CpBd (ends e).2 \ (Bb e \ (Bb₀ e ∪ Bb₁ e)),
    ε (ends e).1 + ε (ends e).2 < dist (h x) (h y))
  dist_lt_epsilon_arc :
    (∀ e, ∀ x ∈ Ab₁ e, ∀ y ∈ Cp (ends e).2,
    ε (ends e).1 + ε (ends e).2 < dist (h x) (h y))
  dist_lt_epsilon_interior :
    (∀ e, ∀ x ∈ Bb e, ∀ y ∈ Cc (ends e).1 \ interior (Sn e),
    ε (ends e).1 + ε (ends e).2 < dist (h x) (h y))
  dist_lt_epsilon_bandAnnulus :
    (∀ e, ∀ x ∈ Bc₀ e ∪ Bc₁ e, ∀ y ∈ Sn e \ interior (Tn e),
    ε (ends e).1 + ε (ends e).2 < dist (h x) (h y))
  dist_lt_epsilon_skeleton :
    (∀ e, ∀ w, w = (ends e).1 ∨ w = (ends e).2 →
    ∀ x ∈ Sn e, ∀ y ∈ graphSkeletonSpace 𝒦, ε w < dist (h x) (h y))
  dist_lt_epsilon_simplexBody :
    (∀ e w, ∀ x ∈ Sn e, ∀ y ∈ simplexBody 𝒦' w.1,
    ε (ends e).1 + ε w < dist (h x) (h y))
  dist_lt_epsilon_otherVertexBoundary :
    (∀ e w, w ≠ (ends e).1 → w ≠ (ends e).2 → ∀ x ∈ Sn e, ∀ y ∈ CpBd w,
    ε (ends e).1 + ε w < dist (h x) (h y))
  dist_lt_epsilon_vertexCells :
    (∀ w w', Disjoint (Cp w) (Cp w') → ∀ x ∈ Cp w, ∀ y ∈ Cp w',
    ε w + ε w' < dist (h x) (h y))
  dist_lt_epsilon_edgeCollars :
    (∀ e d, e ≠ d → ∀ x ∈ Sn e, ∀ y ∈ Sn d,
    ε (ends e).1 + ε (ends d).1 < dist (h x) (h y))
  stability :
    (∀ w, ∀ F : M₁ → M₂, IsPLHomeomorphInto 3 F (Cp w) →
    (∀ z ∈ Cp w, dist (h z) (F z) < ε w) → h '' Kcore w ⊆ interior (F '' Cp w))
  dist_lt_epsilon_core :
    (∀ e w, ∀ x ∈ Sn e, ∀ y ∈ Kcore w, ε (ends e).1 + ε w < dist (h x) (h y))
  dist_lt_epsilon_vertexBody :
    (∀ w w', w ≠ w' → ∀ x ∈ Cp w', ∀ y ∈ simplexBody 𝒦' w.1, ε w' < dist (h x) (h y))
  thickening_disjoint :
    ∀ e d, e ≠ d →
    Disjoint (cellThickening h Cp ε (ends e).1 ∩
    cellThickening h Cp ε (ends e).2)
    (cellThickening h Cp ε (ends d).1 ∩
    cellThickening h Cp ε (ends d).2)

end FrameData

end DifferentialGeometry.Topology.PiecewiseLinear
