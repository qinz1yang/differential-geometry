import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyCertificateParts

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

local instance diskChartsBase_FC39P0 : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

def ActualComponent {X : Type*} [TopologicalSpace X] (S : Set X) : Type _ :=
  { C : Set X // ∃ x ∈ S, C = connectedComponentIn S x }

def ActualComponent.of {X : Type*} [TopologicalSpace X] {S : Set X} {x : X} (hx : x ∈ S) :
    ActualComponent S :=
  ⟨connectedComponentIn S x, x, hx, rfl⟩

theorem ActualComponent.eq_of_mem {X : Type*} [TopologicalSpace X] {S : Set X}
    {C C' : ActualComponent S} {z : X} (hz : z ∈ C.1) (hz' : z ∈ C'.1) : C = C' := by
  obtain ⟨x, -, hx⟩ := C.2
  obtain ⟨x', -, hx'⟩ := C'.2
  apply Subtype.ext
  rw [hx, hx']
  rw [hx] at hz
  rw [hx'] at hz'
  rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']

theorem ActualComponent.disjoint_of_ne {X : Type*} [TopologicalSpace X] {S : Set X}
    {C C' : ActualComponent S} (h : C ≠ C') : Disjoint C.1 C'.1 :=
  Set.disjoint_left.2 fun _ hz hz' => h (ActualComponent.eq_of_mem hz hz')

theorem ActualComponent.subset {X : Type*} [TopologicalSpace X] {S : Set X}
    (C : ActualComponent S) : C.1 ⊆ S := by
  obtain ⟨x, -, hx⟩ := C.2
  rw [hx]
  exact connectedComponentIn_subset S x

def relInt {X : Type*} [TopologicalSpace X] (A S : Set X) : Set X :=
  Subtype.val '' interior ((Subtype.val : A → X) ⁻¹' S)

def pieceBoundary {W : CompactCarrier.{u}} (P : PieceEmbedding W) : Set W.Carrier :=
  P.map '' (𝓡∂ 3).boundary P.Piece

structure ZeroDomains (W : CompactCarrier.{u}) where
  count : ℕ
  piece : Fin count → PieceEmbedding W
  disjoint : Pairwise fun i j => Disjoint (range (piece i).map) (range (piece j).map)
  ratio : Fin count → W.Carrier → ℝ
  near : Fin count → TopologicalSpace.Opens W.Carrier
  near_interior : ∀ i, (near i : Set W.Carrier) ⊆ W.interior
  ratio_smooth : ∀ i, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (ratio i)
  ratio_regular : ∀ i x, ratio i x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) (ratio i) x ≠ 0
  zero_subset_near : ∀ i, {x | ratio i x = 0} ⊆ near i
  boundary_eq : ∀ i, pieceBoundary (piece i) = {x | ratio i x = 0}
  range_eq : ∀ i, range (piece i).map = {x | ratio i x ≤ 0}
  model : (i : Fin count) → ZeroModel (piece i) ⊕ {C : ClosedZeroPiece W // C.piece = piece i}

structure EdgeBundle (W : CompactCarrier.{u}) where
  Base : Type u
  [baseTop : TopologicalSpace Base]
  [baseCharts : ChartedSpace (EuclideanSpace ℝ (Fin 1)) Base]
  [baseSmooth : IsManifold (𝓡 1) ∞ Base]
  [baseT2 : T2Space Base]
  source : TopologicalSpace.Opens W.Carrier
  source_interior : (source : Set W.Carrier) ⊆ W.interior
  proj : C(source, Base)
  proj_smooth : ContMDiff W.model (𝓡 1) ∞ proj
  proj_submersion : ∀ x, Surjective (mfderiv W.model (𝓡 1) proj x)
  height : source → ℝ
  height_smooth : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ height
  level : ℝ
  rank_two : ∀ x, height x = level → Surjective fun v : TangentSpace W.model (x : W.Carrier) =>
    (mfderiv W.model (𝓡 1) proj x v, mfderiv W.model 𝓘(ℝ, ℝ) height x v)
  proper : ∀ K : Set Base, IsCompact K →
    IsCompact (Subtype.val '' {x : source | proj x ∈ K ∧ height x ≤ level})
  fibre_disk : ∀ c : Base, ∃ φ : ClosedCell 2 → W.Carrier,
    IsSmoothEmbedding (𝓡∂ 2) W.model ∞ φ ∧
      range φ = Subtype.val '' {x : source | proj x = c ∧ height x ≤ level}
  cbase : Set Base
  cbase_compact : IsCompact cbase
  cbase_domain : ∀ c ∈ frontier cbase, ∃ U : TopologicalSpace.Opens Base, c ∈ U ∧
    ∃ φ : Base → ℝ, ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U ∧ φ c = 0 ∧
      mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧ cbase ∩ U = {c' | c' ∈ U ∧ 0 ≤ φ c'}

attribute [instance] EdgeBundle.baseTop EdgeBundle.baseCharts EdgeBundle.baseSmooth
  EdgeBundle.baseT2

namespace EdgeBundle

variable {W : CompactCarrier.{u}} (P : EdgeBundle W)

def edgePiece : Set W.Carrier :=
  Subtype.val '' {x : P.source | P.proj x ∈ P.cbase ∧ P.height x ≤ P.level}

def vertical : Set W.Carrier :=
  Subtype.val '' {x : P.source | P.proj x ∈ P.cbase ∧ P.height x = P.level}

def disk (c : P.Base) : Set W.Carrier :=
  Subtype.val '' {x : P.source | P.proj x = c ∧ P.height x ≤ P.level}

def rim (c : P.Base) : Set W.Carrier :=
  Subtype.val '' {x : P.source | P.proj x = c ∧ P.height x = P.level}

def EdgeEnd : Type u :=
  {c : P.Base // c ∈ frontier P.cbase}

abbrev EdgeBaseComponent : Type u :=
  ActualComponent P.cbase

abbrev EdgeActualComponent : Type u :=
  ActualComponent P.edgePiece

def wholeComponent (C : P.EdgeBaseComponent) : Set W.Carrier :=
  Subtype.val '' {x : P.source | P.proj x ∈ C.1 ∧ P.height x ≤ P.level}

def wholeVertical (C : P.EdgeBaseComponent) : Set W.Carrier :=
  Subtype.val '' {x : P.source | P.proj x ∈ C.1 ∧ P.height x = P.level}

theorem frontier_cbase_subset : frontier P.cbase ⊆ P.cbase :=
  P.cbase_compact.isClosed.frontier_subset

def EdgeEnd.component {P : EdgeBundle W} (e : P.EdgeEnd) : P.EdgeBaseComponent :=
  ActualComponent.of (P.frontier_cbase_subset e.2)

theorem disk_disjoint {c c' : P.Base} (h : c ≠ c') : Disjoint (P.disk c) (P.disk c') := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, ⟨hx, -⟩, rfl⟩ ⟨y, ⟨hy, -⟩, hxy⟩
  have : y = x := Subtype.ext hxy
  subst this
  exact h (hx.symm.trans hy)

theorem wholeComponent_disjoint {C C' : P.EdgeBaseComponent} (h : C ≠ C') :
    Disjoint (P.wholeComponent C) (P.wholeComponent C') := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, ⟨hx, -⟩, rfl⟩ ⟨y, ⟨hy, -⟩, hxy⟩
  have : y = x := Subtype.ext hxy
  subst this
  exact h (ActualComponent.eq_of_mem hx hy)

end EdgeBundle

structure CircleBundle (W : CompactCarrier.{u}) where
  Base : Type u
  [baseTop : TopologicalSpace Base]
  [baseCharts : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Base]
  [baseSmooth : IsManifold (𝓡 2) ∞ Base]
  [baseT2 : T2Space Base]
  domain : TopologicalSpace.Opens W.Carrier
  domain_interior : (domain : Set W.Carrier) ⊆ W.interior
  proj : C(domain, Base)
  proj_smooth : ContMDiff W.model (𝓡 2) ∞ proj
  proj_submersion : ∀ x, Surjective (mfderiv W.model (𝓡 2) proj x)
  neighborhood : Base → TopologicalSpace.Opens Base
  mem_neighborhood : ∀ c, c ∈ neighborhood c
  trivialization : (c : Base) →
    (TopologicalSpace.Opens.comap proj (neighborhood c))
      ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ ((neighborhood c) × Circle)
  projection_trivialization : ∀ c x, ((trivialization c x).1).val = proj x.val
  cbase : Set Base
  cbase_compact : IsCompact cbase

attribute [instance] CircleBundle.baseTop CircleBundle.baseCharts CircleBundle.baseSmooth
  CircleBundle.baseT2

def CircleBundle.region {W : CompactCarrier.{u}} (R : CircleBundle W) : Set W.Carrier :=
  Subtype.val '' (R.proj ⁻¹' R.cbase)

def CircleBundle.fibre {W : CompactCarrier.{u}} (R : CircleBundle W) (c : R.Base) :
    Set W.Carrier :=
  Subtype.val '' (R.proj ⁻¹' {c})

def CircleBundle.tube {W : CompactCarrier.{u}} (R : CircleBundle W) (V : Set R.Base) :
    Set W.Carrier :=
  Subtype.val '' (R.proj ⁻¹' V)

abbrev ModelBoundaryFace {W : CompactCarrier.{u}} (P : PieceEmbedding W) : Type u :=
  ActualComponent ((𝓡∂ 3).boundary P.Piece)

structure CuspCores (W : CompactCarrier.{u}) {n : ℕ} (E : BoundaryTori W n) where
  ports : W.model.boundary W.Carrier = E.image
  piece : Fin n → PieceEmbedding W
  product : ∀ b, (Torus × Icc (0 : ℝ) 1) ≃ₘ⟮torusModel.prod (𝓡∂ 1), 𝓡∂ 3⟯ (piece b).Piece
  external_end : ∀ b t, (piece b).map (product b (t, iccEnd false)) = E.torusMap b t
  collar_owned : ∀ b, (E.collar b).target ⊆ range (piece b).map
  collar_closure_off : ∀ b, Disjoint (closure (E.collar b).target)
    (range fun t => (piece b).map (product b (t, iccEnd true)))
  disjoint : Pairwise fun b b' => Disjoint (range (piece b).map) (range (piece b').map)
  cuspFn : Fin n → W.Carrier → ℝ
  near : Fin n → TopologicalSpace.Opens W.Carrier
  near_interior : ∀ b, (near b : Set W.Carrier) ⊆ W.interior
  fn_smooth : ∀ b, ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ (cuspFn b) (near b)
  fn_regular : ∀ b, ∀ x ∈ near b, cuspFn b x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) (cuspFn b) x ≠ 0
  internal_eq : ∀ b, (range fun t => (piece b).map (product b (t, iccEnd true))) =
    {x | x ∈ near b ∧ cuspFn b x = 0}
  near_eq : ∀ b, range (piece b).map ∩ near b = {x | x ∈ near b ∧ cuspFn b x ≤ 0}
  internalModelFace : ∀ b, ModelBoundaryFace (piece b)
  internalModelFace_eq : ∀ b, (internalModelFace b).1 = range fun t => product b (t, iccEnd true)
  externalModelFace : ∀ b, ModelBoundaryFace (piece b)
  externalModelFace_eq : ∀ b, (externalModelFace b).1 = range fun t => product b (t, iccEnd false)
  modelFace_cases : ∀ b (F : ModelBoundaryFace (piece b)),
    F = internalModelFace b ∨ F = externalModelFace b

def CuspCores.InternalModelFace {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}
    (C : CuspCores W E) : Type u :=
  Σ b : Fin n, {F : ModelBoundaryFace (C.piece b) // F = C.internalModelFace b}

abbrev NeighbourFace {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} (Z : ZeroDomains W)
    (C : CuspCores W E) : Type u :=
  (Σ i : Fin Z.count, ModelBoundaryFace (Z.piece i)) ⊕ C.InternalModelFace

def neighbourSet {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} {Z : ZeroDomains W}
    {C : CuspCores W E} : NeighbourFace Z C → Set W.Carrier
  | .inl F => (Z.piece F.1).map '' F.2.1
  | .inr F => (C.piece F.1).map '' F.2.1.1

def slimModelEnd {W : CompactCarrier.{u}} {P : PieceEmbedding W} :
    SlimModel P → Bool → Set P.Piece
  | .sphereInterval e, b => range fun z => e (z, iccEnd b)
  | .torusInterval e, b => range fun t => e (t, iccEnd b)
  | .overCircle .., _ => ∅

def slimModelIsInterval {W : CompactCarrier.{u}} {P : PieceEmbedding W} : SlimModel P → Prop
  | .sphereInterval _ => True
  | .torusInterval _ => True
  | .overCircle .. => False

inductive FaceShape
  | sphere
  | torus

def slimModelEndShape {W : CompactCarrier.{u}} {P : PieceEmbedding W} : SlimModel P → FaceShape
  | .sphereInterval _ => .sphere
  | .torusInterval _ => .torus
  | .overCircle .. => .sphere

def SlimEnd {W : CompactCarrier.{u}} {count : ℕ} {piece : Fin count → PieceEmbedding W}
    (model : ∀ j, SlimModel (piece j)) : Type :=
  {e : Fin count × Bool // slimModelIsInterval (model e.1)}

structure SlimPiecesV2 (W : CompactCarrier.{u}) {n : ℕ} {E : BoundaryTori W n}
    (Z : ZeroDomains W) (C : CuspCores W E) where
  count : ℕ
  piece : Fin count → PieceEmbedding W
  model : ∀ j, SlimModel (piece j)
  disjoint : Pairwise fun j j' => Disjoint (range (piece j).map) (range (piece j').map)
  endFace : ∀ e : SlimEnd model, ModelBoundaryFace (piece e.1.1)
  endFace_eq : ∀ e, (endFace e).1 = slimModelEnd (model e.1.1) e.1.2
  endFace_exhausted : ∀ j (F : ModelBoundaryFace (piece j)),
    ∃ (b : Bool) (h : slimModelIsInterval (model j)), endFace ⟨(j, b), h⟩ = F
  endKind : SlimEnd model → Option (NeighbourFace Z C)
  endFn : {e : SlimEnd model // endKind e = none} → W.Carrier → ℝ
  endNear : {e : SlimEnd model // endKind e = none} → TopologicalSpace.Opens W.Carrier
  endNear_interior : ∀ e, (endNear e : Set W.Carrier) ⊆ W.interior
  endFn_smooth : ∀ e, ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ (endFn e) (endNear e)
  endFn_regular : ∀ e, ∀ x ∈ endNear e, endFn e x = 0 →
    mfderiv W.model 𝓘(ℝ, ℝ) (endFn e) x ≠ 0
  endFn_level : ∀ e, (piece e.1.1.1).map '' slimModelEnd (model e.1.1.1) e.1.1.2 =
    {x | x ∈ endNear e ∧ endFn e x = 0}
  endFn_eq : ∀ e, range (piece e.1.1.1).map ∩ endNear e =
    {x | x ∈ endNear e ∧ endFn e x ≤ 0}

namespace SlimPiecesV2

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} {Z : ZeroDomains W}
  {C : CuspCores W E} (S : SlimPiecesV2 W Z C)

abbrev End : Type :=
  SlimEnd S.model

abbrev NewEnd : Type :=
  {e : S.End // S.endKind e = none}

def endSet (e : S.End) : Set W.Carrier :=
  (S.piece e.1.1).map '' slimModelEnd (S.model e.1.1) e.1.2

def endShape (e : S.End) : FaceShape :=
  slimModelEndShape (S.model e.1.1)

def union : Set W.Carrier :=
  ⋃ j, range (S.piece j).map

end SlimPiecesV2

def ActualSharedFace {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} {Z : ZeroDomains W}
    {C : CuspCores W E} (S : SlimPiecesV2 W Z C) : Type :=
  { e : S.End // (S.endKind e).isSome }

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
