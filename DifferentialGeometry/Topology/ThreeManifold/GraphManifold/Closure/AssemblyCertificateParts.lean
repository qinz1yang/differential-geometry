import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyPieces
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblySeams
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SolidTorus
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusRefibration
import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardDiscardedModels
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Defs
import DifferentialGeometry.Topology.Handle.Manifold
import DifferentialGeometry.Topology.Manifold.CornerRounding.RoundedMin

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance ballCharts_ASMCERT : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballSmooth_ASMCERT : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

local instance diskCharts_ASMCERT : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmooth_ASMCERT : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

def iccEnd (b : Bool) : Icc (0 : ℝ) 1 :=
  if b then ⟨1, zero_le_one, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩

def diskRim : Set (ClosedCell 2) := {x | (𝓡∂ 2).IsBoundaryPoint x}

def rimBox (r : ℝ) : Set (ℝ × ℝ) := {v | |v.1| < r ∧ |v.2| < r}

def rimRoundingWidth : ℝ := 1 / 4

def standardRimRounding (v : ℝ × ℝ) : ℝ :=
  DifferentialGeometry.Topology.Manifold.CornerRounding.roundedMin rimRoundingWidth v.1 v.2

inductive ZeroModel {W : CompactCarrier.{u}} (P : PieceEmbedding W) : Type u
  | ball (e : P.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3)
  | solidTorus
      (e : solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, 𝓡∂ 3⟯ P.Piece)
  | twistedIBundle
      (e : mobiusBundleCarrier.{u}.Carrier ≃ₘ⟮mobiusBundleCarrier.{u}.model, 𝓡∂ 3⟯ P.Piece)
  | puncturedRP3
      (c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
      (f : P.Piece → projectiveThreeSpaceLift.{u}.Carrier)
      (hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f)
      (hrange : range f = {x | x ∉ c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1})

structure ClosedZeroPiece (W : CompactCarrier.{u}) where
  piece : PieceEmbedding W
  boundary_empty : (𝓡∂ 3).boundary piece.Piece = ∅
  Q : ConnectedClosedOrientedManifold.{u} 3
  metric : SmoothRiemannianMetric (𝓡 3) Q.Carrier
  nonneg : DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow metric 0
  ident : piece.Piece ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯ Q.Carrier

inductive SlimFibre {W : CompactCarrier.{u}} (P : PieceEmbedding W) (p : P.Piece → Circle) :
    Type u
  | sphere (f : ClosureSphere.{u} → P.Piece) (hf : IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ f)
      (hr : range f = p ⁻¹' {1})
  | torus (f : Torus → P.Piece) (hf : IsSmoothEmbedding torusModel (𝓡∂ 3) ∞ f)
      (hr : range f = p ⁻¹' {1})

inductive SlimModel {W : CompactCarrier.{u}} (P : PieceEmbedding W) : Type u
  | sphereInterval
      (e : (ClosureSphere.{u} × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ 3⟯ P.Piece)
  | torusInterval (e : (Torus × Icc (0 : ℝ) 1) ≃ₘ⟮torusModel.prod (𝓡∂ 1), 𝓡∂ 3⟯ P.Piece)
  | overCircle (p : P.Piece → Circle) (hp : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ p)
      (hsub : ∀ q, Surjective (mfderiv (𝓡∂ 3) (𝓡 1) p q)) (fibre : SlimFibre P p)
      (hclosed : (𝓡∂ 3).boundary P.Piece = ∅)

inductive Vertex (W : CompactCarrier.{u}) : Type (u + 1)
  | zero (P : PieceEmbedding W) (m : ZeroModel P)
  | closedZero (C : ClosedZeroPiece W)
  | slim (P : PieceEmbedding W) (m : SlimModel P)
  | cuspCore (P : PieceEmbedding W)
      (e : (Torus × Icc (0 : ℝ) 1) ≃ₘ⟮torusModel.prod (𝓡∂ 1), 𝓡∂ 3⟯ P.Piece)

def Vertex.image {W : CompactCarrier.{u}} : Vertex W → Set W.Carrier
  | .zero P _ => range P.map
  | .closedZero C => range C.piece.map
  | .slim P _ => range P.map
  | .cuspCore P _ => range P.map

def Vertex.piece {W : CompactCarrier.{u}} : Vertex W → PieceEmbedding W
  | .zero P _ => P
  | .closedZero C => C.piece
  | .slim P _ => P
  | .cuspCore P _ => P

def Vertex.boundaryImage {W : CompactCarrier.{u}} (v : Vertex W) : Set W.Carrier :=
  v.piece.map '' (𝓡∂ 3).boundary v.piece.Piece

structure EdgeHandle (W : CompactCarrier.{u}) where
  map : ClosedCell 2 × Icc (0 : ℝ) 1 → W.Carrier
  smooth : ContMDiff ((𝓡∂ 2).prod (𝓡∂ 1)) W.model ∞ map
  mfderiv_bijective : ∀ p, Bijective (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) W.model map p)
  injective : Injective map
  interior : range map ⊆ W.interior

def EdgeHandle.endDisk {W : CompactCarrier.{u}} (H : EdgeHandle W) (b : Bool) : Set W.Carrier :=
  range fun x : ClosedCell 2 => H.map (x, iccEnd b)

def EdgeHandle.vertical {W : CompactCarrier.{u}} (H : EdgeHandle W) : Set W.Carrier :=
  H.map '' (diskRim ×ˢ univ)

structure EdgeCirclePiece (W : CompactCarrier.{u}) where
  piece : PieceEmbedding W
  proj : piece.Piece → Circle
  proj_smooth : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ proj
  proj_submersion : ∀ q, Surjective (mfderiv (𝓡∂ 3) (𝓡 1) proj q)
  boundary_submersion : ∀ q, (𝓡∂ 3).IsBoundaryPoint q → ∃ γ : ℝ → piece.Piece,
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ γ ∧ γ 0 = q ∧ (∀ t, (𝓡∂ 3).IsBoundaryPoint (γ t)) ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (proj ∘ γ) 0 ≠ 0
  fibre : ClosedCell 2 → piece.Piece
  fibre_embedding : IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ 3) ∞ fibre
  fibre_range : range fibre = proj ⁻¹' {1}
  interior : range piece.map ⊆ W.interior

structure CircleRegion (W : CompactCarrier.{u}) where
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
  mem_neighborhood : ∀ b, b ∈ neighborhood b
  trivialization : (b : Base) →
    (TopologicalSpace.Opens.comap proj (neighborhood b))
      ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ ((neighborhood b) × Circle)
  projection_trivialization : ∀ b x, ((trivialization b x).1).val = proj x.val
  definingCount : ℕ
  defining : Fin definingCount → Base → ℝ
  defining_smooth : ∀ l, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (defining l)
  defining_regular : ∀ l b, defining l b = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (defining l) b ≠ 0
  depth_le_two : ∀ b, (Finset.univ.filter fun l => defining l b = 0).card ≤ 2
  defining_independent : ∀ b l l', l ≠ l' → defining l b = 0 → defining l' b = 0 →
    Surjective fun w : TangentSpace (𝓡 2) b =>
      (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (defining l) b w, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (defining l') b w)
  cornerBase : Set Base
  cornerBase_eq : cornerBase = {b | ∀ l, defining l b ≤ 0}
  cornerBase_compact : IsCompact cornerBase
  cornerCount : ℕ
  cornerChart : Fin cornerCount → PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ℝ × ℝ) Base ∞
  cornerChart_source : ∀ k, (cornerChart k).source = rimBox 2
  cornerChart_disjoint : Pairwise fun k k' =>
    Disjoint (cornerChart k).target (cornerChart k').target
  cornerFirst : Fin cornerCount → Fin definingCount
  cornerSecond : Fin cornerCount → Fin definingCount
  corner_ne : ∀ k, cornerFirst k ≠ cornerSecond k
  cornerScale : Fin cornerCount → ℝ
  cornerScale_pos : ∀ k, 0 < cornerScale k
  chart_first : ∀ k v, v ∈ rimBox 2 →
    defining (cornerFirst k) (cornerChart k v) = -(cornerScale k * v.1)
  chart_second : ∀ k v, v ∈ rimBox 2 →
    defining (cornerSecond k) (cornerChart k v) = -(cornerScale k * v.2)
  chart_other : ∀ k l v, l ≠ cornerFirst k → l ≠ cornerSecond k → v ∈ rimBox 2 →
    defining l (cornerChart k v) < 0
  corner_center : ∀ b l l', l ≠ l' → defining l b = 0 → defining l' b = 0 →
    ∃ k, b = cornerChart k (0, 0)
  rounding : Base → ℝ
  rounding_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ rounding
  rounding_regular : ∀ b, rounding b = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) rounding b ≠ 0
  rounding_chart : ∀ k v, v ∈ rimBox 2 →
    rounding (cornerChart k v) = -(cornerScale k * standardRimRounding v)
  rounding_agree : {b | rounding b ≤ 0} \ (⋃ k, cornerChart k '' rimBox 1) =
    cornerBase \ ⋃ k, cornerChart k '' rimBox 1
  rounded_compact : IsCompact {b | rounding b ≤ 0}

attribute [instance] CircleRegion.baseTop CircleRegion.baseCharts CircleRegion.baseSmooth
  CircleRegion.baseT2

def CircleRegion.region {W : CompactCarrier.{u}} (R : CircleRegion W) : Set W.Carrier :=
  Subtype.val '' (R.proj ⁻¹' R.cornerBase)

def CircleRegion.rounded {W : CompactCarrier.{u}} (R : CircleRegion W) : Set W.Carrier :=
  Subtype.val '' (R.proj ⁻¹' {b | R.rounding b ≤ 0})

def CircleRegion.rectangle {W : CompactCarrier.{u}} (R : CircleRegion W) (k : Fin R.cornerCount) :
    Set R.Base :=
  R.cornerChart k '' rimBox 1

def CircleRegion.roundingSupport {W : CompactCarrier.{u}} (R : CircleRegion W)
    (k : Fin R.cornerCount) : Set W.Carrier :=
  Subtype.val '' (R.proj ⁻¹' (R.cornerChart k).target)

inductive FaceKind (n torusSeams sphereSeams : ℕ) : Type
  | external (i : Fin n)
  | torusSeam (c : Fin torusSeams) (b : Bool)
  | sphereSeam (c : Fin sphereSeams) (b : Bool)
  | partitioned

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
