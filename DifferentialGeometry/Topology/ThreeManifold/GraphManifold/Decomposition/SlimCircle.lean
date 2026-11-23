module

public import DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SingletonBase
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopModel
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration

def slimW : CompactCarrier.{0} := NoCuts.carrier sphereTwoTimesCircleLift

def slimPiece : PieceEmbedding slimW := wholePiece sphereTwoTimesCircleLift

def slimProduct : slimPiece.Piece ≃ₘ⟮𝓡∂ 3, (𝓡 2).prod (𝓡 1)⟯ SphereTwo × Circle :=
  ((wholeDiffeomorph sphereTwoTimesCircleLift).trans
    sphereTwoTimesCircleModelCopy.equiv.symm).trans
      ((Diffeomorph.refl (𝓡 2) SphereTwo ∞).prodCongr sphereOneDiffeomorphCircle)

def slimProjection : slimPiece.Piece → Circle := Prod.snd ∘ slimProduct

theorem slimProjection_smooth : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ slimProjection :=
  contMDiff_snd.comp slimProduct.contMDiff

theorem slimProjection_submersion (x : slimPiece.Piece) :
    Surjective (mfderiv (𝓡∂ 3) (𝓡 1) slimProjection x) := by
  change Surjective (mfderiv (𝓡∂ 3) (𝓡 1) (Prod.snd ∘ slimProduct) x)
  rw [mfderiv_comp x mdifferentiableAt_snd
    (slimProduct.contMDiff.mdifferentiableAt (by simp)), mfderiv_snd]
  intro v
  obtain ⟨u, hu⟩ := (slimProduct.mfderivToContinuousLinearEquiv (by simp) x).surjective (0, v)
  refine ⟨u, ?_⟩
  change (slimProduct.mfderivToContinuousLinearEquiv (by simp) x u).2 = v
  rw [hu]

def slimSphereDown : ClosureSphere.{0} ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo :=
  (uliftDiffeomorph (𝓡 2) SphereTwo).symm

def slimSphereSection : SphereTwo → SphereTwo × Circle := fun z => (z, 1)

theorem slimSphereSection_embedding :
    IsSmoothEmbedding (𝓡 2) ((𝓡 2).prod (𝓡 1)) ∞ slimSphereSection :=
  isSmoothEmbedding_prodMk_const (1 : Circle)

def slimSphereMap : ClosureSphere.{0} → slimPiece.Piece :=
  slimProduct.symm ∘ slimSphereSection ∘ slimSphereDown

theorem slimSphereMap_smooth : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ slimSphereMap :=
  slimProduct.symm.contMDiff.comp
    (slimSphereSection_embedding.contMDiff.comp slimSphereDown.contMDiff)

theorem slimSphereMap_derivative (z : ClosureSphere.{0}) :
    Injective (mfderiv (𝓡 2) (𝓡∂ 3) slimSphereMap z) := by
  rw [slimSphereMap, mfderiv_comp z
    (slimProduct.symm.contMDiff.mdifferentiableAt (by simp))
    ((slimSphereSection_embedding.contMDiff.comp slimSphereDown.contMDiff).mdifferentiableAt
      (by simp)), mfderiv_comp z (slimSphereSection_embedding.contMDiff.mdifferentiableAt
      (by simp)) (slimSphereDown.contMDiff.mdifferentiableAt (by simp))]
  intro v w hvw
  apply (slimSphereDown.mfderivToContinuousLinearEquiv (by simp) z).injective
  apply (slimSphereSection_embedding.isImmersion.isDiffImmersionAt (by simp)
    (slimSphereDown z)).mfderiv_injective
  apply (slimProduct.symm.mfderivToContinuousLinearEquiv (by simp)
    (slimSphereSection (slimSphereDown z))).injective
  exact hvw

theorem slimSphereMap_embedding : IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ slimSphereMap := by
  apply
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_injective_mfderiv_of_interior
    (by simp) slimSphereMap_smooth
    (slimProduct.symm.toHomeomorph.isEmbedding.comp
      (slimSphereSection_embedding.isEmbedding.comp slimSphereDown.toHomeomorph.isEmbedding))
    slimSphereMap_derivative
  intro z
  apply (𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint (slimSphereMap z) |>.mpr
  intro hb
  have hempty : (𝓡∂ 3).boundary slimPiece.Piece = ∅ :=
    wholePiece_boundary sphereTwoTimesCircleLift
  have hb' : slimSphereMap z ∈ (𝓡∂ 3).boundary slimPiece.Piece := hb
  rw [hempty] at hb'
  exact hb'.elim

theorem slimSphereMap_range : range slimSphereMap = slimProjection ⁻¹' {1} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    change (slimProduct (slimProduct.symm (slimSphereDown z, 1))).2 = 1
    rw [slimProduct.apply_symm_apply]
  · intro hx
    have hx' : (slimProduct x).2 = 1 := hx
    refine ⟨slimSphereDown.symm (slimProduct x).1, ?_⟩
    change slimProduct.symm (slimSphereDown (slimSphereDown.symm (slimProduct x).1), 1) = x
    rw [slimSphereDown.apply_symm_apply, ← hx']
    exact slimProduct.symm_apply_apply x

def slimFibre : SlimFibre slimPiece slimProjection :=
  .sphere slimSphereMap slimSphereMap_embedding slimSphereMap_range

def slimModel : SlimModel slimPiece :=
  .overCircle slimProjection slimProjection_smooth slimProjection_submersion slimFibre
    (wholePiece_boundary sphereTwoTimesCircleLift)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration

end

section SlimPieceExit

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}

structure ArcEnds (Z : ZeroDomains W) (C : CuspCores W E) (pieceSet : Set W.Carrier)
    (slice : Bool → Set W.Carrier) where
  kind : Bool → Option (NeighbourFace Z C)
  fn : Bool → W.Carrier → ℝ
  near : Bool → TopologicalSpace.Opens W.Carrier
  shared_eq : ∀ b F, kind b = some F → slice b = neighbourSet F
  near_interior : ∀ b, kind b = none → (near b : Set W.Carrier) ⊆ W.interior
  fn_smooth : ∀ b, kind b = none → ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ (fn b) (near b)
  fn_regular : ∀ b, kind b = none → ∀ x ∈ near b, fn b x = 0 →
    mfderiv W.model 𝓘(ℝ, ℝ) (fn b) x ≠ 0
  fn_level : ∀ b, kind b = none → slice b = {x | x ∈ near b ∧ fn b x = 0}
  fn_eq : ∀ b, kind b = none → pieceSet ∩ near b = {x | x ∈ near b ∧ fn b x ≤ 0}

structure SphereArcExit (Z : ZeroDomains W) (C : CuspCores W E) where
  F : ClosureSphere.{0} × Icc (0 : ℝ) 1 → W.Carrier
  smooth : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) W.model ∞ F
  injective : Injective F
  fullRank : ∀ z, Injective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) W.model F z)
  ends : ArcEnds Z C (range F) fun b => range fun z => F (z, iccEnd b)

structure TorusArcExit (Z : ZeroDomains W) (C : CuspCores W E) where
  F : Torus × Icc (0 : ℝ) 1 → W.Carrier
  smooth : ContMDiff (torusModel.prod (𝓡∂ 1)) W.model ∞ F
  injective : Injective F
  fullRank : ∀ z, Injective (mfderiv (torusModel.prod (𝓡∂ 1)) W.model F z)
  ends : ArcEnds Z C (range F) fun b => range fun z => F (z, iccEnd b)

theorem sphereArc_bijective74 {Z : ZeroDomains W} {C : CuspCores W E} (a : SphereArcExit Z C)
    (z : ClosureSphere.{0} × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) W.model a.F z) :=
  ⟨a.fullRank z, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
    simp)).mp (a.fullRank z)⟩

theorem torusArc_bijective74 {Z : ZeroDomains W} {C : CuspCores W E} (a : TorusArcExit Z C)
    (z : Torus × Icc (0 : ℝ) 1) :
    Bijective (mfderiv (torusModel.prod (𝓡∂ 1)) W.model a.F z) :=
  ⟨a.fullRank z, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    change Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
      EuclideanSpace ℝ (Fin 1)) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
    simp)).mp (a.fullRank z)⟩

def SphereArcExit.piece {Z : ZeroDomains W} {C : CuspCores W E} (a : SphereArcExit Z C) :
    PieceEmbedding W :=
  sphereIntervalPiece a.F a.smooth (sphereArc_bijective74 a) a.injective

def TorusArcExit.piece {Z : ZeroDomains W} {C : CuspCores W E} (a : TorusArcExit Z C) :
    PieceEmbedding W :=
  torusIntervalPiece a.F a.smooth (torusArc_bijective74 a) a.injective

inductive SlimPieceExit (Z : ZeroDomains W) (C : CuspCores W E) : Type
  | sphereArc (a : SphereArcExit Z C)
  | torusArc (a : TorusArcExit Z C)
  | sphereLoop (l : SphereLoopExit W)
  | torusLoop (l : TorusLoopExit W)

namespace SlimPieceExit

variable {Z : ZeroDomains W} {C : CuspCores W E}

def piece : SlimPieceExit Z C → PieceEmbedding W
  | .sphereArc a => a.piece
  | .torusArc a => a.piece
  | .sphereLoop l => sphereLoopPiece l
  | .torusLoop l => torusLoopPiece l

def model : (x : SlimPieceExit Z C) → SlimModel x.piece
  | .sphereArc a => SlimModel.sphereInterval (sphereIntervalPieceDiffeo a.F a.smooth
      (sphereArc_bijective74 a) a.injective)
  | .torusArc a => SlimModel.torusInterval (torusIntervalPieceDiffeo a.F a.smooth
      (torusArc_bijective74 a) a.injective)
  | .sphereLoop l => sphereLoopModel l
  | .torusLoop l => torusLoopModel l

def endFace : (x : SlimPieceExit Z C) → Bool → slimModelIsInterval x.model →
    ModelBoundaryFace x.piece
  | .sphereArc a, b, _ => sphereIntervalFace a.F a.smooth (sphereArc_bijective74 a) a.injective b
  | .torusArc a, b, _ => torusIntervalFace a.F a.smooth (torusArc_bijective74 a) a.injective b
  | .sphereLoop _, _, h => h.elim
  | .torusLoop _, _, h => h.elim

theorem endFace_val : ∀ (x : SlimPieceExit Z C) (b : Bool) (h : slimModelIsInterval x.model),
    (x.endFace b h).1 = slimModelEnd x.model b
  | .sphereArc _, _, _ => rfl
  | .torusArc _, _, _ => rfl
  | .sphereLoop _, _, h => h.elim
  | .torusLoop _, _, h => h.elim

theorem endFace_exhausted : ∀ (x : SlimPieceExit Z C) (Fc : ModelBoundaryFace x.piece),
    ∃ (b : Bool) (h : slimModelIsInterval x.model), x.endFace b h = Fc
  | .sphereArc a, Fc => by
      obtain ⟨b, hb⟩ := sphereIntervalFace_exhausted a.F a.smooth (sphereArc_bijective74 a)
        a.injective Fc
      exact ⟨b, trivial, hb⟩
  | .torusArc a, Fc => by
      obtain ⟨b, hb⟩ := torusIntervalFace_exhausted a.F a.smooth (torusArc_bijective74 a)
        a.injective Fc
      exact ⟨b, trivial, hb⟩
  | .sphereLoop l, Fc => by
      obtain ⟨-, y, hy, -⟩ := Fc
      have := clopenPiece_boundary_empty l.region.isClopen l.region.interior l.basePoint_mem
      rw [eq_empty_iff_forall_notMem] at this
      exact (this y hy).elim
  | .torusLoop l, Fc => by
      obtain ⟨-, y, hy, -⟩ := Fc
      have := clopenPiece_boundary_empty l.region.isClopen l.region.interior l.basePoint_mem
      rw [eq_empty_iff_forall_notMem] at this
      exact (this y hy).elim

def endKind : (x : SlimPieceExit Z C) → Bool → slimModelIsInterval x.model →
    Option (NeighbourFace Z C)
  | .sphereArc a, b, _ => a.ends.kind b
  | .torusArc a, b, _ => a.ends.kind b
  | .sphereLoop _, _, h => h.elim
  | .torusLoop _, _, h => h.elim

def endFn : (x : SlimPieceExit Z C) → Bool → slimModelIsInterval x.model → W.Carrier → ℝ
  | .sphereArc a, b, _ => a.ends.fn b
  | .torusArc a, b, _ => a.ends.fn b
  | .sphereLoop _, _, h => h.elim
  | .torusLoop _, _, h => h.elim

def endNear : (x : SlimPieceExit Z C) → Bool → slimModelIsInterval x.model →
    TopologicalSpace.Opens W.Carrier
  | .sphereArc a, b, _ => a.ends.near b
  | .torusArc a, b, _ => a.ends.near b
  | .sphereLoop _, _, h => h.elim
  | .torusLoop _, _, h => h.elim

def slice : SlimPieceExit Z C → Bool → Set W.Carrier
  | .sphereArc a, b => range fun z => a.F (z, iccEnd b)
  | .torusArc a, b => range fun z => a.F (z, iccEnd b)
  | .sphereLoop _, _ => ∅
  | .torusLoop _, _ => ∅

theorem image_end_eq : ∀ (x : SlimPieceExit Z C) (b : Bool) (_ : slimModelIsInterval x.model),
    x.piece.map '' slimModelEnd x.model b = x.slice b
  | .sphereArc a, b, _ =>
      image_sphereInterval_end a.F a.smooth (sphereArc_bijective74 a) a.injective b
  | .torusArc a, b, _ =>
      image_torusInterval_end a.F a.smooth (torusArc_bijective74 a) a.injective b
  | .sphereLoop _, _, h => h.elim
  | .torusLoop _, _, h => h.elim

theorem slice_eq_of_kind_some : ∀ (x : SlimPieceExit Z C) (b : Bool)
    (h : slimModelIsInterval x.model) (F : NeighbourFace Z C),
    x.endKind b h = some F → x.slice b = neighbourSet F
  | .sphereArc a, b, _, F, hk => a.ends.shared_eq b F hk
  | .torusArc a, b, _, F, hk => a.ends.shared_eq b F hk
  | .sphereLoop _, _, h, _, _ => h.elim
  | .torusLoop _, _, h, _, _ => h.elim

theorem endNear_interior : ∀ (x : SlimPieceExit Z C) (b : Bool)
    (h : slimModelIsInterval x.model), x.endKind b h = none →
    (x.endNear b h : Set W.Carrier) ⊆ W.interior
  | .sphereArc a, b, _, hk => a.ends.near_interior b hk
  | .torusArc a, b, _, hk => a.ends.near_interior b hk
  | .sphereLoop _, _, h, _ => h.elim
  | .torusLoop _, _, h, _ => h.elim

theorem endFn_smooth : ∀ (x : SlimPieceExit Z C) (b : Bool)
    (h : slimModelIsInterval x.model), x.endKind b h = none →
    ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ (x.endFn b h) (x.endNear b h)
  | .sphereArc a, b, _, hk => a.ends.fn_smooth b hk
  | .torusArc a, b, _, hk => a.ends.fn_smooth b hk
  | .sphereLoop _, _, h, _ => h.elim
  | .torusLoop _, _, h, _ => h.elim

theorem endFn_regular : ∀ (x : SlimPieceExit Z C) (b : Bool)
    (h : slimModelIsInterval x.model), x.endKind b h = none →
    ∀ y ∈ x.endNear b h, x.endFn b h y = 0 →
      mfderiv W.model 𝓘(ℝ, ℝ) (x.endFn b h) y ≠ 0
  | .sphereArc a, b, _, hk => a.ends.fn_regular b hk
  | .torusArc a, b, _, hk => a.ends.fn_regular b hk
  | .sphereLoop _, _, h, _ => h.elim
  | .torusLoop _, _, h, _ => h.elim

theorem endFn_level : ∀ (x : SlimPieceExit Z C) (b : Bool)
    (h : slimModelIsInterval x.model), x.endKind b h = none →
    x.slice b = {y | y ∈ x.endNear b h ∧ x.endFn b h y = 0}
  | .sphereArc a, b, _, hk => a.ends.fn_level b hk
  | .torusArc a, b, _, hk => a.ends.fn_level b hk
  | .sphereLoop _, _, h, _ => h.elim
  | .torusLoop _, _, h, _ => h.elim

theorem endFn_eq : ∀ (x : SlimPieceExit Z C) (b : Bool)
    (h : slimModelIsInterval x.model), x.endKind b h = none →
    range x.piece.map ∩ x.endNear b h = {y | y ∈ x.endNear b h ∧ x.endFn b h y ≤ 0}
  | .sphereArc a, b, _, hk => a.ends.fn_eq b hk
  | .torusArc a, b, _, hk => a.ends.fn_eq b hk
  | .sphereLoop _, _, h, _ => h.elim
  | .torusLoop _, _, h, _ => h.elim

end SlimPieceExit

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end

end SlimPieceExit
