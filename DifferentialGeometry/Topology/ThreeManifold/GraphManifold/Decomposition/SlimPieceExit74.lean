import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopModel74

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}

structure ArcEnds74 (Z : ZeroDomains W) (C : CuspCores W E) (pieceSet : Set W.Carrier)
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

structure SphereArcExit74 (Z : ZeroDomains W) (C : CuspCores W E) where
  F : ClosureSphere.{0} × Icc (0 : ℝ) 1 → W.Carrier
  smooth : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) W.model ∞ F
  injective : Injective F
  fullRank : ∀ z, Injective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) W.model F z)
  ends : ArcEnds74 Z C (range F) fun b => range fun z => F (z, iccEnd b)

structure TorusArcExit74 (Z : ZeroDomains W) (C : CuspCores W E) where
  F : Torus × Icc (0 : ℝ) 1 → W.Carrier
  smooth : ContMDiff (torusModel.prod (𝓡∂ 1)) W.model ∞ F
  injective : Injective F
  fullRank : ∀ z, Injective (mfderiv (torusModel.prod (𝓡∂ 1)) W.model F z)
  ends : ArcEnds74 Z C (range F) fun b => range fun z => F (z, iccEnd b)

theorem sphereArc_bijective74 {Z : ZeroDomains W} {C : CuspCores W E} (a : SphereArcExit74 Z C)
    (z : ClosureSphere.{0} × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) W.model a.F z) :=
  ⟨a.fullRank z, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
    simp)).mp (a.fullRank z)⟩

theorem torusArc_bijective74 {Z : ZeroDomains W} {C : CuspCores W E} (a : TorusArcExit74 Z C)
    (z : Torus × Icc (0 : ℝ) 1) :
    Bijective (mfderiv (torusModel.prod (𝓡∂ 1)) W.model a.F z) :=
  ⟨a.fullRank z, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    change Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
      EuclideanSpace ℝ (Fin 1)) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
    simp)).mp (a.fullRank z)⟩

def SphereArcExit74.piece {Z : ZeroDomains W} {C : CuspCores W E} (a : SphereArcExit74 Z C) :
    PieceEmbedding W :=
  sphereIntervalPiece a.F a.smooth (sphereArc_bijective74 a) a.injective

def TorusArcExit74.piece {Z : ZeroDomains W} {C : CuspCores W E} (a : TorusArcExit74 Z C) :
    PieceEmbedding W :=
  torusIntervalPiece a.F a.smooth (torusArc_bijective74 a) a.injective

inductive SlimPieceExit74 (Z : ZeroDomains W) (C : CuspCores W E) : Type
  | sphereArc (a : SphereArcExit74 Z C)
  | torusArc (a : TorusArcExit74 Z C)
  | sphereLoop (l : SphereLoopExit74 W)
  | torusLoop (l : TorusLoopExit74 W)

namespace SlimPieceExit74

variable {Z : ZeroDomains W} {C : CuspCores W E}

def piece : SlimPieceExit74 Z C → PieceEmbedding W
  | .sphereArc a => a.piece
  | .torusArc a => a.piece
  | .sphereLoop l => sphereLoopPiece74 l
  | .torusLoop l => torusLoopPiece74 l

def model : (x : SlimPieceExit74 Z C) → SlimModel x.piece
  | .sphereArc a => SlimModel.sphereInterval (sphereIntervalPieceDiffeo a.F a.smooth
      (sphereArc_bijective74 a) a.injective)
  | .torusArc a => SlimModel.torusInterval (torusIntervalPieceDiffeo a.F a.smooth
      (torusArc_bijective74 a) a.injective)
  | .sphereLoop l => sphereLoopModel74 l
  | .torusLoop l => torusLoopModel74 l

def endFace : (x : SlimPieceExit74 Z C) → Bool → slimModelIsInterval x.model →
    ModelBoundaryFace x.piece
  | .sphereArc a, b, _ => sphereIntervalFace74 a.F a.smooth (sphereArc_bijective74 a) a.injective b
  | .torusArc a, b, _ => torusIntervalFace74 a.F a.smooth (torusArc_bijective74 a) a.injective b
  | .sphereLoop _, _, h => h.elim
  | .torusLoop _, _, h => h.elim

theorem endFace_val : ∀ (x : SlimPieceExit74 Z C) (b : Bool) (h : slimModelIsInterval x.model),
    (x.endFace b h).1 = slimModelEnd x.model b
  | .sphereArc _, _, _ => rfl
  | .torusArc _, _, _ => rfl
  | .sphereLoop _, _, h => h.elim
  | .torusLoop _, _, h => h.elim

theorem endFace_exhausted : ∀ (x : SlimPieceExit74 Z C) (Fc : ModelBoundaryFace x.piece),
    ∃ (b : Bool) (h : slimModelIsInterval x.model), x.endFace b h = Fc
  | .sphereArc a, Fc => by
      obtain ⟨b, hb⟩ := sphereIntervalFace74_exhausted a.F a.smooth (sphereArc_bijective74 a)
        a.injective Fc
      exact ⟨b, trivial, hb⟩
  | .torusArc a, Fc => by
      obtain ⟨b, hb⟩ := torusIntervalFace74_exhausted a.F a.smooth (torusArc_bijective74 a)
        a.injective Fc
      exact ⟨b, trivial, hb⟩
  | .sphereLoop l, Fc => by
      obtain ⟨-, y, hy, -⟩ := Fc
      have := clopenPiece74_boundary_empty l.region.isClopen l.region.interior l.basePoint_mem
      rw [eq_empty_iff_forall_notMem] at this
      exact (this y hy).elim
  | .torusLoop l, Fc => by
      obtain ⟨-, y, hy, -⟩ := Fc
      have := clopenPiece74_boundary_empty l.region.isClopen l.region.interior l.basePoint_mem
      rw [eq_empty_iff_forall_notMem] at this
      exact (this y hy).elim

def endKind : (x : SlimPieceExit74 Z C) → Bool → slimModelIsInterval x.model →
    Option (NeighbourFace Z C)
  | .sphereArc a, b, _ => a.ends.kind b
  | .torusArc a, b, _ => a.ends.kind b
  | .sphereLoop _, _, h => h.elim
  | .torusLoop _, _, h => h.elim

def endFn : (x : SlimPieceExit74 Z C) → Bool → slimModelIsInterval x.model → W.Carrier → ℝ
  | .sphereArc a, b, _ => a.ends.fn b
  | .torusArc a, b, _ => a.ends.fn b
  | .sphereLoop _, _, h => h.elim
  | .torusLoop _, _, h => h.elim

def endNear : (x : SlimPieceExit74 Z C) → Bool → slimModelIsInterval x.model →
    TopologicalSpace.Opens W.Carrier
  | .sphereArc a, b, _ => a.ends.near b
  | .torusArc a, b, _ => a.ends.near b
  | .sphereLoop _, _, h => h.elim
  | .torusLoop _, _, h => h.elim

def slice : SlimPieceExit74 Z C → Bool → Set W.Carrier
  | .sphereArc a, b => range fun z => a.F (z, iccEnd b)
  | .torusArc a, b => range fun z => a.F (z, iccEnd b)
  | .sphereLoop _, _ => ∅
  | .torusLoop _, _ => ∅

theorem image_end_eq : ∀ (x : SlimPieceExit74 Z C) (b : Bool) (_ : slimModelIsInterval x.model),
    x.piece.map '' slimModelEnd x.model b = x.slice b
  | .sphereArc a, b, _ =>
      image_sphereInterval_end74 a.F a.smooth (sphereArc_bijective74 a) a.injective b
  | .torusArc a, b, _ =>
      image_torusInterval_end74 a.F a.smooth (torusArc_bijective74 a) a.injective b
  | .sphereLoop _, _, h => h.elim
  | .torusLoop _, _, h => h.elim

theorem slice_eq_of_kind_some : ∀ (x : SlimPieceExit74 Z C) (b : Bool)
    (h : slimModelIsInterval x.model) (F : NeighbourFace Z C),
    x.endKind b h = some F → x.slice b = neighbourSet F
  | .sphereArc a, b, _, F, hk => a.ends.shared_eq b F hk
  | .torusArc a, b, _, F, hk => a.ends.shared_eq b F hk
  | .sphereLoop _, _, h, _, _ => h.elim
  | .torusLoop _, _, h, _, _ => h.elim

theorem endNear_interior : ∀ (x : SlimPieceExit74 Z C) (b : Bool)
    (h : slimModelIsInterval x.model), x.endKind b h = none →
    (x.endNear b h : Set W.Carrier) ⊆ W.interior
  | .sphereArc a, b, _, hk => a.ends.near_interior b hk
  | .torusArc a, b, _, hk => a.ends.near_interior b hk
  | .sphereLoop _, _, h, _ => h.elim
  | .torusLoop _, _, h, _ => h.elim

theorem endFn_smooth : ∀ (x : SlimPieceExit74 Z C) (b : Bool)
    (h : slimModelIsInterval x.model), x.endKind b h = none →
    ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ (x.endFn b h) (x.endNear b h)
  | .sphereArc a, b, _, hk => a.ends.fn_smooth b hk
  | .torusArc a, b, _, hk => a.ends.fn_smooth b hk
  | .sphereLoop _, _, h, _ => h.elim
  | .torusLoop _, _, h, _ => h.elim

theorem endFn_regular : ∀ (x : SlimPieceExit74 Z C) (b : Bool)
    (h : slimModelIsInterval x.model), x.endKind b h = none →
    ∀ y ∈ x.endNear b h, x.endFn b h y = 0 →
      mfderiv W.model 𝓘(ℝ, ℝ) (x.endFn b h) y ≠ 0
  | .sphereArc a, b, _, hk => a.ends.fn_regular b hk
  | .torusArc a, b, _, hk => a.ends.fn_regular b hk
  | .sphereLoop _, _, h, _ => h.elim
  | .torusLoop _, _, h, _ => h.elim

theorem endFn_level : ∀ (x : SlimPieceExit74 Z C) (b : Bool)
    (h : slimModelIsInterval x.model), x.endKind b h = none →
    x.slice b = {y | y ∈ x.endNear b h ∧ x.endFn b h y = 0}
  | .sphereArc a, b, _, hk => a.ends.fn_level b hk
  | .torusArc a, b, _, hk => a.ends.fn_level b hk
  | .sphereLoop _, _, h, _ => h.elim
  | .torusLoop _, _, h, _ => h.elim

theorem endFn_eq : ∀ (x : SlimPieceExit74 Z C) (b : Bool)
    (h : slimModelIsInterval x.model), x.endKind b h = none →
    range x.piece.map ∩ x.endNear b h = {y | y ∈ x.endNear b h ∧ x.endFn b h y ≤ 0}
  | .sphereArc a, b, _, hk => a.ends.fn_eq b hk
  | .torusArc a, b, _, hk => a.ends.fn_eq b hk
  | .sphereLoop _, _, h, _ => h.elim
  | .torusLoop _, _, h, _ => h.elim

end SlimPieceExit74

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
