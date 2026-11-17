module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NecksFlip
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.OrientationSign
public import DifferentialGeometry.External.CanonicalTopology.LinearAlgebra.Orientation
public import DifferentialGeometry.Topology.Manifold.OrientationMap
public import DifferentialGeometry.Topology.Manifold.OrientationDifferentials
public import DifferentialGeometry.Analysis.LinearAlgebra.Orientation
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Etale.Weakly
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.TotallySplit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section Linear

variable {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
  [AddCommGroup V₃] [Module ℝ V₃]

end Linear

section Generic

variable {E F V H K X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold J ∞ Y]

theorem orientationMap_mfderiv_iff_of_isPreconnected
    {Φ : PartialDiffeomorph 𝓘(ℝ, V) J V Y ∞} {n : ℕ} {oY : ManifoldOrientation J Y n}
    {oV : Orientation ℝ V (Fin n)} {s : Set V} (hs : IsPreconnected s)
    {hsource : s ⊆ Φ.source} {x y : V} (hx : x ∈ s) (hy : y ∈ s) :
    Orientation.map (Fin n) ((Φ.isLocalDiffeomorphAt 𝓘(ℝ, V) J ∞
        (hsource hx)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv oV =
        oY.orientation (Φ x) ↔
      Orientation.map (Fin n) ((Φ.isLocalDiffeomorphAt 𝓘(ℝ, V) J ∞
        (hsource hy)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv oV =
        oY.orientation (Φ y) := by
  have hd := oY.dimension_eq
  subst hd
  have hVF : Module.finrank ℝ F = Module.finrank ℝ V :=
    ((Φ.isLocalDiffeomorphAt 𝓘(ℝ, V) J ∞ (hsource hx)).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv.finrank_eq.symm
  have key : ∀ D : V ≃ₗ[ℝ] F, tangentOrientationEquiv D
      (Orientation.reindex ℝ V (finCongr hVF) oV) = Orientation.map _ D oV := by
    intro D
    change Orientation.reindex ℝ F (finCongr D.finrank_eq)
      (Orientation.map _ D (Orientation.reindex ℝ V (finCongr hVF) oV)) = _
    rw [orientation_map_reindex_comm]
    have hfin : finCongr D.finrank_eq = (finCongr hVF).symm := by
      rw [← finCongr_symm]
    rw [hfin, ← Orientation.reindex_symm]
    exact Equiv.apply_symm_apply (Orientation.reindex ℝ F (finCongr hVF)).symm _
  have h := PartialDiffeomorph.tangentOrientationEquiv_eq_iff_of_isPreconnected Φ
    (euclideanSmoothOrientation V (Orientation.reindex ℝ V (finCongr hVF) oV))
    (smoothOrientationOfManifoldOrientation J oY) hs hsource hx hy
  rw [euclideanSmoothOrientation_apply, euclideanSmoothOrientation_apply] at h
  have hx' := key ((Φ.isLocalDiffeomorphAt 𝓘(ℝ, V) J ∞
    (hsource hx)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  have hy' := key ((Φ.isLocalDiffeomorphAt 𝓘(ℝ, V) J ∞
    (hsource hy)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  constructor
  · intro h1
    exact hy'.symm.trans (h.mp (hx'.trans h1))
  · intro h1
    exact hx'.symm.trans (h.mpr (hy'.trans h1))

end Generic

theorem neckPreservesAt_iff_of_isPreconnected {W : CompactCarrier.{u}}
    {N : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model
      (EuclideanSpace ℝ (Fin 2) × ℝ) W.Carrier ∞} {s : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hs : IsPreconnected s) (hsource : s ⊆ N.source) {q q' : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hq : q ∈ s) (hq' : q' ∈ s) : NeckPreservesAt N q ↔ NeckPreservesAt N q' := by
  rw [neckPreservesAt_iff (hsource hq), neckPreservesAt_iff (hsource hq')]
  exact orientationMap_mfderiv_iff_of_isPreconnected (Φ := N) (oY := W.orientation)
    (oV := neckSpaceOrientation) (hsource := hsource) hs hq hq'

theorem iff_iff_iff_pos_iff_mul_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (Q : Prop) :
    ((Q ↔ 0 < a) ↔ (Q ↔ 0 < b)) ↔ 0 < a * b := by
  have key : ((Q ↔ 0 < a) ↔ (Q ↔ 0 < b)) ↔ (0 < a ↔ 0 < b) := by tauto
  rw [key]
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb' <;>
    simp [mul_pos_iff, ha', hb', not_lt.mpr ha'.le, not_lt.mpr hb'.le]

section Ball

local instance ballChartsO : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballSmoothO : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

local instance ballChartsSuccO :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (ClosedCell (2 + 1)) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

theorem contMDiff_closedCellVal_comp (e : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3) :
    ContMDiff (𝓡∂ 3) (𝓡 3) ∞ ((Subtype.val : ClosedCell 3 → EuclideanSpace ℝ (Fin 3)) ∘ e) :=
  (isSmoothEmbedding_closedCell_inclusion 2).contMDiff.comp e.contMDiff

theorem bijective_mfderiv_closedCellVal_comp (e : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3) (p : M) :
    Bijective (mfderiv (𝓡∂ 3) (𝓡 3)
      ((Subtype.val : ClosedCell 3 → EuclideanSpace ℝ (Fin 3)) ∘ e) p) :=
  bijective_mfderiv_comp (𝓡∂ 3) (𝓡∂ 3) (𝓡 3) e Subtype.val e.contMDiff
    (isSmoothEmbedding_closedCell_inclusion 2).contMDiff
    (fun p => (e.mfderivToContinuousLinearEquiv (by simp) p).bijective)
    (closedCell_inclusion_mfderiv_bijective 2) p

theorem PieceEmbedding.neckPreservesAt_iff_ballSide {W : CompactCarrier.{u}}
    (B : PieceEmbedding W) (e : B.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3)
    {N : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model
      (EuclideanSpace ℝ (Fin 2) × ℝ) W.Carrier ∞}
    (h : (0 : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ N.source) (x : ClosedCell 3)
    (hx : B.map (e.symm x) = N 0) :
    NeckPreservesAt N 0 ↔
      (Orientation.map (Fin 3)
        ((differentialEquivOfBijective (𝓡∂ 3) W.model B.map B.mfderiv_bijective
          (e.symm x)).symm.trans (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3)
            ((Subtype.val : ClosedCell 3 → EuclideanSpace ℝ (Fin 3)) ∘ e)
            (bijective_mfderiv_closedCellVal_comp e) (e.symm x))).toLinearEquiv
        (W.orientation.orientation (B.map (e.symm x))) =
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation ↔
        0 < ballNeckDetAmb B e x (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model N 0)) := by
  have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hdet : LinearMap.det ((((neckSpaceEquiv.trans (neckDiffEquiv N h)).trans
      ((differentialEquivOfBijective (𝓡∂ 3) W.model B.map B.mfderiv_bijective
          (e.symm x)).symm.trans (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3)
            ((Subtype.val : ClosedCell 3 → EuclideanSpace ℝ (Fin 3)) ∘ e)
            (bijective_mfderiv_closedCellVal_comp e) (e.symm x))).toLinearEquiv) :
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      ballNeckDetAmb B e x (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model N 0) := by
    unfold ballNeckDetAmb
    congr 1
    refine LinearMap.ext fun v => ?_
    have hcomp := mfderiv_comp (e.symm x)
      ((isSmoothEmbedding_closedCell_inclusion 2).contMDiff.mdifferentiableAt (by simp) :
        MDifferentiableAt (𝓡∂ 3) (𝓡 3) (Subtype.val : ClosedCell 3 → EuclideanSpace ℝ (Fin 3))
          (e (e.symm x)))
      (e.contMDiff.mdifferentiableAt (by simp))
    rw [e.apply_symm_apply] at hcomp
    change mfderiv (𝓡∂ 3) (𝓡 3) ((Subtype.val : ClosedCell 3 → EuclideanSpace ℝ (Fin 3)) ∘ e)
      (e.symm x) ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) W.model B.map (e.symm x)).toLinearMap
        (B.mfderiv_bijective (e.symm x))).symm (neckDiffEquiv N h (neckSpaceEquiv v))) = _
    rw [hcomp, neckDiffEquiv_apply]
    rfl
  rw [neckPreservesAt_iff h, neckSpaceOrientation, ← DifferentialGeometry.Topology.Manifold.Orientation.map_trans, ← hx]
  rw [← hdet]
  exact Orientation.orientationMap_eq_iff_det_pos h3 _

theorem PieceEmbedding.neckPreservesAt_iff_ballNeckDetAmb {W : CompactCarrier.{u}}
    (B : PieceEmbedding W) (e : B.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3)
    {N₀ N₁ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model
      (EuclideanSpace ℝ (Fin 2) × ℝ) W.Carrier ∞}
    (h₀ : (0 : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ N₀.source)
    (h₁ : (0 : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ N₁.source) (x₀ x₁ : ClosedCell 3)
    (hx₀ : B.map (e.symm x₀) = N₀ 0) (hx₁ : B.map (e.symm x₁) = N₁ 0) :
    (NeckPreservesAt N₀ 0 ↔ NeckPreservesAt N₁ 0) ↔
      0 < ballNeckDetAmb B e x₀ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model N₀ 0) *
        ballNeckDetAmb B e x₁ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model N₁ 0) := by
  rw [B.neckPreservesAt_iff_ballSide e h₀ x₀ hx₀, B.neckPreservesAt_iff_ballSide e h₁ x₁ hx₁,
    orientationMap_differentials_iff (hbf := B.mfderiv_bijective)
      (hbg := bijective_mfderiv_closedCellVal_comp e) (oY := W.orientation)
      (oV := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) B.smooth
      (contMDiff_closedCellVal_comp e) (e.symm x₀) (e.symm x₁)]
  exact iff_iff_iff_pos_iff_mul_pos (ballNeckDetAmb_ne_zero B e x₀ N₀ h₀)
    (ballNeckDetAmb_ne_zero B e x₁ N₁ h₁) _

end Ball

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
