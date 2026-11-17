module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateParts
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BasicModels
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TorusMonodromy
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.EmbeddedPieces
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Inverse
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance diskCharts_ASMV3M : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmooth_ASMV3M : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

def annulusCircleCarrierDiffeomorphTorusInterval :
    annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, torusModel.prod (𝓡∂ 1)⟯
      (Torus × Icc (0 : ℝ) 1) :=
  torusMonodromyPolarDiffeomorph.{u}

theorem nonempty_annulusCircleCarrier_diffeomorph_torusInterval :
    Nonempty (annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model,
      torusModel.prod (𝓡∂ 1)⟯ (Torus × Icc (0 : ℝ) 1)) :=
  ⟨annulusCircleCarrierDiffeomorphTorusInterval⟩

theorem rawPiece_of_torusInterval {W : CompactCarrier.{u}} (P : PieceFold W)
    (e : (Torus × Icc (0 : ℝ) 1) ≃ₘ⟮torusModel.prod (𝓡∂ 1), 𝓡∂ 3⟯ P.Piece) :
    ∃ X : CompactCarrier.{u}, Nonempty (RawGraphPresentation X) ∧
      Nonempty (X.Carrier ≃ₘ⟮X.model, 𝓡∂ 3⟯ P.Piece) :=
  ⟨annulusCircleCarrier.{u}, ⟨annulusRawPresentation.{u}⟩,
    ⟨annulusCircleCarrierDiffeomorphTorusInterval.trans e⟩⟩

def iccReflect : Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1 :=
  torusMonodromyIntervalReflection

theorem iccReflect_val (t : Icc (0 : ℝ) 1) : (iccReflect t : ℝ) = 1 - t := rfl

theorem iccReflect_iccEnd (b : Bool) : iccReflect (iccEnd b) = iccEnd (!b) := by
  cases b <;> ext <;> simp [iccReflect_val, iccEnd]

theorem iccReflect_iccReflect (t : Icc (0 : ℝ) 1) : iccReflect (iccReflect t) = t := by
  ext
  simp [iccReflect_val]

def handleReflect :
    (ClosedCell 2 × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡∂ 2).prod (𝓡∂ 1), (𝓡∂ 2).prod (𝓡∂ 1)⟯
      (ClosedCell 2 × Icc (0 : ℝ) 1) :=
  (Diffeomorph.refl (𝓡∂ 2) (ClosedCell 2) ∞).prodCongr iccReflect

theorem handleReflect_apply (p : ClosedCell 2 × Icc (0 : ℝ) 1) :
    handleReflect p = (p.1, iccReflect p.2) := rfl

def EdgeHandle.reverse {W : CompactCarrier.{u}} (H : EdgeHandle W) : EdgeHandle W where
  map := H.map ∘ handleReflect
  smooth := H.smooth.comp handleReflect.contMDiff
  mfderiv_bijective p :=
    DifferentialGeometry.Topology.Manifold.bijective_mfderiv_comp_diffeomorph_symm handleReflect H.smooth p
      (H.mfderiv_bijective _)
  injective := H.injective.comp handleReflect.injective
  interior := by
    rintro _ ⟨p, rfl⟩
    exact H.interior ⟨_, rfl⟩

theorem EdgeHandle.reverse_map {W : CompactCarrier.{u}} (H : EdgeHandle W)
    (p : ClosedCell 2 × Icc (0 : ℝ) 1) : H.reverse.map p = H.map (p.1, iccReflect p.2) := rfl

def EdgeHandle.orient {W : CompactCarrier.{u}} (σ : Bool) (H : EdgeHandle W) : EdgeHandle W :=
  cond σ H.reverse H

theorem EdgeHandle.orient_map_iccEnd {W : CompactCarrier.{u}} (σ : Bool) (H : EdgeHandle W)
    (x : ClosedCell 2) (b : Bool) :
    (H.orient σ).map (x, iccEnd b) = H.map (x, iccEnd (xor b σ)) := by
  cases σ
  · simp [EdgeHandle.orient]
  · simp [EdgeHandle.orient, EdgeHandle.reverse_map, iccReflect_iccEnd]

theorem EdgeHandle.orient_endDisk {W : CompactCarrier.{u}} (σ : Bool) (H : EdgeHandle W)
    (b : Bool) : (H.orient σ).endDisk b = H.endDisk (xor b σ) := by
  ext z
  simp only [EdgeHandle.endDisk, mem_range, EdgeHandle.orient_map_iccEnd]

theorem EdgeHandle.orient_range {W : CompactCarrier.{u}} (σ : Bool) (H : EdgeHandle W) :
    range (H.orient σ).map = range H.map := by
  cases σ
  · rfl
  · change range (H.map ∘ handleReflect) = range H.map
    have hs : range (handleReflect : ClosedCell 2 × Icc (0 : ℝ) 1 → ClosedCell 2 × Icc (0 : ℝ) 1) =
        univ :=
      handleReflect.toEquiv.surjective.range_eq
    rw [range_comp, hs, image_univ]

theorem EdgeHandle.orient_vertical {W : CompactCarrier.{u}} (σ : Bool) (H : EdgeHandle W) :
    (H.orient σ).vertical = H.vertical := by
  cases σ
  · rfl
  · change (H.map ∘ handleReflect) '' (diskRim ×ˢ univ) = H.map '' (diskRim ×ˢ univ)
    rw [image_comp]
    congr 1
    ext p
    constructor
    · rintro ⟨q, ⟨hq, -⟩, rfl⟩
      exact ⟨hq, mem_univ _⟩
    · rintro ⟨hp, -⟩
      exact ⟨(p.1, iccReflect p.2), ⟨hp, mem_univ _⟩, by
        simp [handleReflect_apply, iccReflect_iccReflect]⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
