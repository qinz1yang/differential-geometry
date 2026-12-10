module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryFold
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryStable
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Complex Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryGenerators





open ConeShape

theorem point_ext {p p' : ModelCoordinates} (hz : zOf p = zOf p') (h2 : p 2 = p' 2) : p = p' := by
  have hl : Hyperbolic.logPoint p = Hyperbolic.logPoint p' := UpperHalfPlane.ext hz
  rw [← Hyperbolic.logCoords_logPoint p, ← Hyperbolic.logCoords_logPoint p', hl, h2]

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts W d)
  (m₁ m₂ : Fin d.fillingCount) (hk : d.k = 3)
  (hj : ∀ m : Fin d.fillingCount, (C.port (.inr m)).val ≠ 0)
  (hp : ∀ m : Fin d.fillingCount, 0 < (d.fillingSlope m).1)
  {σ : ConeShape} (D : σ.FoldData)
  (hθ₁ : σ.θ₁ * (FilledPantsGeometryFold.chartNumbers C m₁ m₂).p₁ = Real.pi)
  (hθ₂ : σ.θ₂ * (FilledPantsGeometryFold.chartNumbers C m₁ m₂).p₂ = Real.pi)
  (hc₁ : C.tubeCentre m₁ = ((3 / 2 : ℝ) : ℂ)) (hc₂ : C.tubeCentre m₂ = ((-(3 / 2) : ℝ) : ℂ))

def gammaOne : ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates :=
  (FilledPantsGeometryMoves.rhoOne σ).trans (FilledPantsGeometryMoves.rhoZero (FilledPantsGeometryFold.chartNumbers C m₁ m₂).c₀)

def gammaTwo : ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates :=
  (FilledPantsGeometryMoves.rhoTwo σ (FilledPantsGeometryFold.chartNumbers C m₁ m₂).k₁).trans (FilledPantsGeometryMoves.rhoZero (FilledPantsGeometryFold.chartNumbers C m₁ m₂).c₀)

def screwOne : ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates :=
  (FilledPantsGeometryMoves.rhoTwo σ (FilledPantsGeometryFold.chartNumbers C m₁ m₂).k₁).trans (FilledPantsGeometryMoves.rhoOne σ)

def screwTwo : ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates :=
  (FilledPantsGeometryMoves.rhoZero (FilledPantsGeometryFold.chartNumbers C m₁ m₂).c₀).trans (FilledPantsGeometryMoves.rhoTwo σ (FilledPantsGeometryFold.chartNumbers C m₁ m₂).k₁)

theorem foldMap_congr {p p' : ModelCoordinates} (hz : zOf p' = zOf p) (k : ℤ)
    (h2 : p' 2 = p 2 + k) :
    FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ p' = FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂ p := by
  unfold FilledPantsGeometryFold.foldMap
  rw [hz, liftT_congr D _ hz k h2, liftS_congr D _ hz k h2, tubeOne_congr D _ hz k h2,
    tubeOneS_congr D _ hz k h2, tubeTwo_congr D _ hz k h2]

theorem foldRel_moveTrans {y : ModelCoordinates} (hy : y ∈ FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂)
    (k : ℤ) :
    FilledPantsGeometryMoves.FoldRel (coordinateModelMetric .hyperbolicProduct) (FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂)
      (FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂) y (FilledPantsGeometryMoves.moveTrans k y) := by
  refine ⟨FilledPantsGeometryMoves.moveTrans k, FilledPantsGeometryMoves.pullbackMetric_moveTrans k, rfl, FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂, hy,
    subset_rfl, fun z hz => ?_, fun z _ => ?_⟩
  · change zOf (FilledPantsGeometryMoves.moveTrans k z) ∈ FilledPantsGeometryDomain.baseDomain D hθ₁ hθ₂
    rw [FilledPantsGeometryMoves.zOf_moveTrans]; exact hz
  · exact foldMap_congr C m₁ m₂ hk D hθ₁ hθ₂ (FilledPantsGeometryMoves.zOf_moveTrans k z) k (FilledPantsGeometryMoves.moveTrans_two k z)

theorem zOf_gammaOne (p : ModelCoordinates) :
    zOf (gammaOne C m₁ m₂ (σ := σ) p) = σ.refl 0 (σ.refl 1 (zOf p)) := by
  change zOf (FilledPantsGeometryMoves.rhoZero _ (FilledPantsGeometryMoves.rhoOne σ p)) = _
  rw [FilledPantsGeometryMoves.zOf_rhoZero, FilledPantsGeometryMoves.zOf_rhoOne]

theorem flip_gammaOne (p : ModelCoordinates) :
    flipMap (FilledPantsGeometryFold.chartNumbers C m₁ m₂).c₀ (gammaOne C m₁ m₂ (σ := σ) p) = FilledPantsGeometryMoves.rhoOne σ p :=
  flipMap_flipMap _ _

theorem zOf_gammaTwo (p : ModelCoordinates) (hp' : 0 < (zOf p).im) :
    zOf (gammaTwo C m₁ m₂ (σ := σ) p) = σ.refl 0 (σ.refl 2 (zOf p)) := by
  change zOf (FilledPantsGeometryMoves.rhoZero _ (FilledPantsGeometryMoves.rhoTwo σ _ p)) = _
  rw [FilledPantsGeometryMoves.zOf_rhoZero, FilledPantsGeometryMoves.zOf_rhoTwo σ _ p hp']

theorem flip_gammaTwo (p : ModelCoordinates) :
    flipMap (FilledPantsGeometryFold.chartNumbers C m₁ m₂).c₀ (gammaTwo C m₁ m₂ (σ := σ) p) =
      FilledPantsGeometryMoves.rhoTwo σ (FilledPantsGeometryFold.chartNumbers C m₁ m₂).k₁ p :=
  flipMap_flipMap _ _

theorem mem_mirrorSet_refl {S : Set ℂ} {w : ℂ} (hw : w ∈ S) (him : 0 < w.im) :
    σ.refl 0 w ∈ FilledPantsGeometryDomain.mirrorSet σ S :=
  ⟨σ.refl_im_pos him 0, by rw [σ.refl_refl him 0]; exact hw⟩

include hj hp hc₁ hc₂ in
theorem foldRel_gammaOne_patch {y : ModelCoordinates} (hy : zOf y ∈ FilledPantsGeometryDomain.patchOne D hθ₁) :
    FilledPantsGeometryMoves.FoldRel (coordinateModelMetric .hyperbolicProduct) (FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂)
      (FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂) y (gammaOne C m₁ m₂ (σ := σ) y) := by
  have hopen : IsOpen (zOf ⁻¹' FilledPantsGeometryDomain.patchOne D hθ₁) :=
    (FilledPantsGeometryDomain.isOpen_patchOne D hθ₁).preimage contDiff_zOf.continuous
  have hmir : ∀ z ∈ zOf ⁻¹' FilledPantsGeometryDomain.patchOne D hθ₁,
      zOf (gammaOne C m₁ m₂ (σ := σ) z) ∈ FilledPantsGeometryDomain.mirrorSet σ (FilledPantsGeometryDomain.mainSet D hθ₁ hθ₂) := fun z hz => by
    rw [zOf_gammaOne]
    exact mem_mirrorSet_refl (Or.inl (Or.inr (FilledPantsGeometryStable.refl_one_mem_patchOne D hθ₁ hz)))
      (σ.refl_im_pos hz.1 1)
  refine ⟨gammaOne C m₁ m₂ (σ := σ), FilledPantsGeometryMoves.pullbackMetric_trans_iso (FilledPantsGeometryMoves.pullbackMetric_rhoOne σ)
    (FilledPantsGeometryMoves.pullbackMetric_rhoZero _), rfl, ⟨_, hopen⟩, hy,
    fun z hz => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz))))),
    fun z hz => Or.inl (Or.inl (Or.inl (Or.inr (hmir z hz)))), fun z hz => ?_⟩
  rw [FilledPantsGeometryFold.foldMap_of_mirrorMain C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ (hmir z hz),
    FilledPantsGeometryFold.foldMap_of_main C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ (Or.inl (Or.inr hz))]
  congr 1
  unfold FilledPantsGeometryOverlap.liftS
  rw [flip_gammaOne, liftT_rhoOne D _ hz.2.1 hz.2.2.2.2.2.2.1, conjPair_conjPair]

theorem foldRel_gammaOne_disc {y : ModelCoordinates} (hy : zOf y ∈ FilledPantsGeometryDomain.discOne D hθ₁) :
    FilledPantsGeometryMoves.FoldRel (coordinateModelMetric .hyperbolicProduct) (FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂)
      (FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂) y (gammaOne C m₁ m₂ (σ := σ) y) := by
  have hopen : IsOpen (zOf ⁻¹' FilledPantsGeometryDomain.discOne D hθ₁) :=
    (FilledPantsGeometryDomain.isOpen_discOne D hθ₁).preimage contDiff_zOf.continuous
  have hmir : ∀ z ∈ zOf ⁻¹' FilledPantsGeometryDomain.discOne D hθ₁,
      zOf (gammaOne C m₁ m₂ (σ := σ) z) ∈ FilledPantsGeometryDomain.mirrorSet σ (FilledPantsGeometryDomain.discOne D hθ₁) := fun z hz => by
    rw [zOf_gammaOne]
    exact mem_mirrorSet_refl (FilledPantsGeometryStable.refl_one_mem_discOne D hθ₁ hz) (σ.refl_im_pos hz.1 1)
  refine ⟨gammaOne C m₁ m₂ (σ := σ), FilledPantsGeometryMoves.pullbackMetric_trans_iso (FilledPantsGeometryMoves.pullbackMetric_rhoOne σ)
    (FilledPantsGeometryMoves.pullbackMetric_rhoZero _), rfl, ⟨_, hopen⟩, hy,
    fun z hz => Or.inl (Or.inl (Or.inr hz)),
    fun z hz => Or.inl (Or.inr (hmir z hz)), fun z hz => ?_⟩
  rw [FilledPantsGeometryFold.foldMap_of_mirrorDiscOne C m₁ m₂ hk D hθ₁ hθ₂ (hmir z hz),
    FilledPantsGeometryFold.foldMap_of_discOne C m₁ m₂ hk D hθ₁ hθ₂ hz]
  congr 1
  unfold FilledPantsGeometryOverlap.tubeOneS
  have hspec := FilledPantsGeometryDomain.radiusOne_spec D hθ₁ hz.1 hz.2
  rw [flip_gammaOne, tubeOne_rhoOne D _ hspec.2.2.2.1
    (by linarith only [FilledPantsGeometryOverlap.re_f_of_mem_discOne D hθ₁ hz (n := FilledPantsGeometryFold.chartNumbers C m₁ m₂)]),
    conjPair_conjPair]

include hj hp hc₁ hc₂ in
theorem foldRel_gammaTwo {y : ModelCoordinates} (hy : zOf y ∈ FilledPantsGeometryDomain.patchTwo D hθ₁ hθ₂) :
    FilledPantsGeometryMoves.FoldRel (coordinateModelMetric .hyperbolicProduct) (FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂)
      (FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂) y (gammaTwo C m₁ m₂ (σ := σ) y) := by
  have hopen : IsOpen (zOf ⁻¹' FilledPantsGeometryDomain.patchTwo D hθ₁ hθ₂) :=
    (FilledPantsGeometryDomain.isOpen_patchTwo D hθ₁ hθ₂).preimage contDiff_zOf.continuous
  have hmir : ∀ z ∈ zOf ⁻¹' FilledPantsGeometryDomain.patchTwo D hθ₁ hθ₂,
      zOf (gammaTwo C m₁ m₂ (σ := σ) z) ∈ FilledPantsGeometryDomain.mirrorSet σ (FilledPantsGeometryDomain.mainSet D hθ₁ hθ₂) := fun z hz => by
    rw [zOf_gammaTwo C m₁ m₂ (σ := σ) z hz.1]
    exact mem_mirrorSet_refl (Or.inr (FilledPantsGeometryStable.refl_two_mem_patchTwo D hθ₁ hθ₂ hz))
      (σ.refl_im_pos hz.1 2)
  refine ⟨gammaTwo C m₁ m₂ (σ := σ), FilledPantsGeometryMoves.pullbackMetric_trans_iso (FilledPantsGeometryMoves.pullbackMetric_rhoTwo σ _)
    (FilledPantsGeometryMoves.pullbackMetric_rhoZero _), rfl, ⟨_, hopen⟩, hy,
    fun z hz => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz)))),
    fun z hz => Or.inl (Or.inl (Or.inl (Or.inr (hmir z hz)))), fun z hz => ?_⟩
  rw [FilledPantsGeometryFold.foldMap_of_mirrorMain C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ (hmir z hz),
    FilledPantsGeometryFold.foldMap_of_main C m₁ m₂ hk hj hp D hθ₁ hθ₂ hc₁ hc₂ (Or.inr hz)]
  congr 1
  unfold FilledPantsGeometryOverlap.liftS
  rw [flip_gammaTwo, liftT_rhoTwo D _ hz.2.1 hz.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2.1,
    conjPair_conjPair]

include hp in
theorem foldRel_screwOne {y : ModelCoordinates} (hy : zOf y ∈ FilledPantsGeometryDomain.discOne D hθ₁) :
    FilledPantsGeometryMoves.FoldRel (coordinateModelMetric .hyperbolicProduct) (FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂)
      (FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂) y (screwOne C m₁ m₂ (σ := σ) y) := by
  have hopen : IsOpen (zOf ⁻¹' FilledPantsGeometryDomain.discOne D hθ₁) :=
    (FilledPantsGeometryDomain.isOpen_discOne D hθ₁).preimage contDiff_zOf.continuous
  have hz' : ∀ z ∈ zOf ⁻¹' FilledPantsGeometryDomain.discOne D hθ₁, zOf (screwOne C m₁ m₂ (σ := σ) z) ∈ FilledPantsGeometryDomain.discOne D hθ₁ :=
    fun z hz => by
      change zOf (FilledPantsGeometryMoves.rhoOne σ (FilledPantsGeometryMoves.rhoTwo σ (FilledPantsGeometryFold.chartNumbers C m₁ m₂).k₁ z)) ∈ FilledPantsGeometryDomain.discOne D hθ₁
      rw [FilledPantsGeometryMoves.zOf_rhoOne, FilledPantsGeometryMoves.zOf_rhoTwo σ _ z hz.1]
      exact FilledPantsGeometryStable.rot_mem_discOne D hθ₁ hz
  refine ⟨screwOne C m₁ m₂ (σ := σ), FilledPantsGeometryMoves.pullbackMetric_trans_iso (FilledPantsGeometryMoves.pullbackMetric_rhoTwo σ _)
    (FilledPantsGeometryMoves.pullbackMetric_rhoOne σ), rfl, ⟨_, hopen⟩, hy,
    fun z hz => Or.inl (Or.inl (Or.inr hz)),
    fun z hz => Or.inl (Or.inl (Or.inr (hz' z hz))), fun z hz => ?_⟩
  rw [FilledPantsGeometryFold.foldMap_of_discOne C m₁ m₂ hk D hθ₁ hθ₂ (hz' z hz),
    FilledPantsGeometryFold.foldMap_of_discOne C m₁ m₂ hk D hθ₁ hθ₂ hz]
  congr 1
  exact tubeOne_screw D hθ₁ (FilledPantsGeometryFold.chartNumbers_bezout₁ C m₁ m₂ hp) hz (hz' z hz)

include hp in
theorem foldRel_screwTwo {y : ModelCoordinates} (hy : zOf y ∈ FilledPantsGeometryDomain.discTwo D hθ₂) :
    FilledPantsGeometryMoves.FoldRel (coordinateModelMetric .hyperbolicProduct) (FilledPantsGeometryFold.foldDomain C m₁ m₂ D hθ₁ hθ₂)
      (FilledPantsGeometryFold.foldMap C m₁ m₂ hk D hθ₁ hθ₂) y (screwTwo C m₁ m₂ (σ := σ) y) := by
  have hopen : IsOpen (zOf ⁻¹' FilledPantsGeometryDomain.discTwo D hθ₂) :=
    (FilledPantsGeometryDomain.isOpen_discTwo D hθ₂).preimage contDiff_zOf.continuous
  have hz' : ∀ z ∈ zOf ⁻¹' FilledPantsGeometryDomain.discTwo D hθ₂, zOf (screwTwo C m₁ m₂ (σ := σ) z) ∈ FilledPantsGeometryDomain.discTwo D hθ₂ :=
    fun z hz => by
      change zOf (FilledPantsGeometryMoves.rhoTwo σ (FilledPantsGeometryFold.chartNumbers C m₁ m₂).k₁ (FilledPantsGeometryMoves.rhoZero (FilledPantsGeometryFold.chartNumbers C m₁ m₂).c₀ z)) ∈
        FilledPantsGeometryDomain.discTwo D hθ₂
      rw [FilledPantsGeometryMoves.zOf_rhoTwo σ _ _ (by rw [FilledPantsGeometryMoves.zOf_rhoZero]; exact σ.refl_im_pos hz.1 0), FilledPantsGeometryMoves.zOf_rhoZero]
      exact FilledPantsGeometryStable.rot_mem_discTwo D hθ₂ hz
  refine ⟨screwTwo C m₁ m₂ (σ := σ), FilledPantsGeometryMoves.pullbackMetric_trans_iso (FilledPantsGeometryMoves.pullbackMetric_rhoZero _)
    (FilledPantsGeometryMoves.pullbackMetric_rhoTwo σ _), rfl, ⟨_, hopen⟩, hy,
    fun z hz => Or.inr hz, fun z hz => Or.inr (hz' z hz), fun z hz => ?_⟩
  rw [FilledPantsGeometryFold.foldMap_of_discTwo C m₁ m₂ hk D hθ₁ hθ₂ (hz' z hz),
    FilledPantsGeometryFold.foldMap_of_discTwo C m₁ m₂ hk D hθ₁ hθ₂ hz]
  congr 1
  exact tubeTwo_screw D hθ₂ (FilledPantsGeometryFold.chartNumbers_bezout₂ C m₁ m₂ hp) hz (hz' z hz)





end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryGenerators
