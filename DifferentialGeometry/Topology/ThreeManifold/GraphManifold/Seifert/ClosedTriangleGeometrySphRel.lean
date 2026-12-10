module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphDescent
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphFold
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphWallTwo
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.GaugeReflection
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryHypGaugeArg
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.Angle
import all Mathlib.Algebra.Algebra.Rat
import all Mathlib.Algebra.EuclideanDomain.Basic
import all Mathlib.Algebra.EuclideanDomain.Field
import all Mathlib.Algebra.Field.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.LinearCombination.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Tactic.Ring.RingNF
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

public section

set_option autoImplicit false

noncomputable section
open Set Complex
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphRel






theorem one_add_conj_mul_planeOf_screwChart {v : ℂ} {θ s : ℝ} {x : ModelCoordinates}
    (hd : 1 - conj v * (exp (θ * I) * discV v (SolidTorus.planeOf x)) ≠ 0) :
    1 + conj v * SolidTorus.planeOf (screwChart v θ s x) ≠ 0 := by
  rw [SphDatum.planeOf_screwChart]
  have hv : (1 + conj v * v) ≠ 0 := by
    rw [mul_comm, mul_conj]
    have : (0 : ℝ) < 1 + normSq v := by have := normSq_nonneg v; linarith
    exact_mod_cast this.ne'
  have e : 1 + conj v * ((exp (θ * I) * discV v (SolidTorus.planeOf x) + v) /
      (1 - conj v * (exp (θ * I) * discV v (SolidTorus.planeOf x)))) =
        (1 + conj v * v) / (1 - conj v * (exp (θ * I) * discV v (SolidTorus.planeOf x))) := by
    rw [eq_div_iff hd, add_mul, mul_assoc (conj v), div_mul_cancel₀ _ hd]
    ring
  rw [e]
  exact div_ne_zero hv hd

theorem screwDiffeomorph_screwDiffeomorph (a b : ℝ) (y : ModelCoordinates) :
    screwDiffeomorph a b (screwDiffeomorph (-a) (-b) y) = y := by
  apply SolidTorus.modelCoordinates_ext
  · rw [planeOf_screwDiffeomorph, planeOf_screwDiffeomorph, ← mul_assoc, ← exp_add]
    push_cast
    ring_nf
    rw [exp_zero, one_mul]
  · rw [screwDiffeomorph_two, screwDiffeomorph_two]
    ring

section Rel

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts W d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3) (hχ : 0 < d.orbChi)
  (D : (C.closedSphShape hc h3 hχ).FoldData) (L : SphLayout (ClosedTriangleGeometrySphFold.sphDatum C hc h3 hχ D))

set_option hygiene false in
local notation "𝒦" => ClosedTriangleGeometrySphFold.sphDatum C hc h3 hχ D

set_option hygiene false in
local notation "𝒢" => ClosedTriangleGeometrySphFold.sphFoldMap L C hc h3

theorem isOpen_preimage_planeOf {S : Set ℂ} (hS : IsOpen S) : IsOpen (SolidTorus.planeOf ⁻¹' S) :=
  hS.preimage ScrewGroup.contDiff_planeOf.continuous

theorem foldRel_deck (n : ℤ) {x : ModelCoordinates} (hx : SolidTorus.planeOf x ∈ ClosedTriangleGeometrySphFold.sphBase L) :
    ClosedTriangleGeometryRelation.FoldRel sphericalModelMetric (sphDomain (ClosedTriangleGeometrySphFold.sphBase L) (ClosedTriangleGeometrySphFold.isOpen_sphBase L)) (sphMap (𝒢))
      (hopfParam x) (hopfParam (x + DifferentialGeometry.Geometry.fibreShift (n * (𝒦).ℓ))) := by
  have hpl : ∀ y : ModelCoordinates, SolidTorus.planeOf (y + DifferentialGeometry.Geometry.fibreShift (n * (𝒦).ℓ)) =
      SolidTorus.planeOf y := fun y => SphDatum.planeOf_add_fibreShift' y _
  refine foldRel_sphMap (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphFold.sphFoldMap_period C hc h3 hχ D L) (ClosedTriangleGeometrySphFold.isOpen_sphBase L) (fibreLiftS3 (n * (𝒦).ℓ))
    (fun y => y + DifferentialGeometry.Geometry.fibreShift (n * (𝒦).ℓ))
    (isOpen_preimage_planeOf (ClosedTriangleGeometrySphFold.isOpen_sphBase L)) hx (fun y hy => hy)
    (fun y hy => by rw [hpl]; exact hy) (fun y _ => (hopfParam_add_fibreShift y _).symm)
    (fun y _ => ?_)
  refine ClosedTriangleGeometrySphFold.sphFoldMap_shift C hc h3 hχ D L n (hpl y) ?_
  have h2 : (y + DifferentialGeometry.Geometry.fibreShift (n * (𝒦).ℓ)) 2 = y 2 + n * (𝒦).ℓ := by
    simp [DifferentialGeometry.Geometry.fibreShift]
  rw [h2, add_div, mul_div_cancel_right₀ _ (𝒦).ℓ_ne]

theorem disc_mem_base_one {z : ℂ} (hz : z ∈ L.discOne) : z ∈ ClosedTriangleGeometrySphFold.sphBase L := by
  simp only [ClosedTriangleGeometrySphFold.sphBase, mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr hz)))

theorem disc_mem_base_mirror {z : ℂ} (hz : z ∈ L.discOneMirror) : z ∈ ClosedTriangleGeometrySphFold.sphBase L := by
  simp only [ClosedTriangleGeometrySphFold.sphBase, mem_union]
  exact Or.inl (Or.inl (Or.inr hz))

theorem disc_mem_base_two {z : ℂ} (hz : z ∈ L.discTwo) : z ∈ ClosedTriangleGeometrySphFold.sphBase L := by
  simp only [ClosedTriangleGeometrySphFold.sphBase, mem_union]
  exact Or.inl (Or.inr hz)

theorem disc_mem_base_three {z : ℂ} (hz : z ∈ L.discThree) : z ∈ ClosedTriangleGeometrySphFold.sphBase L := by
  simp only [ClosedTriangleGeometrySphFold.sphBase, mem_union]
  exact Or.inr hz

theorem main_mem_base {z : ℂ} (hz : z ∈ L.mainSet) : z ∈ ClosedTriangleGeometrySphFold.sphBase L := by
  simp only [ClosedTriangleGeometrySphFold.sphBase, mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz))))

theorem conjMain_mem_base {z : ℂ} (hz : conj z ∈ L.mainSet) : z ∈ ClosedTriangleGeometrySphFold.sphBase L := by
  simp only [ClosedTriangleGeometrySphFold.sphBase, mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz))))

theorem screwChart_mem_discOne {y : ModelCoordinates} (hy : SolidTorus.planeOf y ∈ L.discOne) :
    SolidTorus.planeOf (screwChart (𝒦).σ.vertexOne (-2 * Real.pi / (𝒦).σ.p₁)
      (-(𝒦).ℓ * (𝒦).q₁ / (𝒦).σ.p₁) y) ∈ L.discOne := by
  have hden := L.discOne_den _ hy (-2 * Real.pi / (𝒦).σ.p₁)
  have hx' := one_add_conj_mul_planeOf_screwChart (s := -(𝒦).ℓ * (𝒦).q₁ / (𝒦).σ.p₁) hden
  have hy' : 1 - conj (𝒦).σ.vertexOne * SolidTorus.planeOf (screwDiffeomorph (-2 * Real.pi / (𝒦).σ.p₁)
      (-(𝒦).ℓ * (𝒦).q₁ / (𝒦).σ.p₁) (centred (𝒦).σ.vertexOne y)) ≠ 0 := by
    rw [planeOf_screwDiffeomorph, planeOf_centred]
    exact hden
  refine ⟨hx', ?_⟩
  rw [SphLayout.norm_rotOne, disc_screwChart hy.1 hy' hx', norm_mul,
    show ((-2 * Real.pi / (𝒦).σ.p₁ : ℝ) : ℂ) * I = ((-2 * Real.pi / (𝒦).σ.p₁ : ℝ) : ℂ) * I
      from rfl, _root_.Complex.norm_exp_ofReal_mul_I, one_mul, ← SphLayout.norm_rotOne]
  exact hy.2

theorem foldRel_screwOne {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ L.discOne) :
    ClosedTriangleGeometryRelation.FoldRel sphericalModelMetric (sphDomain (ClosedTriangleGeometrySphFold.sphBase L) (ClosedTriangleGeometrySphFold.isOpen_sphBase L)) (sphMap (𝒢))
      (hopfParam x) (hopfParam (screwChart (𝒦).σ.vertexOne (-2 * Real.pi / (𝒦).σ.p₁)
        (-(𝒦).ℓ * (𝒦).q₁ / (𝒦).σ.p₁) x)) := by
  refine foldRel_sphMap (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphFold.sphFoldMap_period C hc h3 hχ D L) (ClosedTriangleGeometrySphFold.isOpen_sphBase L)
    (screwSph (𝒦).σ.vertexOne (-2 * Real.pi / (𝒦).σ.p₁) (-(𝒦).ℓ * (𝒦).q₁ / (𝒦).σ.p₁))
    _ (isOpen_preimage_planeOf L.isOpen_discOne) hd
    (fun y hy => disc_mem_base_one C hc h3 hχ D L hy)
    (fun y hy => disc_mem_base_one C hc h3 hχ D L (screwChart_mem_discOne C hc h3 hχ D L hy))
    (fun y hy => ?_) (fun y hy => ?_)
  · have hden := L.discOne_den _ hy (-2 * Real.pi / (𝒦).σ.p₁)
    refine s3Diffeo_screwSph hy.1 ?_
    rw [planeOf_screwDiffeomorph, planeOf_centred]
    exact hden
  · have hy' := screwChart_mem_discOne C hc h3 hχ D L hy
    have hden := L.discOne_den _ hy (-2 * Real.pi / (𝒦).σ.p₁)
    rw [ClosedTriangleGeometrySphFold.sphFoldMap_of_discOne L C hc h3 hy', ClosedTriangleGeometrySphFold.sphFoldMap_of_discOne L C hc h3 hy,
      (𝒦).tubeOne_screwChart hy.1 (by rw [planeOf_screwDiffeomorph, planeOf_centred]; exact hden)
        hy'.1]

theorem screwChart_mem_discTwo {y : ModelCoordinates} (hy : SolidTorus.planeOf y ∈ L.discTwo) :
    SolidTorus.planeOf (screwChart (𝒦).σ.vertexTwo (-2 * Real.pi / (𝒦).σ.p₂)
      (-(𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂) y) ∈ L.discTwo := by
  have hden := L.discTwo_den _ hy (-2 * Real.pi / (𝒦).σ.p₂)
  have hx' := one_add_conj_mul_planeOf_screwChart (s := -(𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂) hden
  have hy' : 1 - conj (𝒦).σ.vertexTwo * SolidTorus.planeOf (screwDiffeomorph (-2 * Real.pi / (𝒦).σ.p₂)
      (-(𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂) (centred (𝒦).σ.vertexTwo y)) ≠ 0 := by
    rw [planeOf_screwDiffeomorph, planeOf_centred]
    exact hden
  refine ⟨hx', ?_⟩
  rw [SphLayout.norm_rotTwo, disc_screwChart hy.1 hy' hx', norm_mul, _root_.Complex.norm_exp_ofReal_mul_I,
    one_mul, ← SphLayout.norm_rotTwo]
  exact hy.2

theorem foldRel_screwTwo {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ L.discTwo) :
    ClosedTriangleGeometryRelation.FoldRel sphericalModelMetric (sphDomain (ClosedTriangleGeometrySphFold.sphBase L) (ClosedTriangleGeometrySphFold.isOpen_sphBase L)) (sphMap (𝒢))
      (hopfParam x) (hopfParam (screwChart (𝒦).σ.vertexTwo (-2 * Real.pi / (𝒦).σ.p₂)
        (-(𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂) x)) := by
  refine foldRel_sphMap (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphFold.sphFoldMap_period C hc h3 hχ D L) (ClosedTriangleGeometrySphFold.isOpen_sphBase L)
    (screwSph (𝒦).σ.vertexTwo (-2 * Real.pi / (𝒦).σ.p₂) (-(𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂))
    _ (isOpen_preimage_planeOf L.isOpen_discTwo) hd
    (fun y hy => disc_mem_base_two C hc h3 hχ D L hy)
    (fun y hy => disc_mem_base_two C hc h3 hχ D L (screwChart_mem_discTwo C hc h3 hχ D L hy))
    (fun y hy => ?_) (fun y hy => ?_)
  · have hden := L.discTwo_den _ hy (-2 * Real.pi / (𝒦).σ.p₂)
    refine s3Diffeo_screwSph hy.1 ?_
    rw [planeOf_screwDiffeomorph, planeOf_centred]
    exact hden
  · have hy' := screwChart_mem_discTwo C hc h3 hχ D L hy
    have hden := L.discTwo_den _ hy (-2 * Real.pi / (𝒦).σ.p₂)
    rw [ClosedTriangleGeometrySphFold.sphFoldMap_of_discTwo L C hc h3 hy', ClosedTriangleGeometrySphFold.sphFoldMap_of_discTwo L C hc h3 hy,
      (𝒦).tubeTwo_screwChart hy.1 (by rw [planeOf_screwDiffeomorph, planeOf_centred]; exact hden)
        hy'.1]

theorem hσ_screwZero (y : ModelCoordinates) :
    s3Diffeo (screwLiftS3 0 (𝒦).screwZeroAngle (𝒦).screwZeroShift) (hopfParam y) =
      hopfParam (screwDiffeomorph (𝒦).screwZeroAngle (𝒦).screwZeroShift y) :=
  (hopfParam_screwDiffeomorph _ _ y).symm

theorem screwZero_mem_discThree {y : ModelCoordinates} (hy : SolidTorus.planeOf y ∈ L.discThree) :
    SolidTorus.planeOf (screwDiffeomorph (𝒦).screwZeroAngle (𝒦).screwZeroShift y) ∈ L.discThree := by
  change ‖_‖ < _
  rw [(𝒦).planeOf_screwZero, norm_mul, Circle.norm_coe, one_mul]
  exact hy

theorem foldRel_screwThree {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ L.discThree) :
    ClosedTriangleGeometryRelation.FoldRel sphericalModelMetric (sphDomain (ClosedTriangleGeometrySphFold.sphBase L) (ClosedTriangleGeometrySphFold.isOpen_sphBase L)) (sphMap (𝒢))
      (hopfParam x) (hopfParam (screwDiffeomorph (𝒦).screwZeroAngle (𝒦).screwZeroShift x)) :=
  foldRel_sphMap (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphFold.sphFoldMap_period C hc h3 hχ D L) (ClosedTriangleGeometrySphFold.isOpen_sphBase L)
    (screwLiftS3 0 (𝒦).screwZeroAngle (𝒦).screwZeroShift) _
    (isOpen_preimage_planeOf (isOpen_lt continuous_norm continuous_const)) hd
    (fun y hy => disc_mem_base_three C hc h3 hχ D L hy)
    (fun y hy => disc_mem_base_three C hc h3 hχ D L (screwZero_mem_discThree C hc h3 hχ D L hy))
    (fun y _ => hσ_screwZero C hc h3 hχ D y) (fun y hy => by
      rw [ClosedTriangleGeometrySphFold.sphFoldMap_of_discThree L C hc h3 (screwZero_mem_discThree C hc h3 hχ D L hy),
        ClosedTriangleGeometrySphFold.sphFoldMap_of_discThree L C hc h3 hy, (𝒦).tubeThree_screwZero])

theorem rotThreeInv_screwZero (y : ModelCoordinates) :
    (𝒦).rotThreeInv (screwDiffeomorph (𝒦).screwZeroAngle (𝒦).screwZeroShift y) = y := by
  rw [ClosedTriangleGeometrySphFold.rotThreeInv_eq_screw]
  have e1 : (𝒦).screwZeroAngle = -(2 * Real.pi / (𝒦).σ.p₃) := by
    simp only [SphDatum.screwZeroAngle]; ring
  have e2 : (𝒦).screwZeroShift = -((𝒦).ℓ * (𝒦).k₃) := by
    simp only [SphDatum.screwZeroShift, SphDatum.k₃]; ring
  rw [e1, e2, screwDiffeomorph_screwDiffeomorph]

theorem screwZero_mem_discOneMirror {y : ModelCoordinates} (hy : SolidTorus.planeOf y ∈ L.discOne) :
    SolidTorus.planeOf (screwDiffeomorph (𝒦).screwZeroAngle (𝒦).screwZeroShift y) ∈ L.discOneMirror := by
  change conj _ ∈ L.discOne
  rw [(𝒦).conj_planeOf_screwZero]
  exact L.refl_one_mem_discOne hy

theorem foldRel_screwThree_discOne {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ L.discOne) :
    ClosedTriangleGeometryRelation.FoldRel sphericalModelMetric (sphDomain (ClosedTriangleGeometrySphFold.sphBase L) (ClosedTriangleGeometrySphFold.isOpen_sphBase L)) (sphMap (𝒢))
      (hopfParam x) (hopfParam (screwDiffeomorph (𝒦).screwZeroAngle (𝒦).screwZeroShift x)) :=
  foldRel_sphMap (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphFold.sphFoldMap_period C hc h3 hχ D L) (ClosedTriangleGeometrySphFold.isOpen_sphBase L)
    (screwLiftS3 0 (𝒦).screwZeroAngle (𝒦).screwZeroShift) _
    (isOpen_preimage_planeOf L.isOpen_discOne) hd
    (fun y hy => disc_mem_base_one C hc h3 hχ D L hy)
    (fun y hy => disc_mem_base_mirror C hc h3 hχ D L
      (screwZero_mem_discOneMirror C hc h3 hχ D L hy))
    (fun y _ => hσ_screwZero C hc h3 hχ D y) (fun y hy => by
      rw [ClosedTriangleGeometrySphFold.sphFoldMap_of_discOneMirror L C hc h3 (screwZero_mem_discOneMirror C hc h3 hχ D L hy),
        ClosedTriangleGeometrySphFold.sphFoldMap_of_discOne L C hc h3 hy, rotThreeInv_screwZero])

theorem foldRel_screwThree_patchOne {x : ModelCoordinates} (hp : SolidTorus.planeOf x ∈ L.patchOne) :
    ClosedTriangleGeometryRelation.FoldRel sphericalModelMetric (sphDomain (ClosedTriangleGeometrySphFold.sphBase L) (ClosedTriangleGeometrySphFold.isOpen_sphBase L)) (sphMap (𝒢))
      (hopfParam x) (hopfParam (screwDiffeomorph (𝒦).screwZeroAngle (𝒦).screwZeroShift x)) := by
  have hmain : ∀ {z : ℂ}, z ∈ L.patchOne → z ∈ L.mainSet := fun h => Or.inl (Or.inr h)
  have hconj : ∀ {y : ModelCoordinates}, SolidTorus.planeOf y ∈ L.patchOne →
      conj (SolidTorus.planeOf (screwDiffeomorph (𝒦).screwZeroAngle (𝒦).screwZeroShift y)) ∈
        L.mainSet := fun hy => by
    rw [(𝒦).conj_planeOf_screwZero]
    exact hmain (L.patchOne_spec _ hy).2.2
  exact foldRel_sphMap (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphFold.sphFoldMap_period C hc h3 hχ D L) (ClosedTriangleGeometrySphFold.isOpen_sphBase L)
    (screwLiftS3 0 (𝒦).screwZeroAngle (𝒦).screwZeroShift) _
    (isOpen_preimage_planeOf L.isOpen_patchOne) hp
    (fun y hy => main_mem_base C hc h3 hχ D L (hmain hy))
    (fun y hy => conjMain_mem_base C hc h3 hχ D L (hconj hy))
    (fun y _ => hσ_screwZero C hc h3 hχ D y) (fun y hy => by
      obtain ⟨hV, hre, -⟩ := L.patchOne_spec _ hy
      rw [ClosedTriangleGeometrySphFold.sphFoldMap_of_conjMain C hc h3 hχ D L (hconj hy),
        ClosedTriangleGeometrySphFold.sphFoldMap_of_main C hc h3 hχ D L (hmain hy),
        (𝒦).liftM_screwZero hV hre (L.main_slit _ (hmain hy)).1])

theorem reflA_eq_refl_two (z : ℂ) :
    reflA ((𝒦).σ.sideTan (𝒦).σ.θ₂ (𝒦).σ.θ₃ (𝒦).σ.θ₁) (exp (-(2 * ((𝒦).σ.θ₂ : ℂ) * I))) z =
      (𝒦).σ.refl 2 z := by
  have he : (𝒦).σ.eps = -1 := SphLayout.eps_eq
  change _ = (𝒦).σ.discInv (𝒦).σ.vertexTwo ((𝒦).σ.reflTwoAux z)
  unfold reflA discInvA discA CompactShape.discInv CompactShape.reflTwoAux CompactShape.disc
  rw [he, CompactShape.vertexTwo, conj_ofReal]
  push_cast
  ring_nf

theorem one_add_vertexTwo_mul_vertexOne_re_pos :
    0 < (1 + (𝒦).σ.vertexTwo * (𝒦).σ.vertexOne).re := by
  have h2 := (𝒦).σ.sideTanTwo_pos
  have h1 := (𝒦).σ.sideTanOne_pos
  have hcos := (𝒦).σ.cos_θ₃_nonneg
  rw [CompactShape.vertexTwo_eq_real, CompactShape.vertexOne_eq_ray]
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, zero_mul, sub_zero]
  have : 0 ≤ (𝒦).σ.sideTanTwo * ((𝒦).σ.sideTanOne * Real.cos (𝒦).σ.θ₃) :=
    mul_nonneg h2.le (mul_nonneg h1.le hcos)
  linarith

theorem closing_wallTwo {z : ℂ} (hp : z ∈ L.patchTwo) :
    psiS (𝒦).σ.vertexOne z + psiS (𝒦).σ.vertexOne ((𝒦).σ.refl 2 z) -
      psiS (𝒦).σ.vertexTwo z - psiS (𝒦).σ.vertexTwo ((𝒦).σ.refl 2 z) =
        (𝒦).ℓ * (𝒦).phase.e := by
  set a := (𝒦).σ.sideTan (𝒦).σ.θ₂ (𝒦).σ.θ₃ (𝒦).σ.θ₁ with ha
  have hv2 : (𝒦).σ.vertexTwo = (a : ℂ) := rfl
  obtain ⟨hV, -, -, -, hrp⟩ := L.patchTwo_spec z hp
  have hm : z ∈ L.mainSet := Or.inr hp
  have hm' : (𝒦).σ.refl 2 z ∈ L.mainSet := Or.inr hrp
  have hrefl := reflA_eq_refl_two C hc h3 hχ D z
  have hw₁ : exp (-(2 * ((𝒦).σ.θ₂ : ℂ) * I)) * conj (discA a (𝒦).σ.vertexOne) =
      discA a (𝒦).σ.vertexOne := by
    have h := L.rotTwo_vertexOne_real
    simp only [discV, hv2, conj_ofReal] at h
    exact h
  have hz : 1 + (a : ℂ) * z ≠ 0 := by
    have := slitPlane_ne_zero (L.main_slit z hm).2
    rwa [hv2, conj_ofReal] at this
  have hb : 1 + (a : ℂ) * (𝒦).σ.vertexOne ≠ 0 := by
    intro h
    have := one_add_vertexTwo_mul_vertexOne_re_pos C hc h3 hχ D
    rw [hv2, h, zero_re] at this
    exact lt_irrefl _ this
  have hd : 1 - a * (exp (-(2 * ((𝒦).σ.θ₂ : ℂ) * I)) * conj (discA a z)) ≠ 0 := by
    have h := ((𝒦).D.V_subset_reflChart 2 hV).2
    have he : (𝒦).σ.eps = -1 := SphLayout.eps_eq
    unfold CompactShape.reflTwoAux CompactShape.disc at h
    rw [he, hv2, conj_ofReal] at h
    push_cast at h
    rw [show (1 : ℂ) - -1 * ↑a * z = 1 + ↑a * z by ring] at h
    unfold discA
    intro h0
    apply h
    linear_combination h0
  have h1 : 1 + conj (𝒦).σ.vertexOne * z ≠ 0 := slitPlane_ne_zero (L.main_slit z hm).1
  have h1' : 1 + conj (𝒦).σ.vertexOne * reflA a (exp (-(2 * ((𝒦).σ.θ₂ : ℂ) * I))) z ≠ 0 := by
    rw [hrefl]
    exact slitPlane_ne_zero (L.main_slit _ hm').1
  have hang := disk_coordinate_gauge_defect hw₁ hz hb hd h1 h1'
  rw [hrefl] at hang
  have hwin := L.patchTwo_window z hp
  rw [hv2] at hwin ⊢
  have hang' : ((-(psiS (𝒦).σ.vertexOne z + psiS (𝒦).σ.vertexOne ((𝒦).σ.refl 2 z) -
      psiS (↑a) z - psiS (↑a) ((𝒦).σ.refl 2 z)) : ℝ) : Real.Angle) =
      ((-2 * arg (1 + (↑a) * (𝒦).σ.vertexOne) : ℝ) : Real.Angle) := by
    rw [← hang]
    congr 1
    rw [psiS_ofReal a z, psiS_ofReal a ((𝒦).σ.refl 2 z), psiS, psiS]
    ring_nf
  have heq : psiS (𝒦).σ.vertexOne z + psiS (𝒦).σ.vertexOne ((𝒦).σ.refl 2 z) -
      psiS (↑a) z - psiS (↑a) ((𝒦).σ.refl 2 z) = 2 * arg (1 + (↑a) * (𝒦).σ.vertexOne) := by
    have hbound : |(-(psiS (𝒦).σ.vertexOne z + psiS (𝒦).σ.vertexOne ((𝒦).σ.refl 2 z) -
        psiS (↑a) z - psiS (↑a) ((𝒦).σ.refl 2 z)) -
          (-2 * arg (1 + (↑a) * (𝒦).σ.vertexOne)))| < 2 * Real.pi := by
      rw [show -(psiS (𝒦).σ.vertexOne z + psiS (𝒦).σ.vertexOne ((𝒦).σ.refl 2 z) -
          psiS (↑a) z - psiS (↑a) ((𝒦).σ.refl 2 z)) -
            (-2 * arg (1 + (↑a) * (𝒦).σ.vertexOne)) =
          -(psiS (𝒦).σ.vertexOne z + psiS (𝒦).σ.vertexOne ((𝒦).σ.refl 2 z) -
            psiS (↑a) z - psiS (↑a) ((𝒦).σ.refl 2 z) -
              2 * arg (1 + (↑a) * (𝒦).σ.vertexOne)) by ring_nf, abs_neg]
      linarith [Real.pi_pos, hwin]
    have h := Real.Angle.eq_of_coe_angle_eq_of_abs_sub_lt_two_pi
      hang' hbound
    linarith
  have hex := two_mul_arg_one_add_vertexTwo_mul_vertexOne (𝒦).σ (𝒦).hσ
  rw [hv2] at hex
  rw [heq, hex, (𝒦).closing_phase]

theorem screwTwoInv_mem_conjMain (y : ModelCoordinates) :
    conj (SolidTorus.planeOf (screwChart (𝒦).σ.vertexTwo (2 * Real.pi / (𝒦).σ.p₂)
      ((𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂) y)) = (𝒦).σ.refl 2 (SolidTorus.planeOf y) := by
  rw [SphDatum.planeOf_screwChart, ← (𝒦).conj_refl_two_sph, conj_conj]

theorem den_patchTwo {z : ℂ} (hp : z ∈ L.patchTwo) :
    1 - conj (𝒦).σ.vertexTwo * (exp (((2 * Real.pi / (𝒦).σ.p₂ : ℝ) : ℂ) * I) *
      discV (𝒦).σ.vertexTwo z) ≠ 0 := by
  obtain ⟨hV, -⟩ := L.patchTwo_spec z hp
  have h := ((𝒦).D.V_subset_reflChart 2 hV).2
  have he : (𝒦).σ.eps = -1 := SphLayout.eps_eq
  unfold CompactShape.reflTwoAux at h
  rw [he, disc_of_sph (𝒦).hσ] at h
  intro h0
  apply h
  have hce : conj (exp (((2 * Real.pi / (𝒦).σ.p₂ : ℝ) : ℂ) * I)) =
      exp (-(2 * ((𝒦).σ.θ₂ : ℂ) * I)) := by
    rw [← exp_conj, CompactShape.θ₂]
    congr 1
    simp only [map_mul, conj_ofReal, conj_I]
    push_cast
    ring
  have := congrArg conj h0
  simp only [map_sub, map_one, map_mul, map_zero, CompactShape.conj_vertexTwo_sph, hce] at this
  rw [CompactShape.conj_vertexTwo_sph] at h ⊢
  push_cast at this ⊢
  linear_combination this

theorem foldRel_screwTwoInv_patchTwo {x : ModelCoordinates} (hp : SolidTorus.planeOf x ∈ L.patchTwo) :
    ClosedTriangleGeometryRelation.FoldRel sphericalModelMetric (sphDomain (ClosedTriangleGeometrySphFold.sphBase L) (ClosedTriangleGeometrySphFold.isOpen_sphBase L)) (sphMap (𝒢))
      (hopfParam x) (hopfParam (screwChart (𝒦).σ.vertexTwo (2 * Real.pi / (𝒦).σ.p₂)
        ((𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂) x)) := by
  have hmain : ∀ {z : ℂ}, z ∈ L.patchTwo → z ∈ L.mainSet := fun h => Or.inr h
  have hconj : ∀ {y : ModelCoordinates}, SolidTorus.planeOf y ∈ L.patchTwo →
      conj (SolidTorus.planeOf (screwChart (𝒦).σ.vertexTwo (2 * Real.pi / (𝒦).σ.p₂)
        ((𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂) y)) ∈ L.mainSet := fun {y} hy => by
    rw [screwTwoInv_mem_conjMain C hc h3 hχ D y]
    exact hmain (L.patchTwo_spec _ hy).2.2.2.2
  have hy0 : ∀ {y : ModelCoordinates}, SolidTorus.planeOf y ∈ L.patchTwo →
      1 - conj (𝒦).σ.vertexTwo * SolidTorus.planeOf (screwDiffeomorph (2 * Real.pi / (𝒦).σ.p₂)
        ((𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂) (centred (𝒦).σ.vertexTwo y)) ≠ 0 := fun hy => by
    rw [planeOf_screwDiffeomorph, planeOf_centred]
    exact den_patchTwo C hc h3 hχ D L hy
  exact foldRel_sphMap (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphFold.sphFoldMap_period C hc h3 hχ D L) (ClosedTriangleGeometrySphFold.isOpen_sphBase L)
    (screwSph (𝒦).σ.vertexTwo (2 * Real.pi / (𝒦).σ.p₂) ((𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂)) _
    (isOpen_preimage_planeOf L.isOpen_patchTwo) hp
    (fun y hy => main_mem_base C hc h3 hχ D L (hmain hy))
    (fun y hy => conjMain_mem_base C hc h3 hχ D L (hconj hy))
    (fun y hy => s3Diffeo_screwSph (slitPlane_ne_zero (L.main_slit _ (hmain hy)).2) (hy0 hy))
    (fun y hy => by
      obtain ⟨hV, h1, h2, hn, hr⟩ := L.patchTwo_spec _ hy
      have hx' := one_add_conj_mul_planeOf_screwChart
        (s := (𝒦).ℓ * (𝒦).q₂ / (𝒦).σ.p₂) (den_patchTwo C hc h3 hχ D L hy)
      rw [ClosedTriangleGeometrySphFold.sphFoldMap_of_conjMain C hc h3 hχ D L (hconj hy),
        ClosedTriangleGeometrySphFold.sphFoldMap_of_main C hc h3 hχ D L (hmain hy),
        (𝒦).liftM_screwTwoInv hV h1 h2 hn.le (slitPlane_ne_zero (L.main_slit _ (hmain hy)).2)
          (hy0 hy) hx' (L.main_slit _ (hmain hr)).2 (closing_wallTwo C hc h3 hχ D L hy)])

end Rel





end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphRel
