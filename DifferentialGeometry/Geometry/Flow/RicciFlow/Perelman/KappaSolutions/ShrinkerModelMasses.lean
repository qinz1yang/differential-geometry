module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import DifferentialGeometry.Analysis.Integration.Measure.ConstantJacobian
public import DifferentialGeometry.Geometry.Measure.ProductFubini
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkerMassClassification
public import DifferentialGeometry.Geometry.Comparison.Volume.Model
public import DifferentialGeometry.Geometry.Measure.Product
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderDiagonalQuotientVolume
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
public import DifferentialGeometry.Analysis.Integration.Measure.ExponentialTail
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ShrinkerMass
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ModelCoverRoundThreeCylinder
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.TotalArea
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import all Mathlib.MeasureTheory.Group.Arithmetic
import all Mathlib.MeasureTheory.MeasurableSpace.Instances
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Tactic.NormNum.Abs
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Tactic.Ring.RingNF
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open MeasureTheory
open DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Metric.RicciSoliton

local notation "CylI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

local instance modelMassMeasurableS2 : MeasurableSpace S2 := borel S2
private local instance modelMassBorelS2 : BorelSpace S2 := ⟨rfl⟩
local instance modelMassMeasurableRP : MeasurableSpace RealProjectivePlane :=
  borel RealProjectivePlane
private local instance modelMassBorelRP : BorelSpace RealProjectivePlane := ⟨rfl⟩
private local instance modelMassMeasurableCyl : MeasurableSpace (S2 × ℝ) := borel (S2 × ℝ)
private local instance modelMassBorelCyl : BorelSpace (S2 × ℝ) := ⟨rfl⟩
private local instance modelMassMeasurableDQ : MeasurableSpace DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient :=
  borel DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient
private local instance modelMassBorelDQ : BorelSpace DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient := ⟨rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

local instance modelMassMeasurableM : MeasurableSpace M := borel M
private local instance modelMassBorelM : BorelSpace M := ⟨rfl⟩

private theorem encard_realProjectivePlaneQuotientMap_fiber (y : RealProjectivePlane) :
    {x : S2 | realProjectivePlaneQuotientMap x = y}.encard = (2 : ℕ∞) := by
  classical
  revert y
  refine Quotient.ind (motive := fun y : RealProjectivePlane =>
    {x : S2 | realProjectivePlaneQuotientMap x = y}.encard = (2 : ℕ∞)) fun x₀ => ?_
  have hfix : x₀ ≠ realProjectivePlaneAntipodalHomeomorph x₀ :=
    fun h => realProjectivePlaneAntipodalHomeomorph_fixed_point_free x₀ h.symm
  have hset : {x : S2 | realProjectivePlaneQuotientMap x =
      realProjectivePlaneQuotientMap x₀} =
      {x₀, realProjectivePlaneAntipodalHomeomorph x₀} := by
    ext x
    rw [Set.mem_ofPred_eq, realProjectivePlaneQuotientMap_eq_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr (Subtype.ext ?_)
        rw [realProjectivePlaneAntipodalHomeomorph_coe]
        exact h
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ?_
        rw [h, realProjectivePlaneAntipodalHomeomorph_coe]
  change {x : S2 | realProjectivePlaneQuotientMap x =
    realProjectivePlaneQuotientMap x₀}.encard = (2 : ℕ∞)
  rw [hset, Set.encard_insert_of_notMem (by simpa using hfix), Set.encard_singleton]
  norm_num

theorem map_realProjectivePlaneQuotientMap_riemannianVolumeMeasure :
    Measure.map realProjectivePlaneQuotientMap
        (riemannianVolumeMeasure (I := 𝓡 2) (M := S2)
          (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))) =
      (2 : ENNReal) • riemannianVolumeMeasure (I := 𝓡 2) (M := RealProjectivePlane)
        (roundProjectiveMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) :=
  riemannianVolumeMeasure_map_eq_natCast_smul_of_localPullMetric
    (I := 𝓡 2) (M := S2) (N := RealProjectivePlane)
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
    (roundProjectiveMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
    (realProjectiveSpaceQuotientMap_isLocalDiffeomorph (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
    (localPullMetric_roundProjectiveMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) 2
    encard_realProjectivePlaneQuotientMap_fiber

theorem riemannianVolumeMeasure_scaleTwoRoundProjectiveMetric_univ_eq :
    riemannianVolumeMeasure (I := 𝓡 2) (M := RealProjectivePlane)
      (scaleMetric 2 (by norm_num)
        (roundProjectiveMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))) Set.univ =
      ENNReal.ofReal (4 * Real.pi) := by
  rw [volume_scaleMetric (I := 𝓡 2) (M := RealProjectivePlane) 2 (by norm_num)
      (roundProjectiveMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)),
    finrank_euclideanSpace_fin, smul_apply, smul_eq_mul,
    DifferentialGeometry.Geometry.Comparison.Volume.Model.riemannianVolumeMeasure_roundProjectiveMetric_univ_eq,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2) 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring_nf

theorem normalizedShrinkerMass_realProjectivePlaneProduct :
    normalizedShrinkerMass (I := CylI) (M := RealProjectivePlane × ℝ)
      ((scaleMetric 2 (by norm_num)
        (roundProjectiveMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod
        (euclideanMetric (E := ℝ)))
      (fun x : RealProjectivePlane × ℝ => 1 + x.2 ^ 2 / 4) =
    ENNReal.ofReal (Real.exp (-1)) := by
  rw [show (fun x : RealProjectivePlane × ℝ => 1 + x.2 ^ 2 / 4) =
      fun z : RealProjectivePlane × ℝ =>
        (fun _ : RealProjectivePlane => (1 : ℝ)) z.1 + (fun t : ℝ => t ^ 2 / 4) z.2 from rfl]
  rw [normalizedShrinkerMass_prod_real
      (h := scaleMetric 2 (by norm_num)
        (roundProjectiveMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))
      (f := fun _ : RealProjectivePlane => (1 : ℝ))
      (φ := fun t : ℝ => t ^ 2 / 4) measurable_const (by fun_prop)]
  rw [lintegral_congr (fun x => by rfl), lintegral_const,
    riemannianVolumeMeasure_scaleTwoRoundProjectiveMetric_univ_eq,
    Analysis.Integration.Measure.lintegral_exp_neg_sq_div_four]
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 by
    simp [Module.finrank_prod]]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg (-1)),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg (-1)) (by positivity : (0:ℝ) ≤ 4 * Real.pi)),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ 4 * Real.pi) _)]
  congr 1
  have ha : (0 : ℝ) < 4 * Real.pi := by positivity
  have h32 : (4 * Real.pi) ^ ((3 : ℝ) / 2) = 8 * Real.pi * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one,
      ← Real.sqrt_eq_rpow (4 * Real.pi), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
      norm_num]
    ring
  rw [neg_div, Real.rpow_neg ha.le,
    show (4 * Real.pi) ^ ((↑(3:ℕ) : ℝ) / 2) = 8 * Real.pi * Real.sqrt Real.pi by
      simpa only [Nat.cast_ofNat] using h32]
  have hs : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  ring

theorem normalizedShrinkerMass_cylinderDiagonalQuotient :
    normalizedShrinkerMass (I := CylI) (M := DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient)
      cylinderDiagonalQuotientMetric
      (fun x : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient => cylinderDiagonalQuotientPotential x) =
    ENNReal.ofReal (Real.exp (-1)) := by
  have hφ : Measurable DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap :=
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff.continuous.measurable
  have hg : Measurable (fun y : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient =>
      ENNReal.ofReal (Real.exp (-cylinderDiagonalQuotientPotential y))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      cylinderDiagonalQuotientPotential_continuous.measurable.neg)
  have hintegral :=
    DifferentialGeometry.Analysis.Integration.Measure.lintegral_exp_eq_inv_two_mul_of_map_eq_two_smul
    (riemannianVolumeMeasure (I := CylI) (M := S2 × ℝ) roundThreeCylinderShrinkerMetric)
    (riemannianVolumeMeasure (I := CylI) (M := DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient)
      cylinderDiagonalQuotientMetric)
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap hφ
    (f := fun x => roundThreeCylinderShrinkerPotential x)
    (g := fun y => cylinderDiagonalQuotientPotential y) hg
    map_cylinderDiagonalQuotientMap_riemannianVolumeMeasure
    (fun x => by rw [cylinderDiagonalQuotientPotential_apply])
  rw [normalizedShrinkerMass_eq_const_mul_lintegral, hintegral]
  rw [← mul_assoc, mul_comm (ENNReal.ofReal _) (2 : ENNReal)⁻¹, mul_assoc]
  rw [← normalizedShrinkerMass_eq_const_mul_lintegral
      (g := roundThreeCylinderShrinkerMetric)
      (f := fun x => roundThreeCylinderShrinkerPotential x),
    normalizedShrinkerMass_roundThreeCylinderShrinker]
  rw [show ENNReal.ofReal (2 * Real.exp (-1)) =
      (2 : ENNReal) * ENNReal.ofReal (Real.exp (-1)) by
    rw [show (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem noncompactShrinkerModelMasses : NoncompactShrinkerModelMasses :=
  ⟨normalizedShrinkerMass_roundThreeCylinderShrinker,
    normalizedShrinkerMass_realProjectivePlaneProduct,
    normalizedShrinkerMass_cylinderDiagonalQuotient⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

set_option autoImplicit false
noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle MeasureTheory
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology
open DifferentialGeometry.Geometry.Metric.RicciSoliton

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (L : PointedRiemannianManifold.{u, uE, uH} (I := I))

local instance alternativesTopology : TopologicalSpace L.M := L.topology
local instance alternativesCharted : ChartedSpace H L.M := L.charted
local instance alternativesSmooth : IsManifold I ∞ L.M := L.smooth
local instance alternativesT2 : T2Space L.M := L.t2
local instance alternativesSigma : SigmaCompactSpace L.M := L.sigmaCompact

private abbrev alternativesShrinkerSpherePoint : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨PiLp.single 2 (0 : Fin 4) (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩

theorem exists_pointed_compact_normalized_nonflat_three_shrinker_round :
    ∃ L' : PointedRiemannianManifold.{0, 0, 0} (I := 𝓡 3),
      CompactSpace L'.M ∧
        (∀ x : L'.M, metricScalarAt (I := 𝓡 3) L'.metric x = (3 : ℝ) / 2) ∧
        ∀ x : L'.M, ∀ v : TangentSpace (𝓡 3) x,
          ricciTensor (I := 𝓡 3) L'.metric x v v =
            ((3 : ℝ) / 2 / 3) * L'.metric.inner x v v := by
  let L0 : PointedRiemannianManifold.{0, 0, 0} (I := 𝓡 3) :=
    { M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      basepoint := alternativesShrinkerSpherePoint
      metric := roundThreeSphereShrinkerMetric }
  refine ⟨L0, inferInstance, ?_, ?_⟩
  · intro x
    simpa only [L0] using roundThreeSphereShrinkerMetric_scalarCurvature x
  · intro x v
    have h := roundSphereShrinkerMetric_ricciTensor
      (A := EuclideanSpace ℝ (Fin 4)) (n := 3) (by decide) x v v
    rw [show (3 : ℝ) / 2 / 3 = 1 / 2 by norm_num]
    simpa only [L0, roundThreeSphereShrinkerMetric] using h

abbrev lineOffsetPotential : ℝ → ℝ := fun t => t ^ 2 / 4

private abbrev planeGaussianPotential : ℝ × ℝ → ℝ := fun z => z.1 ^ 2 / 4 + z.2 ^ 2 / 4

private theorem measurable_planeGaussianPotential_uncurried :
    Measurable (fun z : ℝ × ℝ => z.1 ^ 2 / 4 + z.2 ^ 2 / 4) := by
  fun_prop

private theorem measurable_planeGaussianPotential :
    @Measurable (ℝ × ℝ) ℝ (borel (ℝ × ℝ)) Real.measurableSpace
      planeGaussianPotential := by
  rw [show (borel (ℝ × ℝ)) = Prod.instMeasurableSpace from
    (BorelSpace.measurable_eq (α := ℝ × ℝ)).symm]
  exact measurable_planeGaussianPotential_uncurried

abbrev gaussianProductPotential : (ℝ × ℝ) × ℝ → ℝ :=
  fun z => z.1.1 ^ 2 / 4 + z.1.2 ^ 2 / 4 + z.2 ^ 2 / 4

abbrev planeEuclideanMetric :
    SmoothRiemannianMetric ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (ℝ × ℝ) :=
  (euclideanMetric (E := ℝ)).prod (euclideanMetric (E := ℝ))

abbrev productEuclideanMetric :
    SmoothRiemannianMetric (((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      ((ℝ × ℝ) × ℝ) :=
  (((euclideanMetric (E := ℝ)).prod (euclideanMetric (E := ℝ))).prod
    (euclideanMetric (E := ℝ)))

private theorem lintegral_exp_neg_planeGaussianPotential :
    (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (Real.exp (-planeGaussianPotential z))
      ∂riemannianVolumeMeasure (I := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (M := ℝ × ℝ)
        planeEuclideanMetric) =
      ENNReal.ofReal (2 * Real.sqrt Real.pi) * ENNReal.ofReal (2 * Real.sqrt Real.pi) := by
  have h1 := normalizedShrinkerMass_eq_const_mul_lintegral
    (I := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (M := ℝ × ℝ) planeEuclideanMetric
      planeGaussianPotential
  have h2 := normalizedShrinkerMass_prod_real (I := 𝓘(ℝ, ℝ)) (M := ℝ)
    (euclideanMetric (E := ℝ)) (f := lineOffsetPotential) (φ := lineOffsetPotential)
      (by fun_prop) (by fun_prop)
  rw [riemannianVolumeMeasure_euclideanMetric, Analysis.Integration.Measure.lintegral_exp_neg_sq_div_four] at h2
  have h2' : normalizedShrinkerMass (I := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (M := ℝ × ℝ)
        planeEuclideanMetric planeGaussianPotential =
      ENNReal.ofReal ((4 * Real.pi) ^ (-(Module.finrank ℝ (ℝ × ℝ) : ℝ) / 2)) *
        (ENNReal.ofReal (2 * Real.sqrt Real.pi) * ENNReal.ofReal (2 * Real.sqrt Real.pi)) := by
    simpa only [planeEuclideanMetric, planeGaussianPotential, lineOffsetPotential] using h2
  have hc0 :
      ENNReal.ofReal ((4 * Real.pi) ^ (-(Module.finrank ℝ (ℝ × ℝ) : ℝ) / 2)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos (by positivity) _)
  exact (ENNReal.mul_right_inj hc0 ENNReal.ofReal_ne_top).mp (h1.symm.trans h2')

theorem normalizedShrinkerMass_flatGaussianProduct_eq_one :
    normalizedShrinkerMass (I := ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (M := (ℝ × ℝ) × ℝ) productEuclideanMetric gaussianProductPotential = 1 := by
  have h3 := normalizedShrinkerMass_prod_real (I := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
    (M := ℝ × ℝ) planeEuclideanMetric (f := planeGaussianPotential)
      (φ := lineOffsetPotential) measurable_planeGaussianPotential (by fun_prop)
  change normalizedShrinkerMass (I := ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
    (M := (ℝ × ℝ) × ℝ) productEuclideanMetric
    (fun z : (ℝ × ℝ) × ℝ => planeGaussianPotential z.1 + lineOffsetPotential z.2) = 1
  rw [h3, lintegral_exp_neg_planeGaussianPotential, Analysis.Integration.Measure.lintegral_exp_neg_sq_div_four,
    show Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 by simp [Module.finrank_prod]]
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ _),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ _),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ _),
    ← ENNReal.ofReal_one]
  congr 1
  have ha : (0 : ℝ) < 4 * Real.pi := by positivity
  have hX : (2 * Real.sqrt Real.pi) = (4 * Real.pi) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt (4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
        norm_num]
  have hcube : (2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi) =
      (4 * Real.pi) ^ ((3 : ℝ) / 2) := by
    rw [show (2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi) =
        (2 * Real.sqrt Real.pi) ^ 3 by ring, hX, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    rw [show (1 : ℝ) / 2 * ((3 : ℕ) : ℝ) = (3 : ℝ) / 2 by norm_num]
  rw [hcube, ← Real.rpow_add ha,
    show -((3 : ℕ) : ℝ) / 2 + (3 : ℝ) / 2 = 0 by norm_num, Real.rpow_zero]

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology
open DifferentialGeometry.Geometry.Metric.RicciSoliton

universe u uE uH

local notation "CylI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private def shrinkerSpherePoint : S2 :=
  ⟨PiLp.single 2 (0 : Fin 3) (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (L : PointedRiemannianManifold.{u, uE, uH} (I := I))

local instance reductionTopology : TopologicalSpace L.M := L.topology
local instance reductionCharted : ChartedSpace H L.M := L.charted
local instance reductionSmooth : IsManifold I ∞ L.M := L.smooth
local instance reductionT2 : T2Space L.M := L.t2
local instance reductionSigma : SigmaCompactSpace L.M := L.sigmaCompact

theorem normalized_nonflat_three_shrinker_round_or_mass_of_noncompactShrinkerIsometryModels
    (hdim : Module.finrank ℝ E = 3) (hcomplete : MetricComplete (I := I) L)
    (hconnected : ConnectedSpace L.M)
    (hnonflat : ∃ x : L.M, metricScalarAt L.metric x ≠ 0)
    (hnco : ∀ x : L.M, ∀ (n : ℕ) (c : Fin n → ℝ) (v w : Fin n → TangentSpace I x),
      0 ≤ ∑ i, ∑ j, c i * c j * metricRm04StandardAt L.metric x (v i) (w i) (w j) (v j))
    (f : C^∞⟮I, L.M; ℝ⟯) (hsoliton : gradientRicciSoliton L.metric f 1)
    (hnormal : IsHamiltonNormalizedPotential L.metric f)
    (hmodels : ¬ CompactSpace L.M → MetricComplete (I := I) L →
      NoncompactShrinkerIsometryModels (I := I) L L.metric f) :
    (CompactSpace L.M ∧ (∀ x : L.M, metricScalarAt L.metric x = (3 : ℝ) / 2) ∧
      ∀ x : L.M, ∀ v : TangentSpace I x,
        ricciTensor L.metric x v v = ((3 / 2 : ℝ) / 3) * L.metric.inner x v v) ∨
    normalizedShrinkerMass L.metric f = ENNReal.ofReal (2 * Real.exp (-1)) ∨
    normalizedShrinkerMass L.metric f = ENNReal.ofReal (Real.exp (-1)) := by
  by_cases hcompact : CompactSpace L.M
  · exact Or.inl ⟨hcompact, normalized_nonflat_three_shrinker_round L hdim hconnected hnonflat
      hnco f hsoliton hnormal hcompact⟩
  · exact normalized_nonflat_three_shrinker_round_or_mass_of_noncompactModels L hdim f
      (hmodels hcompact hcomplete) noncompactShrinkerModelMasses

theorem exists_pointed_normalizedShrinkerMass_two_exp_neg_one :
    ∃ (L : PointedRiemannianManifold.{0, 0, 0} (I := CylI)) (f : L.M → ℝ),
      normalizedShrinkerMass (I := CylI) (M := L.M) L.metric f =
        ENNReal.ofReal (2 * Real.exp (-1)) := by
  let L₀ : PointedRiemannianManifold.{0, 0, 0} (I := CylI) :=
    { M := S2 × ℝ
      basepoint := (shrinkerSpherePoint, 0)
      metric := roundThreeCylinderShrinkerMetric }
  refine ⟨L₀, fun x : S2 × ℝ => roundThreeCylinderShrinkerPotential x, ?_⟩
  simpa only [L₀] using normalizedShrinkerMass_roundThreeCylinderShrinker

theorem exists_pointed_normalizedShrinkerMass_exp_neg_one :
    ∃ (L : PointedRiemannianManifold.{0, 0, 0} (I := CylI)) (f : L.M → ℝ),
      normalizedShrinkerMass (I := CylI) (M := L.M) L.metric f =
        ENNReal.ofReal (Real.exp (-1)) := by
  let L₀ : PointedRiemannianManifold.{0, 0, 0} (I := CylI) :=
    { M := RealProjectivePlane × ℝ
      basepoint := (realProjectivePlaneQuotientMap shrinkerSpherePoint, 0)
      metric := (scaleMetric 2 (by norm_num)
        (roundProjectiveMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod
          (euclideanMetric (E := ℝ)) }
  refine ⟨L₀, fun x : RealProjectivePlane × ℝ => 1 + x.2 ^ 2 / 4, ?_⟩
  simpa only [L₀] using normalizedShrinkerMass_realProjectivePlaneProduct

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
