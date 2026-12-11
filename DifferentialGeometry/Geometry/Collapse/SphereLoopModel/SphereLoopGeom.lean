module

public import DifferentialGeometry.Analysis.Asymptotics.PeriodicBounds
public import DifferentialGeometry.Analysis.Calculus.ContDiff.AffineDerivative
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.SlimSphere
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.SphereRechart
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
public import DifferentialGeometry.Geometry.Exponential.Flat.TorusType
public import DifferentialGeometry.Geometry.Metric.AddCircle
public import DifferentialGeometry.Geometry.Metric.LocalIsometryCovering
public import DifferentialGeometry.Geometry.Metric.Product.Circle
public import DifferentialGeometry.Geometry.Metric.Quotient
public import DifferentialGeometry.Topology.Attachment.CappingComponents
public import DifferentialGeometry.Topology.LoopSpace.FamilySphere
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Comp
public import Mathlib.Topology.Algebra.ProperAction.Basic
import all DifferentialGeometry.Geometry.Collapse.Inhabitants.SlimSphere
import all DifferentialGeometry.Topology.Attachment.CappingComponents
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.MeasureTheory.Measure.OpenPos
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

open DifferentialGeometry.Topology.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped Manifold ContDiff
open scoped EuclideanSpace

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
attribute [local instance] sphereCompact
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete

namespace DifferentialGeometry.Geometry.Collapse

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "gS2" => roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
local notation "gR1" => DifferentialGeometry.euclideanMetric (E := ℝ)

abbrev SphereLoop := S2 × AddCircle (1 : ℝ)

def loopMetric (ℓ : ℝ) (hℓ : 0 < ℓ) : SmoothRiemannianMetric IC SphereLoop :=
  (gS2).prod
    (scaleMetric (ℓ ^ 2) (pow_pos hℓ 2) AddCircle.flatMetric)

def circleCover (ℓ : ℝ) : ℝ → AddCircle (1 : ℝ) := fun t => ((t / ℓ : ℝ) : AddCircle (1 : ℝ))

def loopCover (ℓ : ℝ) : sphereCylinder → SphereLoop :=
  Prod.map id (circleCover ℓ)

theorem circleCover_contMDiff (ℓ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (circleCover ℓ) :=
  AddCircle.contMDiff_coe.comp (contDiff_id.div_const ℓ).contMDiff

theorem loopCover_contMDiff (ℓ : ℝ) : ContMDiff IC IC ∞ (loopCover ℓ) :=
  contMDiff_id.prodMap (circleCover_contMDiff ℓ)

abbrev tangentReal (t : ℝ) (s : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t := s
abbrev realOfTangent {t : ℝ} (a : TangentSpace 𝓘(ℝ, ℝ) t) : ℝ := a

theorem mfderiv_circleCover (ℓ : ℝ) (t : ℝ) (a : TangentSpace 𝓘(ℝ, ℝ) t) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCover ℓ) t a =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ))) (t / ℓ)
        (tangentReal (t / ℓ) (ℓ⁻¹ * realOfTangent a)) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ))) (t / ℓ) :=
    AddCircle.contMDiff_coe.mdifferentiableAt (by decide)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s / ℓ) t :=
    ((contDiff_id.div_const ℓ : ContDiff ℝ ∞ (fun s : ℝ => s / ℓ)).contMDiff).mdifferentiableAt
      (by decide)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCover ℓ) t =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ))) (t / ℓ)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s / ℓ) t) :=
    mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
      (f := fun s : ℝ => s / ℓ) (g := fun s : ℝ => (s : AddCircle (1 : ℝ))) t h1 h2
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s / ℓ) t a =
      tangentReal (t / ℓ) (ℓ⁻¹ * realOfTangent a) := by
    rw [mfderiv_eq_fderiv]
    have : HasFDerivAt (fun s : ℝ => s / ℓ) (ℓ⁻¹ • (ContinuousLinearMap.id ℝ ℝ)) t := by
      simpa [div_eq_inv_mul] using (hasFDerivAt_id t).const_mul ℓ⁻¹
    rw [this.fderiv]
    rfl
  exact (congrArg (fun L => L a) hcomp).trans
    (congrArg (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ))) (t / ℓ)) hd)

theorem mfderiv_loopCover (ℓ : ℝ) (x : sphereCylinder) (v : TangentSpace IC x) :
    mfderiv IC IC (loopCover ℓ) x v =
      (v.1, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCover ℓ) x.2 v.2) := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) (id : S2 → S2) x.1 := mdifferentiableAt_id
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCover ℓ) x.2 :=
    (circleCover_contMDiff ℓ).mdifferentiableAt (by decide)
  have := mfderiv_prodMap (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (J := 𝓡 2) (J' := 𝓘(ℝ, ℝ))
    (p := x) h1 h2
  change mfderiv IC IC (Prod.map id (circleCover ℓ)) x v = _
  rw [this, mfderiv_id]
  rfl

theorem circleCover_inner (ℓ : ℝ) (hℓ : 0 < ℓ) (t : ℝ) (a b : TangentSpace 𝓘(ℝ, ℝ) t) :
    (scaleMetric (ℓ ^ 2) (pow_pos hℓ 2) AddCircle.flatMetric).inner (circleCover ℓ t)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCover ℓ) t a)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCover ℓ) t b) =
        (gR1).inner t a b := by
  rw [mfderiv_circleCover, mfderiv_circleCover]
  change (scaleMetric (ℓ ^ 2) (pow_pos hℓ 2) AddCircle.flatMetric).inner
    (((t / ℓ : ℝ)) : AddCircle (1 : ℝ)) _ _ = _
  rw [scaleMetric_inner]
  have h := AddCircle.flatMetric_inner_mfderiv_coe (t / ℓ) (ℓ⁻¹ * realOfTangent a)
    (ℓ⁻¹ * realOfTangent b)
  rw [DifferentialGeometry.euclideanMetric_inner, h]
  change ℓ ^ 2 * (ℓ⁻¹ * realOfTangent a * (ℓ⁻¹ * realOfTangent b)) =
    inner ℝ (realOfTangent a) (realOfTangent b)
  rw [real_inner_comm, real_inner_eq_re_inner]
  simp
  field_simp

theorem loopCover_inner (ℓ : ℝ) (hℓ : 0 < ℓ) (x : sphereCylinder)
    (v w : TangentSpace IC x) :
    (loopMetric ℓ hℓ).inner (loopCover ℓ x) (mfderiv IC IC (loopCover ℓ) x v)
      (mfderiv IC IC (loopCover ℓ) x w) = slimSphereMetric.inner x v w := by
  have hp : ∀ (y : SphereLoop) (a b : TangentSpace IC y),
      (loopMetric ℓ hℓ).inner y a b =
        (gS2).inner y.1 a.1 b.1 +
          (scaleMetric (ℓ ^ 2) (pow_pos hℓ 2) AddCircle.flatMetric).inner y.2 a.2 b.2 :=
    fun y a b => SmoothRiemannianMetric.prod_inner _ _ y a b
  have hq : ∀ (a b : TangentSpace IC x), slimSphereMetric.inner x a b =
      (gS2).inner x.1 a.1 b.1 +
        (gR1).inner x.2 a.2 b.2 :=
    fun a b => SmoothRiemannianMetric.prod_inner _ _ x a b
  rw [hq, hp, mfderiv_loopCover, mfderiv_loopCover]
  congr 1
  exact circleCover_inner ℓ hℓ x.2 v.2 w.2

theorem mfderiv_circleCover_injective (ℓ : ℝ) (hℓ : 0 < ℓ) (t : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCover ℓ) t) := by
  intro a b hab
  rw [mfderiv_circleCover, mfderiv_circleCover] at hab
  have h3 := (AddCircle.bijective_mfderiv_coe (t / ℓ)).1 hab
  have h4 : ℓ⁻¹ * realOfTangent a = ℓ⁻¹ * realOfTangent b := h3
  have h5 : realOfTangent a = realOfTangent b :=
    mul_left_cancel₀ (inv_ne_zero hℓ.ne') h4
  exact h5

theorem loopCover_isLocalDiffeomorph (ℓ : ℝ) (hℓ : 0 < ℓ) :
    IsLocalDiffeomorph IC IC ∞ (loopCover ℓ) := by
  refine DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv _
    (loopCover_contMDiff ℓ) (fun x v w hvw => ?_) rfl
  rw [mfderiv_loopCover, mfderiv_loopCover] at hvw
  obtain ⟨h1, h2⟩ := Prod.mk.inj hvw
  exact Prod.ext h1 (mfderiv_circleCover_injective ℓ hℓ x.2 h2)

theorem cylinderMetricComplete :
    DifferentialGeometry.RiemannianMetricComplete slimSphereMetric :=
  (DifferentialGeometry.RiemannianMetricComplete.of_compact
    (gS2)).prod
      (euclideanMetric_complete (E := ℝ))

theorem loopCover_isCoveringMap (ℓ : ℝ) (hℓ : 0 < ℓ) :
    IsCoveringMap (loopCover ℓ) ∧ Function.Surjective (loopCover ℓ) :=
  isCoveringMap_of_isLocalIsometry slimSphereMetric (loopMetric ℓ hℓ)
    cylinderMetricComplete (loopCover_isLocalDiffeomorph ℓ hℓ)
    (loopCover_inner ℓ hℓ)

open DifferentialGeometry.Geometry.Collapse (slimSphereLine_isometry)

def sphereDist (s s' : S2) : ℝ :=
  (riemannianEDistOf (gS2) s s').toReal

theorem cyl_snd_le_dist (x y : sphereCylinder) : |x.2 - y.2| ≤ dist x y := by
  have hd := riemannianEDistOf_snd_le_prod
    (gS2) (gR1) x y
  have hr : riemannianEDistOf (gR1) x.2 y.2 =
      ENNReal.ofReal |x.2 - y.2| := by
    change riemannianEDist 𝓘(ℝ, ℝ) x.2 y.2 = _
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ)), edist_dist, Real.dist_eq]
  rw [hr] at hd
  change ENNReal.ofReal |x.2 - y.2| ≤ riemannianEDistOf slimSphereMetric x y at hd
  rw [inducedMetricSpace_hmetric slimSphereMetric] at hd
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hd

theorem cyl_fourPoint :
    DifferentialGeometry.Geometry.Comparison.fourPointComparison 0 (univ : Set sphereCylinder) :=
  (model_clauses_of_sectional_nonneg slimSphereMetric slimSphereMetricNorm
    slimSphereMetric_sectional_nonneg).2.1

theorem cyl_lineCoordinate (x : sphereCylinder) :
    DifferentialGeometry.Geometry.Comparison.lineCoordinate slimSphereLine x = x.2 := by
  have hcomp := cyl_fourPoint
  let a := x.2
  let b := DifferentialGeometry.Geometry.Comparison.lineCoordinate slimSphereLine x
  let c := dist x (slimSphereLine 0) ^ 2
  have hh (t : ℝ) : 2 * (b - a) * t ≤ c - a ^ 2 := by
    have hl := cyl_snd_le_dist x (slimSphereLine t)
    change |x.2 - t| ≤ dist x (slimSphereLine t) at hl
    have hs := DifferentialGeometry.Geometry.Comparison.sq_dist_isometry_line hcomp slimSphereLine_isometry x t
    have hsq := sq_le_sq₀ (abs_nonneg (x.2 - t)) dist_nonneg |>.2 hl
    rw [sq_abs] at hsq
    dsimp [a, b, c]
    nlinarith only [hs, hsq]
  by_contra hne
  have hn : 2 * (b - a) ≠ 0 := by
    dsimp [a, b]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)
  have hb := hh ((c - a ^ 2 + 1) / (2 * (b - a)))
  rw [mul_div_cancel₀ _ hn] at hb
  linarith only [hb]

theorem cyl_dist_line (z : S2) (t t' : ℝ) :
    dist ((z, t) : sphereCylinder) (z, t') = |t - t'| := by
  change (riemannianEDistOf slimSphereMetric (z, t) (z, t')).toReal = _
  rw [slimSphereMetric, riemannianEDistOf_prod_right]
  change (riemannianEDist 𝓘(ℝ, ℝ) t t').toReal = _
  rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ)), edist_dist,
    ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq]

theorem cyl_dist_slice (z z' : S2) (t : ℝ) :
    dist ((z, t) : sphereCylinder) (z', t) = sphereDist z z' := by
  change (riemannianEDistOf slimSphereMetric (z, t) (z', t)).toReal = _
  rw [slimSphereMetric, riemannianEDistOf_prod_left]
  rfl

theorem cyl_isometry_line (z : S2) : Isometry (fun t : ℝ => ((z, t) : sphereCylinder)) := by
  apply Isometry.of_dist_eq
  intro t t'
  rw [cyl_dist_line, Real.dist_eq]

theorem cyl_sq_dist (x y : sphereCylinder) :
    dist x y ^ 2 = (x.2 - y.2) ^ 2 + sphereDist x.1 y.1 ^ 2 := by
  have h := DifferentialGeometry.Geometry.Comparison.sq_dist_calibrated_lines cyl_fourPoint
    slimSphereLine_isometry (cyl_isometry_line x.1) (cyl_isometry_line y.1)
    (fun t => by
      rw [cyl_lineCoordinate, cyl_lineCoordinate]; simp)
    (fun t => by
      rw [cyl_lineCoordinate, cyl_lineCoordinate]; simp) x.2 y.2
  rw [cyl_lineCoordinate, cyl_lineCoordinate] at h
  simp only [sub_self, zero_add] at h
  have h0 : dist ((x.1, (0 : ℝ)) : sphereCylinder) (y.1, 0) = sphereDist x.1 y.1 :=
    cyl_dist_slice x.1 y.1 0
  rw [h0] at h
  simpa only [sub_zero, pow_two, zero_mul] using h

theorem loopCover_eq_iff {ℓ : ℝ} (hℓ : 0 < ℓ) {x y : sphereCylinder} :
    loopCover ℓ x = loopCover ℓ y ↔ x.1 = y.1 ∧ ∃ n : ℤ, y.2 = x.2 + n * ℓ := by
  change (x.1, circleCover ℓ x.2) = (y.1, circleCover ℓ y.2) ↔ _
  rw [Prod.mk.injEq]
  refine and_congr_right fun _ => ?_
  change ((x.2 / ℓ : ℝ) : AddCircle (1 : ℝ)) = ((y.2 / ℓ : ℝ) : AddCircle (1 : ℝ)) ↔ _
  rw [DifferentialGeometry.Geometry.Exponential.Flat.addCircle_coe_eq_coe_iff]
  refine exists_congr fun n => ?_
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    field_simp
    ring

def loopDist (ℓ : ℝ) (hℓ : 0 < ℓ) (a b : SphereLoop) : ℝ :=
  (riemannianEDistOf (loopMetric ℓ hℓ) a b).toReal

theorem localPull_loopMetric (ℓ : ℝ) (hℓ : 0 < ℓ) :
    localPullMetric (loopMetric ℓ hℓ) (loopCover ℓ)
      (loopCover_isLocalDiffeomorph ℓ hℓ) = slimSphereMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner]
  exact loopCover_inner ℓ hℓ x v w

theorem cyl_edist (x y : sphereCylinder) :
    riemannianEDistOf slimSphereMetric x y = ENNReal.ofReal (dist x y) :=
  inducedMetricSpace_hmetric slimSphereMetric x y

theorem loopDist_le_cyl (ℓ : ℝ) (hℓ : 0 < ℓ) (x y : sphereCylinder) :
    loopDist ℓ hℓ (loopCover ℓ x) (loopCover ℓ y) ≤ dist x y := by
  have h := Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph slimSphereMetric
    (loopMetric ℓ hℓ) (loopCover ℓ) (loopCover_isLocalDiffeomorph ℓ hℓ)
    (c := 1) one_pos (fun x v => by rw [loopCover_inner, one_mul]) x y
  rw [Real.sqrt_one, _root_.ENNReal.ofReal_one, one_mul, cyl_edist] at h
  exact ENNReal.toReal_le_of_le_ofReal dist_nonneg h

private theorem cyl_dist_le_of_loopCover_eq_FXC2 (ℓ : ℝ) (hℓ : 0 < ℓ)
    (x y x' : sphereCylinder) (hxy : |x.2 - y.2| ≤ ℓ / 2)
    (hx' : loopCover ℓ x' = loopCover ℓ y) : dist x y ≤ dist x x' := by
  obtain ⟨h1, n, hn⟩ := (loopCover_eq_iff hℓ).mp hx'
  have hcoord : x.2 - x'.2 = x.2 - y.2 - ((-n : ℤ) : ℝ) * ℓ := by
    push_cast
    linarith only [hn]
  have hsq : (x.2 - y.2) ^ 2 ≤ (x.2 - x'.2) ^ 2 := by
    rw [hcoord]
    exact DifferentialGeometry.Analysis.sq_le_sq_sub_int_mul ℓ (x.2 - y.2) hℓ hxy (-n)
  apply le_of_sq_le_sq ?_ dist_nonneg
  rw [cyl_sq_dist, cyl_sq_dist, h1]
  exact add_le_add hsq le_rfl

theorem loopDist_eq_cyl_of_close (ℓ : ℝ) (hℓ : 0 < ℓ) (x y : sphereCylinder)
    (hxy : |x.2 - y.2| ≤ ℓ / 2) :
    loopDist ℓ hℓ (loopCover ℓ x) (loopCover ℓ y) = dist x y := by
  apply le_antisymm (loopDist_le_cyl ℓ hℓ x y)
  have hcov := (loopCover_isCoveringMap ℓ hℓ).1
  have h := le_edistOf_of_coveringMap_localPullMetric slimSphereMetric (loopMetric ℓ hℓ)
    (loopCover_isLocalDiffeomorph ℓ hℓ) hcov (localPull_loopMetric ℓ hℓ)
    (r := ENNReal.ofReal (dist x y)) x (loopCover ℓ y) (fun x' hx' => by
      rw [cyl_edist]
      exact ENNReal.ofReal_le_ofReal (cyl_dist_le_of_loopCover_eq_FXC2 ℓ hℓ x y x' hxy hx'))
  have hne := riemannianEDistOf_ne_top (loopMetric ℓ hℓ) (loopCover ℓ x)
    (loopCover ℓ y)
  exact (ENNReal.ofReal_le_iff_le_toReal hne).mp h

def circleCoverS (ℓ a : ℝ) : ℝ → AddCircle (1 : ℝ) :=
  fun t => (((t + a) / ℓ : ℝ) : AddCircle (1 : ℝ))

def loopCoverS (ℓ a : ℝ) : sphereCylinder → SphereLoop :=
  Prod.map id (circleCoverS ℓ a)

theorem circleCoverS_contMDiff (ℓ a : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (circleCoverS ℓ a) :=
  AddCircle.contMDiff_coe.comp (DifferentialGeometry.Analysis.contDiff_affine_div ℓ a).contMDiff

theorem loopCoverS_contMDiff (ℓ a : ℝ) : ContMDiff IC IC ∞ (loopCoverS ℓ a) :=
  contMDiff_id.prodMap (circleCoverS_contMDiff ℓ a)

theorem mfderiv_circleCoverS (ℓ a : ℝ) (t : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) t) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCoverS ℓ a) t v =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ))) ((t + a) / ℓ)
        (tangentReal ((t + a) / ℓ) (ℓ⁻¹ * realOfTangent v)) := by
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
    (fun s : ℝ => (((s + a) / ℓ : ℝ) : AddCircle (1 : ℝ))) t v = _
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ)))
      ((t + a) / ℓ) :=
    AddCircle.contMDiff_coe.mdifferentiableAt (by decide)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s + a) / ℓ) t :=
    (DifferentialGeometry.Analysis.contDiff_affine_div ℓ a).contMDiff.mdifferentiableAt (by decide)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun s : ℝ => (((s + a) / ℓ : ℝ) : AddCircle (1 : ℝ))) t =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ))) ((t + a) / ℓ)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s + a) / ℓ) t) :=
    mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
      (f := fun s : ℝ => (s + a) / ℓ) (g := fun s : ℝ => (s : AddCircle (1 : ℝ))) t h1 h2
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s + a) / ℓ) t v =
      tangentReal ((t + a) / ℓ) (ℓ⁻¹ * realOfTangent v) := by
    rw [mfderiv_eq_fderiv]
    have : HasFDerivAt (fun s : ℝ => (s + a) / ℓ) (ℓ⁻¹ • (ContinuousLinearMap.id ℝ ℝ)) t := by
      simpa only [div_eq_inv_mul, id] using ((hasFDerivAt_id t).add_const a).const_mul ℓ⁻¹
    rw [this.fderiv]
    rfl
  rw [hcomp]
  change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ))) ((t + a) / ℓ))
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s + a) / ℓ) t v) = _
  exact congrArg
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ))) ((t + a) / ℓ)) hd

theorem mfderiv_loopCoverS (ℓ a : ℝ) (x : sphereCylinder) (v : TangentSpace IC x) :
    mfderiv IC IC (loopCoverS ℓ a) x v =
      (v.1, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCoverS ℓ a) x.2 v.2) := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) (id : S2 → S2) x.1 := mdifferentiableAt_id
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCoverS ℓ a) x.2 :=
    (circleCoverS_contMDiff ℓ a).mdifferentiableAt (by decide)
  have := mfderiv_prodMap (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (J := 𝓡 2) (J' := 𝓘(ℝ, ℝ))
    (p := x) h1 h2
  change mfderiv IC IC (Prod.map id (circleCoverS ℓ a)) x v = _
  rw [this]
  simp [mfderiv_id]
  rfl

theorem circleCoverS_inner (ℓ a : ℝ) (hℓ : 0 < ℓ) (t : ℝ)
    (u v : TangentSpace 𝓘(ℝ, ℝ) t) :
    (scaleMetric (ℓ ^ 2) (pow_pos hℓ 2) AddCircle.flatMetric).inner (circleCoverS ℓ a t)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCoverS ℓ a) t u)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCoverS ℓ a) t v) =
        (gR1).inner t u v := by
  rw [mfderiv_circleCoverS, mfderiv_circleCoverS]
  change (scaleMetric (ℓ ^ 2) (pow_pos hℓ 2) AddCircle.flatMetric).inner
    ((((t + a) / ℓ : ℝ)) : AddCircle (1 : ℝ)) _ _ = _
  rw [scaleMetric_inner]
  have h := AddCircle.flatMetric_inner_mfderiv_coe ((t + a) / ℓ) (ℓ⁻¹ * realOfTangent u)
    (ℓ⁻¹ * realOfTangent v)
  rw [DifferentialGeometry.euclideanMetric_inner, h]
  change ℓ ^ 2 * (ℓ⁻¹ * realOfTangent u * (ℓ⁻¹ * realOfTangent v)) =
    inner ℝ (realOfTangent u) (realOfTangent v)
  rw [real_inner_comm, real_inner_eq_re_inner]
  simp
  field_simp

theorem loopCoverS_inner (ℓ a : ℝ) (hℓ : 0 < ℓ) (x : sphereCylinder)
    (v w : TangentSpace IC x) :
    (loopMetric ℓ hℓ).inner (loopCoverS ℓ a x)
      (mfderiv IC IC (loopCoverS ℓ a) x v)
      (mfderiv IC IC (loopCoverS ℓ a) x w) = slimSphereMetric.inner x v w := by
  have hp : ∀ (y : SphereLoop) (u b : TangentSpace IC y),
      (loopMetric ℓ hℓ).inner y u b =
        (gS2).inner y.1 u.1 b.1 +
          (scaleMetric (ℓ ^ 2) (pow_pos hℓ 2) AddCircle.flatMetric).inner y.2 u.2 b.2 :=
    fun y u b => SmoothRiemannianMetric.prod_inner _ _ y u b
  have hq : ∀ (u b : TangentSpace IC x), slimSphereMetric.inner x u b =
      (gS2).inner x.1 u.1 b.1 +
        (gR1).inner x.2 u.2 b.2 :=
    fun u b => SmoothRiemannianMetric.prod_inner _ _ x u b
  rw [hq, hp, mfderiv_loopCoverS, mfderiv_loopCoverS]
  congr 1
  exact circleCoverS_inner ℓ a hℓ x.2 v.2 w.2

theorem mfderiv_circleCoverS_injective (ℓ a : ℝ) (hℓ : 0 < ℓ) (t : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCoverS ℓ a) t) := by
  intro u b hub
  rw [mfderiv_circleCoverS, mfderiv_circleCoverS] at hub
  have h3 := (AddCircle.bijective_mfderiv_coe ((t + a) / ℓ)).1 hub
  have h4 : ℓ⁻¹ * realOfTangent u = ℓ⁻¹ * realOfTangent b := h3
  have h5 : realOfTangent u = realOfTangent b :=
    mul_left_cancel₀ (inv_ne_zero hℓ.ne') h4
  exact h5

theorem loopCoverS_isLocalDiffeomorph (ℓ a : ℝ) (hℓ : 0 < ℓ) :
    IsLocalDiffeomorph IC IC ∞ (loopCoverS ℓ a) := by
  refine DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv _
    (loopCoverS_contMDiff ℓ a) (fun x v w hvw => ?_) rfl
  rw [mfderiv_loopCoverS, mfderiv_loopCoverS] at hvw
  obtain ⟨h1, h2⟩ := Prod.mk.inj hvw
  exact Prod.ext h1 (mfderiv_circleCoverS_injective ℓ a hℓ x.2 h2)

theorem loopCoverS_isCoveringMap (ℓ a : ℝ) (hℓ : 0 < ℓ) :
    IsCoveringMap (loopCoverS ℓ a) ∧ Function.Surjective (loopCoverS ℓ a) :=
  isCoveringMap_of_isLocalIsometry slimSphereMetric (loopMetric ℓ hℓ)
    cylinderMetricComplete (loopCoverS_isLocalDiffeomorph ℓ a hℓ)
    (loopCoverS_inner ℓ a hℓ)

theorem loopCoverS_eq_iff {ℓ : ℝ} (a : ℝ) (hℓ : 0 < ℓ) {x y : sphereCylinder} :
    loopCoverS ℓ a x = loopCoverS ℓ a y ↔ x.1 = y.1 ∧ ∃ n : ℤ, y.2 = x.2 + n * ℓ := by
  change (x.1, circleCoverS ℓ a x.2) = (y.1, circleCoverS ℓ a y.2) ↔ _
  rw [Prod.mk.injEq]
  refine and_congr_right fun _ => ?_
  change (((x.2 + a) / ℓ : ℝ) : AddCircle (1 : ℝ)) = (((y.2 + a) / ℓ : ℝ) : AddCircle (1 : ℝ)) ↔ _
  rw [DifferentialGeometry.Geometry.Exponential.Flat.addCircle_coe_eq_coe_iff]
  refine exists_congr fun n => ?_
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    field_simp
    ring

theorem localPull_loopMetricS (ℓ a : ℝ) (hℓ : 0 < ℓ) :
    localPullMetric (loopMetric ℓ hℓ) (loopCoverS ℓ a)
      (loopCoverS_isLocalDiffeomorph ℓ a hℓ) = slimSphereMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner]
  exact loopCoverS_inner ℓ a hℓ x v w

theorem loopDist_le_cylS (ℓ a : ℝ) (hℓ : 0 < ℓ) (x y : sphereCylinder) :
    loopDist ℓ hℓ (loopCoverS ℓ a x) (loopCoverS ℓ a y) ≤ dist x y := by
  have h := Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph slimSphereMetric
    (loopMetric ℓ hℓ) (loopCoverS ℓ a) (loopCoverS_isLocalDiffeomorph ℓ a hℓ)
    (c := 1) one_pos (fun x v => by rw [loopCoverS_inner, one_mul]) x y
  rw [Real.sqrt_one, _root_.ENNReal.ofReal_one, one_mul, cyl_edist] at h
  exact ENNReal.toReal_le_of_le_ofReal dist_nonneg h


theorem loopDist_eq_iInf (ℓ a : ℝ) (hℓ : 0 < ℓ) (x y : sphereCylinder) :
    loopDist ℓ hℓ (loopCoverS ℓ a x) (loopCoverS ℓ a y) =
      ⨅ y' : {y' : sphereCylinder // loopCoverS ℓ a y' = loopCoverS ℓ a y},
        dist x y'.val := by
  have hbdd : BddBelow (Set.range fun y' :
      {y' : sphereCylinder // loopCoverS ℓ a y' = loopCoverS ℓ a y} =>
      dist x y'.val) :=
    ⟨0, by rintro _ ⟨y', rfl⟩; exact dist_nonneg⟩
  have hne : Nonempty {y' : sphereCylinder //
      loopCoverS ℓ a y' = loopCoverS ℓ a y} := ⟨⟨y, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine @le_ciInf ℝ {y' : sphereCylinder //
        loopCoverS ℓ a y' = loopCoverS ℓ a y} _ hne _ _ ?_
    intro y'
    simpa only [y'.property] using loopDist_le_cylS ℓ a hℓ x y'.val
  · have h := le_edistOf_of_coveringMap_localPullMetric slimSphereMetric (loopMetric ℓ hℓ)
      (loopCoverS_isLocalDiffeomorph ℓ a hℓ)
      (loopCoverS_isCoveringMap ℓ a hℓ).1 (localPull_loopMetricS ℓ a hℓ)
      (r := ENNReal.ofReal (⨅ y' : {y' : sphereCylinder //
        loopCoverS ℓ a y' = loopCoverS ℓ a y}, dist x y'.val))
      x (loopCoverS ℓ a y) (fun x' hx' => by
        rw [cyl_edist]
        exact ENNReal.ofReal_le_ofReal (ciInf_le hbdd ⟨x', hx'⟩))
    have hfin := riemannianEDistOf_ne_top (loopMetric ℓ hℓ)
      (loopCoverS ℓ a x) (loopCoverS ℓ a y)
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h

theorem loopDist_eq_iInf_round (ℓ a : ℝ) (hℓ : 0 < ℓ) (x y : sphereCylinder) :
    loopDist ℓ hℓ (loopCoverS ℓ a x) (loopCoverS ℓ a y) =
      ⨅ n : ℤ, Real.sqrt (sphereDist x.1 y.1 ^ 2 + (x.2 - y.2 - n * ℓ) ^ 2) := by
  have hdistX : ∀ x y : sphereCylinder, dist x y =
      Real.sqrt (sphereDist x.1 y.1 ^ 2 + (x.2 - y.2) ^ 2) := by
    intro x y
    rw [← Real.sqrt_sq (dist_nonneg (x := x) (y := y)), cyl_sq_dist]
    congr 1
    ring
  have hcover : ∀ x y : sphereCylinder, loopCoverS ℓ a x = loopCoverS ℓ a y ↔
      x.1 = y.1 ∧ ∃ n : ℤ, y.2 = x.2 + n * ℓ := fun x y => loopCoverS_eq_iff a hℓ
  have hdist : ∀ x y : sphereCylinder,
      loopDist ℓ hℓ (loopCoverS ℓ a x) (loopCoverS ℓ a y) =
        ⨅ y' : {y' : sphereCylinder //
          loopCoverS ℓ a y' = loopCoverS ℓ a y}, dist x y'.val :=
    loopDist_eq_iInf ℓ a hℓ
  have h := dist_eq_iInf_of_covering_cylinder (l := ℓ)
    (dZ := sphereDist) (dY := loopDist ℓ hℓ)
    (fst := Prod.fst) (snd := Prod.snd) (mk := Prod.mk) (cover := loopCoverS ℓ a)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) hdistX hcover hdist x y
  simpa only [Prod.fst, Prod.snd] using h

theorem loopDist_eq_cylS_of_round (ℓ a : ℝ) (hℓ : 0 < ℓ) (x y : sphereCylinder) :
    loopDist ℓ hℓ (loopCoverS ℓ a x) (loopCoverS ℓ a y) =
      dist x (y.1, y.2 + round ((x.2 - y.2) / ℓ) * ℓ) := by
  rw [loopDist_eq_iInf_round ℓ a hℓ x y]
  have hbdd : BddBelow (Set.range fun n : ℤ =>
      Real.sqrt (sphereDist x.1 y.1 ^ 2 + (x.2 - y.2 - n * ℓ) ^ 2)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact Real.sqrt_nonneg _⟩
  have h0 : (⨅ n : ℤ, Real.sqrt (sphereDist x.1 y.1 ^ 2 +
      (x.2 - y.2 - n * ℓ) ^ 2)) =
      Real.sqrt (sphereDist x.1 y.1 ^ 2 +
        (x.2 - y.2 - round ((x.2 - y.2) / ℓ) * ℓ) ^ 2) := by
    refine le_antisymm ?_ ?_
    · simpa using ciInf_le hbdd (round ((x.2 - y.2) / ℓ))
    · refine le_ciInf fun n => ?_
      refine Real.sqrt_le_sqrt ?_
      exact add_le_add (le_refl _) (AddCircle.sq_sub_round_le hℓ x.2 y.2 n)
  rw [h0]
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) dist_nonneg).mp
  rw [Real.sq_sqrt (by positivity), cyl_sq_dist]
  ring

theorem loopDist_eq_cylS_of_close (ℓ a : ℝ) (hℓ : 0 < ℓ) (x y : sphereCylinder)
    (hxy : |x.2 - y.2| ≤ ℓ / 2) :
    loopDist ℓ hℓ (loopCoverS ℓ a x) (loopCoverS ℓ a y) = dist x y := by
  rw [loopDist_eq_iInf_round ℓ a hℓ x y]
  have hmin : ∀ n : ℤ, (x.2 - y.2) ^ 2 ≤ (x.2 - y.2 - n * ℓ) ^ 2 :=
    fun n => DifferentialGeometry.Analysis.sq_le_sq_sub_int_mul ℓ (x.2 - y.2) hℓ hxy n
  have hbdd : BddBelow (Set.range fun n : ℤ =>
      Real.sqrt (sphereDist x.1 y.1 ^ 2 + (x.2 - y.2 - n * ℓ) ^ 2)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact Real.sqrt_nonneg _⟩
  have h0 : (⨅ n : ℤ, Real.sqrt (sphereDist x.1 y.1 ^ 2 +
      (x.2 - y.2 - n * ℓ) ^ 2)) =
      Real.sqrt (sphereDist x.1 y.1 ^ 2 + (x.2 - y.2) ^ 2) := by
    refine le_antisymm ?_ ?_
    · simpa using ciInf_le hbdd 0
    refine le_ciInf fun n => ?_
    refine Real.sqrt_le_sqrt ?_
    exact add_le_add (le_refl _) (hmin n)
  rw [h0]
  rw [show sphereDist x.1 y.1 ^ 2 + (x.2 - y.2) ^ 2 = dist x y ^ 2 by
    rw [cyl_sq_dist]
    ring]
  exact Real.sqrt_sq dist_nonneg

theorem loopMetric_sectional (ℓ : ℝ) (hℓ : 0 < ℓ) (y : SphereLoop) :
    SectionalBoundedBelowAt (loopMetric ℓ hℓ) y 0 := by
  obtain ⟨x, rfl⟩ := (loopCoverS_isCoveringMap ℓ 0 hℓ).2 y
  intro v w
  let D := (loopCoverS_isLocalDiffeomorph ℓ 0 hℓ).mfderivToContinuousLinearEquiv
    (by decide) x
  obtain ⟨v', rfl⟩ : ∃ v', D v' = v := ⟨D.symm v, D.apply_symm_apply v⟩
  obtain ⟨w', rfl⟩ : ∃ w', D w' = w := ⟨D.symm w, D.apply_symm_apply w⟩
  have h := slimSphereMetric_sectional_nonneg x v' w'
  have hr := Curvature.metricRm04StandardAt_localPullMetric (loopMetric ℓ hℓ)
    (loopCoverS ℓ 0) (loopCoverS_isLocalDiffeomorph ℓ 0 hℓ) x v' w' w' v'
  rw [localPull_loopMetricS] at hr
  rw [zero_mul] at h ⊢
  exact hr ▸ h

theorem exists_loop_curvature_bounds (K : ℕ) :
    ∃ A : ℝ, ∀ (ℓ : ℝ) (hℓ : 0 < ℓ), ∀ k ≤ K, ∀ y : SphereLoop,
      curvDerivNorm k (loopMetric ℓ hℓ) y ≤ A := by
  obtain ⟨A, hA⟩ := exists_slimSphere_curvature_bounds K
  refine ⟨A, fun ℓ hℓ k hk y => ?_⟩
  obtain ⟨x, rfl⟩ := (loopCoverS_isCoveringMap ℓ 0 hℓ).2 y
  have h := curvDerivNorm_localPullMetric (loopMetric ℓ hℓ) (loopCoverS ℓ 0)
    (loopCoverS_isLocalDiffeomorph ℓ 0 hℓ) k x
  rw [localPull_loopMetricS] at h
  rw [← h]
  exact hA k hk x

theorem loopVolume_ge_cyl (ℓ a : ℝ) (hℓ : 0 < ℓ) {ε : ℝ} (hε : 0 < ε) (h2 : 2 * ε ≤ ℓ)
    (z : S2) :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure IC sphereCylinder slimSphereMetric
        (Metric.ball ((z, 0) : sphereCylinder) ε) ≤
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure IC SphereLoop (loopMetric ℓ hℓ)
        {y | riemannianEDistOf (loopMetric ℓ hℓ) (loopCoverS ℓ a (z, 0)) y <
          ENNReal.ofReal ε} := by
  let _ : MeasurableSpace sphereCylinder := borel _
  have _ : BorelSpace sphereCylinder := ⟨rfl⟩
  set U : Set sphereCylinder := Metric.ball ((z, 0) : sphereCylinder) ε with hU
  have hf1 : IsLocalDiffeomorphOn IC IC 1 (loopCoverS ℓ a) U :=
    (DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_one_of_top
      (loopCoverS_isLocalDiffeomorph ℓ a hℓ)).isLocalDiffeomorphOn U
  have hnear : ∀ x ∈ U, |x.2| < ε := fun x hx => by
    have h1 := cyl_snd_le_dist x (z, 0)
    have h2 : dist x (z, 0) < ε := hx
    exact lt_of_le_of_lt (by simpa only [sub_zero] using h1) h2
  have hinj : Set.InjOn (loopCoverS ℓ a) U := by
    intro x hx y hy hxy
    obtain ⟨h1, n, hn⟩ := (loopCoverS_eq_iff a hℓ).mp hxy
    have hxn := hnear x hx
    have hyn := hnear y hy
    have hnl : |(n : ℝ) * ℓ| < ℓ := by
      have : (n : ℝ) * ℓ = y.2 - x.2 := by linarith only [hn]
      rw [this]
      calc |y.2 - x.2| ≤ |y.2| + |x.2| := abs_sub _ _
        _ < ε + ε := add_lt_add hyn hxn
        _ ≤ ℓ := by simpa only [two_mul] using h2
    have hn0 : n = 0 := by
      by_contra hne
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
        exact_mod_cast this
      rw [abs_mul, abs_of_pos hℓ] at hnl
      have hmul : ℓ ≤ |(n : ℝ)| * ℓ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hn1 hℓ.le
      exact (not_lt_of_ge hmul) hnl
    subst hn0
    exact Prod.ext h1 (by simpa only [Int.cast_zero, zero_mul, add_zero] using hn.symm)
  obtain ⟨Φ, hs, ht, hΦ⟩ := hf1.exists_partialDiffeomorph_of_injOn Metric.isOpen_ball
    ⟨(z, 0), mem_ball_self hε⟩ hinj
  have hmet : ∀ x ∈ Φ.source, ∀ v w : TangentSpace IC x, slimSphereMetric.inner x v w =
      (loopMetric ℓ hℓ).inner (Φ.toPartialEquiv x) (mfderiv IC IC Φ.toPartialEquiv x v)
        (mfderiv IC IC Φ.toPartialEquiv x w) := by
    intro x _ v w
    have hfun : (Φ.toPartialEquiv : sphereCylinder → SphereLoop) = loopCoverS ℓ a := hΦ
    rw [hfun]
    exact (loopCoverS_inner ℓ a hℓ x v w).symm
  have hvol := Analysis.Integration.Measure.riemannianVolumeMeasure_image_of_partialIsometry
    slimSphereMetric (loopMetric ℓ hℓ) Φ hmet (A := U) Metric.isOpen_ball.measurableSet
    (by rw [hs])
  have hfun : (Φ.toPartialEquiv : sphereCylinder → SphereLoop) = loopCoverS ℓ a := hΦ
  rw [hfun] at hvol
  rw [hvol]
  refine MeasureTheory.measure_mono ?_
  rintro _ ⟨x, hx, rfl⟩
  have hd := loopDist_le_cylS ℓ a hℓ x (z, 0)
  change riemannianEDistOf (loopMetric ℓ hℓ) (loopCoverS ℓ a (z, 0))
    (loopCoverS ℓ a x) < ENNReal.ofReal ε
  have hx' : dist x (z, 0) < ε := hx
  rw [riemannianEDistOf_comm]
  have hne := riemannianEDistOf_ne_top (loopMetric ℓ hℓ) (loopCoverS ℓ a x)
    (loopCoverS ℓ a (z, 0))
  rw [← ENNReal.ofReal_toReal hne]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (lt_of_le_of_lt hd hx')

theorem exists_loop_volume {ε : ℝ} (hε : 0 < ε) (z : S2) :
    ∃ w : ℝ, 0 < w ∧ ∀ (ℓ a : ℝ) (hℓ : 0 < ℓ), 2 * ε ≤ ℓ →
      ENNReal.ofReal w ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure IC SphereLoop (loopMetric ℓ hℓ)
          {y | riemannianEDistOf (loopMetric ℓ hℓ) (loopCoverS ℓ a (z, 0)) y <
            ENNReal.ofReal ε} := by
  have hpos : MeasureTheory.Measure.IsOpenPosMeasure
      (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure IC sphereCylinder slimSphereMetric) :=
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isOpenPosMeasure slimSphereMetric
  have h0 : 0 < Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure IC sphereCylinder slimSphereMetric
      (Metric.ball ((z, 0) : sphereCylinder) ε) :=
    Metric.isOpen_ball.measure_pos _ ⟨(z, 0), mem_ball_self hε⟩
  obtain ⟨w, hw, hwμ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h0
  refine ⟨(w : ℝ), by exact_mod_cast hw, fun ℓ a hℓ h2 => ?_⟩
  exact (by simpa using hwμ.le : ENNReal.ofReal (w : ℝ) ≤ _).trans
    (loopVolume_ge_cyl ℓ a hℓ hε h2 z)

end DifferentialGeometry.Geometry.Collapse
