module

public import DifferentialGeometry.Geometry.Geodesic.Naturality.LocalIsometry.Rigidity
public import DifferentialGeometry.Geometry.Metric.Cylinder.IsometryExtension
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ModelCover
public import DifferentialGeometry.Analysis.Integration.Measure.ExponentialTail
public import DifferentialGeometry.Geometry.Measure.ProductFubini
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ShrinkerMass
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialSplitting
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Group.Subgroup.Actions
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Metric
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry

section NormalizedShrinkerMass

open MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped ENNReal

local notation "CylI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

local instance modelMassMeasurableM : MeasurableSpace M := borel M
private local instance modelMassBorelM : BorelSpace M := ⟨rfl⟩
local instance modelMassMeasurableS2 : MeasurableSpace S2 := borel S2
private local instance modelMassBorelS2 : BorelSpace S2 := ⟨rfl⟩

theorem normalizedShrinkerMass_prod_real
    (h : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : Measurable f)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    normalizedShrinkerMass (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ)
        (h.prod (euclideanMetric (E := ℝ))) (fun z => f z.1 + φ z.2) =
      ENNReal.ofReal ((4 * Real.pi) ^ (-(Module.finrank ℝ (E × ℝ) : ℝ) / 2)) *
        ((∫⁻ x, ENNReal.ofReal (Real.exp (-f x)) ∂riemannianVolumeMeasure (I := I) (M := M) h) *
          ∫⁻ t, ENNReal.ofReal (Real.exp (-φ t)) ∂(volume : Measure ℝ)) := by
  rw [normalizedShrinkerMass_eq_const_mul_lintegral]
  have hsplit : (fun z : M × ℝ => ENNReal.ofReal (Real.exp (-(f z.1 + φ z.2))))
      = fun z : M × ℝ =>
          ENNReal.ofReal (Real.exp (-f z.1)) * ENNReal.ofReal (Real.exp (-φ z.2)) := by
    funext z
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 1
    ring_nf
  rw [hsplit, lintegral_riemannianVolumeMeasure_prod_real (h := h)
      (A := fun x => ENNReal.ofReal (Real.exp (-f x)))
      (B := fun t => ENNReal.ofReal (Real.exp (-φ t)))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hf.neg))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hφ.neg))]

theorem normalizedShrinkerMass_roundThreeCylinderShrinker :
    normalizedShrinkerMass (I := CylI) (M := S2 × ℝ)
      roundThreeCylinderShrinkerMetric
      (fun x : S2 × ℝ => roundThreeCylinderShrinkerPotential x) =
    ENNReal.ofReal (2 * Real.exp (-1)) := by
  have hpot : (fun z : S2 × ℝ => roundTwoSphereShrinkerPotential z.1 + gaussianPotential z.2) =
      fun z : S2 × ℝ => roundThreeCylinderShrinkerPotential z := by
    funext z
    rw [roundThreeCylinderShrinkerPotential_apply, roundTwoSphereShrinkerPotential_apply,
      gaussianPotential_apply, Real.norm_eq_abs, sq_abs]
  rw [← hpot, roundThreeCylinderShrinkerMetric,
    normalizedShrinkerMass_prod_real (I := 𝓡 2) (M := S2)
      (h := roundTwoSphereShrinkerMetric)
      (f := fun x => roundTwoSphereShrinkerPotential x) (φ := gaussianPotential)
      (by
        convert (measurable_const : Measurable (fun _ : S2 => (1 : ℝ))) using 1
        funext x
        exact roundTwoSphereShrinkerPotential_apply x)
      (by
        convert (measurable_id.pow_const 2).div_const (4 : ℝ) using 1
        funext t
        rw [gaussianPotential_apply, Real.norm_eq_abs, sq_abs]
        rfl)]
  rw [lintegral_congr (fun x => by rw [roundTwoSphereShrinkerPotential_apply]),
    lintegral_const, riemannianVolumeMeasure_roundTwoSphereShrinkerMetric_univ_eq,
    lintegral_congr (fun t => by rw [gaussianPotential_apply, Real.norm_eq_abs, sq_abs]),
    lintegral_exp_neg_sq_div_four]
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 by
    simp [Module.finrank_prod]]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg (-1)),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg (-1)) (by positivity : (0:ℝ) ≤ 8 * Real.pi)),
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
  rw [neg_div, Real.rpow_neg ha.le]
  rw [show (4 * Real.pi) ^ ((↑(3:ℕ) : ℝ) / 2) = 8 * Real.pi * Real.sqrt Real.pi by
    simpa only [Nat.cast_ofNat] using h32]
  have hs : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hne : 8 * Real.pi * Real.sqrt Real.pi ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos) hs)
  calc
    (8 * Real.pi * Real.sqrt Real.pi)⁻¹ *
        (Real.exp (-1) * (8 * Real.pi) * (2 * Real.sqrt Real.pi)) =
        (8 * Real.pi * Real.sqrt Real.pi)⁻¹ *
          ((8 * Real.pi * Real.sqrt Real.pi) * (2 * Real.exp (-1))) := by
      congr 1
      ring
    _ = 2 * Real.exp (-1) := by
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end NormalizedShrinkerMass

private theorem tangent_cast_equiv_inner
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    {z z' : M} (h : z = z') (D : V ≃L[Real] TangentSpace I z) (v w : V) :
    g.inner z (D v) (D w) = g.inner z' ((h ▸ D) v) ((h ▸ D) w) := by
  cases h
  rfl

private theorem tangent_cast_equiv_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    {z z' : M} (h : z = z') (D : V ≃L[Real] TangentSpace I z) (v : V) :
    D v = (h ▸ D) v := by
  cases h
  rfl

private theorem roundThreeCylinderShrinkerMetric_eq_product :
    roundThreeCylinderShrinkerMetric =
      (scaleMetric 2 (by norm_num)
        (roundMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))).prod
        (euclideanMetric (E := Real)) := by
  have hs : roundTwoSphereShrinkerMetric =
      scaleMetric 2 (by norm_num)
        (roundMetric (E := EuclideanSpace Real (Fin 3)) (n := 2)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [roundTwoSphereShrinkerMetric, roundSphereShrinkerMetric, scaleMetric_inner,
      roundSphereShrinkerRadius_sq (by decide : 2 ≤ 2)]
    norm_num
  rw [roundThreeCylinderShrinkerMetric, hs]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

private theorem solitonModelCovering_cylinder_hessian
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {p : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → M}
    (hp : solitonModelCovering roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential g f p)
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
    (u v : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) x) :
    (1 / 2 : Real) * (u.2 * v.2) = Operator.hessFun (I := I) g f (p x)
      (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) I p x u)
      (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) I p x v) := by
  have hh := Operator.hessFun_localPull g p
    (solitonModelCovering_isLocalDiffeomorph hp) f x u v
  rw [← solitonModelCovering_metric_eq_localPull hp] at hh
  have hf : (f : M → Real) ∘ p = roundThreeCylinderShrinkerPotential :=
    (funext (solitonModelCovering_potential hp)).symm
  rw [hf, roundThreeCylinderShrinkerPotential_hessian] at hh
  change (1 / 2 : Real) * (v.2 * u.2) = _ at hh
  simpa only [mul_comm] using hh

theorem exists_coveringDeckGroup_apply_eq_of_solitonModelCovering_roundThreeCylinder
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {p : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → M}
    (hcover : solitonModelCovering roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential g f p)
    {x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real} (hxy : p x = p y) :
    ∃ gamma : coveringDeckGroup p, gamma.1 x = y := by
  let _ : PreconnectedSpace (sphere (0 : EuclideanSpace Real (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1)
  have hp := solitonModelCovering_isLocalDiffeomorph hcover
  let D (z : sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :=
    hp.mfderivToContinuousLinearEquiv (by simp) z
  let Dy : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) y ≃L[Real] TangentSpace I (p x) :=
    hxy.symm ▸ D y
  let L := (D x).trans Dy.symm
  have hD (v) : D y (L v) = D x v :=
    (tangent_cast_equiv_apply hxy.symm (D y) (L v)).trans (Dy.apply_symm_apply _)
  have hL : ∀ u v,
      roundThreeCylinderShrinkerMetric.inner y (L u) (L v) =
        roundThreeCylinderShrinkerMetric.inner x u v := by
    intro u v
    calc
      roundThreeCylinderShrinkerMetric.inner y (L u) (L v) =
          g.inner (p y) (D y (L u)) (D y (L v)) :=
        solitonModelCovering_metric hcover y (L u) (L v)
      _ = g.inner (p x) (Dy (L u)) (Dy (L v)) :=
        tangent_cast_equiv_inner g hxy.symm (D y) (L u) (L v)
      _ = g.inner (p x) (D x u) (D x v) :=
        congrArg₂ (fun a b : TangentSpace I (p x) => g.inner (p x) a b)
          (Dy.apply_symm_apply (D x u)) (Dy.apply_symm_apply (D x v))
      _ = roundThreeCylinderShrinkerMetric.inner x u v :=
        (solitonModelCovering_metric hcover x u v).symm
  have hsnd : ∀ u v, (L u).2 * (L v).2 = u.2 * v.2 := by
    intro u v
    have hx := solitonModelCovering_cylinder_hessian hcover x u v
    have hy := solitonModelCovering_cylinder_hessian hcover y (L u) (L v)
    change (1 / 2 : Real) * ((L u).2 * (L v).2) =
      Operator.hessFun (I := I) g f (p y) (D y (L u)) (D y (L v)) at hy
    erw [hD, hD, ← hxy] at hy
    change (1 / 2 : Real) * (u.2 * v.2) =
      Operator.hessFun (I := I) g f (p x) (D x u) (D x v) at hx
    exact (mul_left_cancel₀ (by norm_num : (1 / 2 : Real) ≠ 0)) (hy.trans hx.symm)
  obtain ⟨Φ, hΦ, hdΦ, hΦmetric⟩ := exists_diffeomorph_of_round_cylinder_tangent_isometry_preserving_vertical
    2 (by norm_num) x y L (by
      simpa only [← roundThreeCylinderShrinkerMetric_eq_product] using hL) hsnd
  have hΦmetric' : ∀ z u v,
      roundThreeCylinderShrinkerMetric.inner (Φ z)
        (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) ((𝓡 2).prod 𝓘(Real, Real)) Φ z u)
        (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) ((𝓡 2).prod 𝓘(Real, Real)) Φ z v) =
      roundThreeCylinderShrinkerMetric.inner z u v := by
    simpa only [← roundThreeCylinderShrinkerMetric_eq_product] using hΦmetric
  have hcomp : p ∘ Φ = p := by
    apply Riemannian.localIso_rigid roundThreeCylinderShrinkerMetric g
      (isLocalDiffeomorph_comp hp Φ.isLocalDiffeomorph) hp (p := x)
    · intro z u v
      rw [mfderiv_comp_apply z (hp.contMDiff.mdifferentiableAt (by simp))
        (Φ.contMDiff.mdifferentiableAt (by simp)),
        mfderiv_comp_apply z (hp.contMDiff.mdifferentiableAt (by simp))
        (Φ.contMDiff.mdifferentiableAt (by simp))]
      exact (hΦmetric' z u v).symm.trans (solitonModelCovering_metric hcover (Φ z) _ _)
    · exact solitonModelCovering_metric hcover
    · exact (congrArg p hΦ).trans hxy.symm
    · ext v
      rw [mfderiv_comp_apply x (hp.contMDiff.mdifferentiableAt (by simp))
        (Φ.contMDiff.mdifferentiableAt (by simp)), hΦ]
      erw [hdΦ]
      exact hD v
  exact ⟨⟨Φ.toEquiv, Φ.contMDiff.continuous, Φ.symm.contMDiff.continuous, congrFun hcomp⟩, hΦ⟩

theorem solitonModelCovering_roundThreeCylinder_isQuotientCoveringMap
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {p : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → M}
    (hcover : solitonModelCovering roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential g f p) :
    IsQuotientCoveringMap p (coveringDeckGroup p) := by
  let _ : PreconnectedSpace (sphere (0 : EuclideanSpace Real (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1)
  exact isQuotientCoveringMap_coveringDeckGroup_of_fiber_transitive
    (solitonModelCovering_isCoveringMap hcover) (solitonModelCovering_surjective hcover)
    (fun hxy => exists_coveringDeckGroup_apply_eq_of_solitonModelCovering_roundThreeCylinder hcover hxy.symm)

end DifferentialGeometry.Geometry
