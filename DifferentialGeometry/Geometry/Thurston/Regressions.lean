module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
public import DifferentialGeometry.Geometry.Metric.CurveSpeed
public import DifferentialGeometry.Geometry.Thurston.Descent
public import Mathlib.Topology.Compactness.LocallyCompact
public import DifferentialGeometry.Geometry.Thurston.Homogeneous
public import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
public import DifferentialGeometry.Geometry.Thurston.Models.CoordinateMetrics
public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismRawRecognition
public import DifferentialGeometry.Geometry.Thurston.Transport
public import DifferentialGeometry.Geometry.Thurston.ModelAtlas.LocalPullback
public import DifferentialGeometry.Geometry.Metric.Completeness.OpenSubset
public import DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype
public import DifferentialGeometry.Analysis.Integration.Measure.AddHaar.HalfSpace
public import DifferentialGeometry.Analysis.InnerProductSpace.Elementary
public import DifferentialGeometry.Topology.Manifold.AffineAction
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Bases
public import DifferentialGeometry.Geometry.Thurston.QuaternionHopf
public import DifferentialGeometry.Topology.Ehresmann.CircleBundleTrivialization
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawGraphPresentationLiftAlong
public import DifferentialGeometry.Topology.ThreeManifold.SphericalSpaceForm.QuaternionCircleBundle
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry Bundle
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry

local notation "E3" => EuclideanSpace ℝ (Fin 3)

@[ext]
structure TorusLattice where
  shift : Fin 3 → ℤ

namespace TorusLattice

instance : Mul TorusLattice := ⟨fun a b => ⟨a.shift + b.shift⟩⟩
instance : One TorusLattice := ⟨⟨0⟩⟩
instance : Inv TorusLattice := ⟨fun a => ⟨-a.shift⟩⟩

@[simp] theorem mul_shift (a b : TorusLattice) : (a * b).shift = a.shift + b.shift := rfl
@[simp] theorem one_shift : (1 : TorusLattice).shift = 0 := rfl
@[simp] theorem inv_shift (a : TorusLattice) : a⁻¹.shift = -a.shift := rfl

instance : Group TorusLattice :=
  Group.ofLeftAxioms (fun a b c => by ext1; simp [add_assoc]) (fun a => by ext1; simp)
    (fun a => by ext1; simp)

def translationPart (γ : TorusLattice) : E3 := WithLp.toLp 2 fun i => (γ.shift i : ℝ)

@[simp] theorem translationPart_apply (γ : TorusLattice) (i : Fin 3) :
    γ.translationPart i = γ.shift i := rfl

theorem translationPart_mul (a b : TorusLattice) :
    (a * b).translationPart = a.translationPart + b.translationPart := by
  ext i
  simp

instance : MulAction TorusLattice E3 where
  smul γ x := x + γ.translationPart
  one_smul x := by
    change x + (1 : TorusLattice).translationPart = x
    ext i
    simp
  mul_smul a b x := by
    change x + (a * b).translationPart = (x + b.translationPart) + a.translationPart
    rw [translationPart_mul]
    abel

theorem smul_def (γ : TorusLattice) (x : E3) :
    γ • x = LinearIsometryEquiv.refl ℝ E3 x + γ.translationPart :=
  rfl

protected theorem smul_apply (γ : TorusLattice) (x : E3) (i : Fin 3) :
    (γ • x) i = x i + γ.shift i :=
  rfl

theorem eq_one_of_smul_eq (γ : TorusLattice) (x : E3) (h : γ • x = x) : γ = 1 := by
  ext1
  funext i
  have hi := congrArg (fun y : E3 => y i) h
  simp only [TorusLattice.smul_apply, add_eq_left, Int.cast_eq_zero] at hi
  exact hi

theorem finite_norm_translationPart_le (R : ℝ) :
    {γ : TorusLattice | ‖γ.translationPart‖ ≤ R}.Finite := by
  let B : ℤ := ⌈R⌉
  refine ((Set.Finite.pi (t := fun _ : Fin 3 => Set.Icc (-B) B)
    (fun _ => Set.finite_Icc _ _)).image TorusLattice.mk).subset ?_
  intro γ hγ
  refine ⟨γ.shift, fun i _ => ?_, rfl⟩
  have hR : ‖γ.translationPart‖ ≤ R := hγ
  have hi : |(γ.shift i : ℝ)| ≤ R := by
    have := PiLp.norm_apply_le γ.translationPart i
    rw [translationPart_apply, Real.norm_eq_abs] at this
    exact this.trans hR
  have hB : R ≤ B := Int.le_ceil R
  obtain ⟨h1, h2⟩ := abs_le.mp hi
  constructor
  · have : ((-B : ℤ) : ℝ) ≤ γ.shift i := by push_cast; linarith
    exact_mod_cast this
  · have : (γ.shift i : ℝ) ≤ (B : ℝ) := by linarith
    exact_mod_cast this

end TorusLattice

instance : ProperlyDiscontinuousSMul TorusLattice E3 :=
  DifferentialGeometry.Topology.Manifold.properlyDiscontinuousSMul_of_affine (fun _ => LinearIsometryEquiv.refl ℝ E3)
    TorusLattice.translationPart TorusLattice.smul_def
    TorusLattice.finite_norm_translationPart_le

instance : ContinuousConstSMul TorusLattice E3 :=
  DifferentialGeometry.Topology.Manifold.continuousConstSMul_of_affine (fun _ => LinearIsometryEquiv.refl ℝ E3)
    TorusLattice.translationPart TorusLattice.smul_def

instance : ContMDiffConstSMul (𝓡 3) ∞ TorusLattice E3 :=
  DifferentialGeometry.Topology.Manifold.contMDiffConstSMul_of_affine (fun _ => LinearIsometryEquiv.refl ℝ E3)
    TorusLattice.translationPart TorusLattice.smul_def

instance : IsCancelSMul TorusLattice E3 :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr TorusLattice.eq_one_of_smul_eq

abbrev TorusThree := MulAction.orbitRel.Quotient TorusLattice E3

def torusFundamentalCube : Set E3 :=
  WithLp.toLp 2 '' Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1

theorem isCompact_torusFundamentalCube : IsCompact torusFundamentalCube :=
  (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

theorem exists_smul_mem_torusFundamentalCube (x : E3) :
    ∃ γ : TorusLattice, γ • x ∈ torusFundamentalCube := by
  let γ : TorusLattice := ⟨fun i => -⌊x i⌋⟩
  refine ⟨γ, WithLp.ofLp (γ • x), fun i _ => ?_, rfl⟩
  change x i + ((-⌊x i⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) 1
  rw [Int.cast_neg, ← sub_eq_add_neg, ← Int.fract]
  exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

theorem image_torusFundamentalCube_eq_univ :
    (Quotient.mk'' : E3 → TorusThree) '' torusFundamentalCube = Set.univ := by
  refine Set.eq_univ_of_forall fun q => ?_
  induction q using Quotient.inductionOn' with
  | h x =>
    obtain ⟨γ, hγ⟩ := exists_smul_mem_torusFundamentalCube x
    exact ⟨γ • x, hγ, MulAction.orbitRel.Quotient.quotient_smul_eq⟩

instance : CompactSpace TorusThree :=
  ⟨image_torusFundamentalCube_eq_univ ▸
    isCompact_torusFundamentalCube.image continuous_quotient_mk'⟩

def torusThreeGeometry : GeometricStructure (𝓡 3) TorusThree :=
  euclideanGeometricStructure.quotientOfCompact TorusLattice
    (euclideanModelMetric_invariant_of_affine (fun _ => LinearIsometryEquiv.refl ℝ E3)
      TorusLattice.translationPart TorusLattice.smul_def)

theorem torusThreeGeometry_model : torusThreeGeometry.model = .euclidean :=
  rfl

theorem torusThreeGeometry_metric :
    torusThreeGeometry.metric = quotientMetric TorusLattice euclideanModelMetric
      (euclideanModelMetric_invariant_of_affine (fun _ => LinearIsometryEquiv.refl ℝ E3)
        TorusLattice.translationPart TorusLattice.smul_def) :=
  rfl

abbrev axisProj (i : Fin 3) : E3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i

def fibreFlipLinear : E3 →L[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![axisProj 0, axisProj 1, -axisProj 2])

theorem fibreFlipLinear_apply (p : E3) :
    fibreFlipLinear p = WithLp.toLp 2 ![p 0, p 1, -p 2] := by
  ext i
  fin_cases i <;> simp [fibreFlipLinear, axisProj]

theorem fibreFlipLinear_involutive (p : E3) : fibreFlipLinear (fibreFlipLinear p) = p := by
  ext i
  fin_cases i <;> simp [fibreFlipLinear_apply]

def fibreFlip : E3 ≃L[ℝ] E3 :=
  ContinuousLinearEquiv.equivOfInverse fibreFlipLinear fibreFlipLinear
    fibreFlipLinear_involutive fibreFlipLinear_involutive

def nilReflection : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := fibreFlip.toDiffeomorph

theorem nilReflection_apply (p : E3) :
    nilReflection p = WithLp.toLp 2 ![p 0, p 1, -p 2] :=
  fibreFlipLinear_apply p

theorem mfderiv_nilReflection (p : E3) :
    mfderiv (𝓡 3) (𝓡 3) nilReflection p = (fibreFlip : E3 →L[ℝ] E3) := by
  rw [mfderiv_eq_fderiv]
  exact fibreFlip.fderiv

theorem det_fderiv_nilReflection (p : E3) :
    LinearMap.det (fderiv ℝ nilReflection p : E3 →ₗ[ℝ] E3) = -1 := by
  have h : fderiv ℝ nilReflection p = (fibreFlip : E3 →L[ℝ] E3) := fibreFlip.fderiv
  rw [h, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, fibreFlip, fibreFlipLinear_apply]

theorem nilReflection_pullback_inner (p v w : E3) :
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (coordinateModelMetric .nil) nilReflection).inner p v w =
      v 0 * w 0 + v 1 * w 1 + (v 2 + p 0 * v 1) * (w 2 + p 0 * w 1) := by
  refine (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner _ _ p v w).trans ?_
  rw [mfderiv_nilReflection]
  refine (coordinateModelMetric_inner .nil _ _ _).trans ?_
  change coordinateInner .nil (fibreFlipLinear p) (fibreFlipLinear v) (fibreFlipLinear w) = _
  simp [coordinateInner, coordinateCoframe, fibreFlipLinear_apply, Fin.sum_univ_three]
  ring

theorem nilReflection_pullback_ne :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (coordinateModelMetric .nil) nilReflection ≠
      coordinateModelMetric .nil := by
  intro h
  have h1 := congrArg (fun g : SmoothRiemannianMetric (𝓡 3) E3 =>
    g.inner (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1)) h
  simp only [nilReflection_pullback_inner, coordinateModelMetric_inner] at h1
  simp [coordinateInner, coordinateCoframe, Fin.sum_univ_three] at h1
  norm_num at h1

theorem nilReflection_hasThurstonAtlas :
    HasThurstonAtlas (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (coordinateModelMetric .nil) nilReflection)
      .nil :=
  (coordinateModelMetric_hasThurstonAtlas CoordinateModel.nil).pullback nilReflection

def nilReflectedGeometry : GeometricStructure (𝓡 3) E3 :=
  (coordinateGeometricStructure .nil (by decide)).pullback nilReflection

theorem nilReflectedGeometry_model : nilReflectedGeometry.model = .nil :=
  rfl

theorem nilReflectedGeometry_metric :
    nilReflectedGeometry.metric =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (coordinateModelMetric .nil) nilReflection :=
  rfl

section Restriction

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

theorem ModelAtlas.restrictOpen {g : SmoothRiemannianMetric I M}
    {h : SmoothRiemannianMetric J N} (hg : ModelAtlas g h) (U : TopologicalSpace.Opens M) :
    ModelAtlas (g.restrictOpen U) h :=
  hg.pullback_of_localDiffeomorph (isLocalDiffeomorph_subtype_val U) fun x v w => by
    rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
    rfl

theorem HasThurstonAtlas.restrictOpen {g : SmoothRiemannianMetric I M} {k : ThurstonModel}
    (hg : HasThurstonAtlas g k) (U : TopologicalSpace.Opens M) :
    HasThurstonAtlas (g.restrictOpen U) k := by
  cases k
  all_goals first
    | exact ModelAtlas.restrictOpen hg U
    | exact (coordinateModelAtlas_iff_actualModelAtlas _ _).mpr
        (ModelAtlas.restrictOpen ((coordinateModelAtlas_iff_actualModelAtlas _ _).mp hg) U)

theorem not_exists_geometricStructure_of_not_complete [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} (hg : ¬ RiemannianMetricComplete g) :
    ¬ ∃ G : GeometricStructure I M, G.metric = g :=
  fun ⟨G, hG⟩ => hg (hG ▸ G.complete)

end Restriction

def modelZAxis : E3 := EuclideanSpace.single 2 1

theorem modelZAxis_ne_zero : modelZAxis ≠ 0 := by
  simp [modelZAxis]

def puncturedModel : TopologicalSpace.Opens E3 := ⟨{0}ᶜ, isOpen_compl_singleton⟩

instance : SigmaCompactSpace puncturedModel :=
  haveI : LocallyCompactSpace puncturedModel := puncturedModel.isOpen.locallyCompactSpace
  inferInstance

theorem exp_smul_modelZAxis_mem (t : ℝ) : Real.exp t • modelZAxis ∈ puncturedModel :=
  smul_ne_zero (Real.exp_ne_zero t) modelZAxis_ne_zero

def puncturedRay (t : ℝ) : puncturedModel := ⟨Real.exp t • modelZAxis, exp_smul_modelZAxis_mem t⟩

theorem puncturedRay_val : Subtype.val ∘ puncturedRay = fun t => Real.exp t • modelZAxis :=
  rfl

theorem contMDiff_puncturedRay : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 puncturedRay := by
  rw [← DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff, puncturedRay_val]
  exact (Real.contDiff_exp.smul contDiff_const).contMDiff

theorem mfderiv_puncturedRay (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) puncturedRay t 1 : E3) = Real.exp t • modelZAxis := by
  have hval : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : puncturedModel → E3)
      (puncturedRay t) :=
    ((contMDiff_subtype_val (I := 𝓡 3) (U := puncturedModel)).contMDiffAt).mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have hray : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) puncturedRay t :=
    (contMDiff_puncturedRay t).mdifferentiableAt (by decide)
  have hcomp := mfderiv_comp_apply t hval hray 1
  rw [mfderiv_subtype_val_apply, puncturedRay_val, mfderiv_eq_fderiv] at hcomp
  rw [← hcomp, ((Real.hasDerivAt_exp t).smul_const modelZAxis).hasFDerivAt.fderiv]
  change (1 : ℝ) • (Real.exp t • modelZAxis) = Real.exp t • modelZAxis
  exact one_smul ℝ _

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem not_complete_restrictOpen_puncturedModel (g : SmoothRiemannianMetric (𝓡 3) E3)
    (hg : ∀ p, g.inner p modelZAxis modelZAxis ≤ 1) :
    ¬ RiemannianMetricComplete (g.restrictOpen puncturedModel) := by
  refine not_riemannianMetricComplete_restrictOpen_of_escaping_ray g puncturedModel
    puncturedRay contMDiff_puncturedRay (fun h => h rfl) ?_ fun t => ?_
  · have h := Real.tendsto_exp_atBot.smul_const modelZAxis
    rw [zero_smul] at h
    exact h
  · rw [SmoothRiemannianMetric.restrictOpen_inner, mfderiv_puncturedRay]
    have h := hg (puncturedRay t : E3)
    have hsc (q : E3) (a : ℝ) (v : TangentSpace (𝓡 3) q) :
        g.inner q (a • v) (a • v) = a * (a * g.inner q v v) := by
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine (hsc _ (Real.exp t) modelZAxis).trans_le ?_
    calc Real.exp t * (Real.exp t * g.inner (puncturedRay t : E3) modelZAxis modelZAxis) =
          Real.exp t ^ 2 * g.inner (puncturedRay t : E3) modelZAxis modelZAxis := by ring
      _ ≤ Real.exp t ^ 2 * 1 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = Real.exp t ^ 2 := mul_one _

theorem coordinateInner_modelZAxis (k : CoordinateModel) (p : E3) :
    coordinateInner k p modelZAxis modelZAxis = 1 := by
  cases k <;> simp [coordinateInner, coordinateCoframe, modelZAxis, Fin.sum_univ_three]

theorem coordinateModel_puncture_rejected (k : CoordinateModel) :
    HasThurstonAtlas ((coordinateModelMetric k).restrictOpen puncturedModel) k.thurstonModel ∧
      ¬ RiemannianMetricComplete ((coordinateModelMetric k).restrictOpen puncturedModel) :=
  ⟨(coordinateModelMetric_hasThurstonAtlas k).restrictOpen puncturedModel,
    not_complete_restrictOpen_puncturedModel _ fun p => by
      rw [coordinateModelMetric_inner, coordinateInner_modelZAxis]⟩

theorem euclideanModel_puncture_rejected :
    HasThurstonAtlas (euclideanModelMetric.restrictOpen puncturedModel) .euclidean ∧
      ¬ RiemannianMetricComplete (euclideanModelMetric.restrictOpen puncturedModel) :=
  ⟨ModelAtlas.restrictOpen (ModelAtlas.refl _) puncturedModel,
    not_complete_restrictOpen_puncturedModel _ fun p => by
      change inner ℝ modelZAxis modelZAxis ≤ 1
      simp [modelZAxis]⟩

theorem no_geometricStructure_puncturedModel (g : SmoothRiemannianMetric (𝓡 3) E3)
    (hg : ∀ p, g.inner p modelZAxis modelZAxis ≤ 1) :
    ¬ ∃ G : GeometricStructure (𝓡 3) puncturedModel, G.metric = g.restrictOpen puncturedModel :=
  not_exists_geometricStructure_of_not_complete (not_complete_restrictOpen_puncturedModel g hg)

section SphericalProduct

open DifferentialGeometry.Geometry.Metric.Product

def neckPole : SpatialNeckSphere := ⟨EuclideanSpace.single 0 1, by simp⟩

def puncturedCylinder : TopologicalSpace.Opens SpatialNeckCylinder :=
  ⟨{(neckPole, 0)}ᶜ, isOpen_compl_singleton⟩

instance : SigmaCompactSpace puncturedCylinder :=
  haveI : LocallyCompactSpace puncturedCylinder := puncturedCylinder.isOpen.locallyCompactSpace
  inferInstance

def cylinderRay (t : ℝ) : puncturedCylinder :=
  ⟨(neckPole, Real.exp t), fun h => Real.exp_ne_zero t (congrArg Prod.snd h)⟩

theorem cylinderRay_val :
    Subtype.val ∘ cylinderRay = fun t => (neckPole, Real.exp t) :=
  rfl

theorem contMDiff_cylinderRay : ContMDiff 𝓘(ℝ, ℝ) SpatialNeckCylinderModel 1 cylinderRay := by
  rw [← DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff, cylinderRay_val]
  exact contMDiff_const.prodMk Real.contDiff_exp.contMDiff

theorem mfderiv_cylinderRay (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel cylinderRay t 1 :
      EuclideanSpace ℝ (Fin 2) × ℝ) = (0, Real.exp t) := by
  have hval : MDifferentiableAt SpatialNeckCylinderModel SpatialNeckCylinderModel
      (Subtype.val : puncturedCylinder → SpatialNeckCylinder) (cylinderRay t) :=
    ((contMDiff_subtype_val (I := SpatialNeckCylinderModel)
      (U := puncturedCylinder)).contMDiffAt).mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have hray : MDifferentiableAt 𝓘(ℝ, ℝ) SpatialNeckCylinderModel cylinderRay t :=
    (contMDiff_cylinderRay t).mdifferentiableAt (by decide)
  have hcomp := mfderiv_comp_apply t hval hray 1
  rw [mfderiv_subtype_val_apply, cylinderRay_val] at hcomp
  rw [← hcomp, mfderiv_prodMk mdifferentiableAt_const
    (mdifferentiableAt_iff_differentiableAt.mpr Real.differentiableAt_exp), mfderiv_const,
    mfderiv_eq_fderiv, Real.hasDerivAt_exp t |>.hasFDerivAt.fderiv]
  refine Prod.ext rfl ?_
  change (1 : ℝ) • Real.exp t = Real.exp t
  exact one_smul ℝ _

theorem sphericalProduct_puncture_rejected :
    HasThurstonAtlas (sphericalProductModelMetric.restrictOpen puncturedCylinder)
        .sphericalProduct ∧
      ¬ RiemannianMetricComplete (sphericalProductModelMetric.restrictOpen puncturedCylinder) := by
  refine ⟨ModelAtlas.restrictOpen (ModelAtlas.refl _) puncturedCylinder,
    not_riemannianMetricComplete_restrictOpen_of_escaping_ray _ puncturedCylinder
      cylinderRay contMDiff_cylinderRay (fun h => h rfl) ?_ fun t => ?_⟩
  · exact tendsto_const_nhds.prodMk_nhds (Real.tendsto_exp_atBot)
  · rw [SmoothRiemannianMetric.restrictOpen_inner]
    have key (q : SpatialNeckCylinder) (v : TangentSpace SpatialNeckCylinderModel q)
        (hv : (v : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, Real.exp t)) :
        sphericalProductModelMetric.inner q v v = Real.exp t ^ 2 := by
      rw [sphericalProductModelMetric_eq_prod]
      refine (SmoothRiemannianMetric.prod_inner _ _ q v v).trans ?_
      have h1 : v.1 = 0 := congrArg Prod.fst hv
      have h2 : v.2 = Real.exp t := congrArg Prod.snd hv
      rw [h1, h2]
      have hz : (Geometry.roundMetric (E := E3) (n := 2)).inner q.1
          (0 : TangentSpace (𝓡 2) q.1) (0 : TangentSpace (𝓡 2) q.1) = 0 := by
        simp
      have he : euclideanMetric.inner q.2 (Real.exp t : TangentSpace 𝓘(ℝ, ℝ) q.2)
          (Real.exp t : TangentSpace 𝓘(ℝ, ℝ) q.2) = Real.exp t ^ 2 := by
        change inner ℝ (Real.exp t) (Real.exp t) = Real.exp t ^ 2
        rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      exact (congrArg₂ (· + ·) hz he).trans (zero_add _)
    exact (key _ _ (mfderiv_cylinderRay t)).le

end SphericalProduct

section Spherical

local notation "E4" => EuclideanSpace ℝ (Fin 4)

attribute [local instance] EuclideanSpace.instFactEqNatFinrankFin

def sphereAngle (t : ℝ) : ℝ := Real.arctan (Real.exp t)

theorem sphereAngle_pos (t : ℝ) : 0 < sphereAngle t :=
  Real.arctan_pos.mpr (Real.exp_pos t)

theorem sphereAngle_lt_pi (t : ℝ) : sphereAngle t < Real.pi := by
  have := Real.arctan_lt_pi_div_two (Real.exp t)
  unfold sphereAngle
  linarith [Real.pi_pos]

theorem hasDerivAt_sphereAngle (t : ℝ) :
    HasDerivAt sphereAngle (1 / (1 + Real.exp t ^ 2) * Real.exp t) t :=
  (Real.hasDerivAt_arctan (Real.exp t)).comp t (Real.hasDerivAt_exp t)

def sphereCurve (t : ℝ) : E4 :=
  Real.cos (sphereAngle t) • EuclideanSpace.single 0 1 +
    Real.sin (sphereAngle t) • EuclideanSpace.single 1 1

theorem sphereCurve_mem (t : ℝ) : sphereCurve t ∈ Metric.sphere (0 : E4) 1 := by
  have h := DifferentialGeometry.Analysis.norm_cos_smul_add_sin_smul (Real.cos (sphereAngle t)) (Real.sin (sphereAngle t))
  rw [Real.cos_sq_add_sin_sq] at h
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
  exact h

def spherePole : RoundThree := ⟨EuclideanSpace.single 0 1, by simp⟩

def puncturedSphere : TopologicalSpace.Opens RoundThree :=
  ⟨{spherePole}ᶜ, isOpen_compl_singleton⟩

instance : SigmaCompactSpace puncturedSphere :=
  haveI : LocallyCompactSpace puncturedSphere := puncturedSphere.isOpen.locallyCompactSpace
  inferInstance

theorem sphereCurve_ne_pole (t : ℝ) :
    (⟨sphereCurve t, sphereCurve_mem t⟩ : RoundThree) ∈ puncturedSphere := by
  intro h
  have h1 := congrArg (fun x : RoundThree => (x : E4) 1) h
  have hs := Real.sin_pos_of_pos_of_lt_pi (sphereAngle_pos t) (sphereAngle_lt_pi t)
  have h0 : Real.sin (sphereAngle t) = 0 := by simpa [sphereCurve, spherePole] using h1
  exact hs.ne' h0

def sphereRay (t : ℝ) : puncturedSphere :=
  ⟨⟨sphereCurve t, sphereCurve_mem t⟩, sphereCurve_ne_pole t⟩

theorem contDiff_sphereCurve {n : WithTop ℕ∞} : ContDiff ℝ n sphereCurve :=
  ((Real.contDiff_cos.comp (Real.contDiff_arctan.comp Real.contDiff_exp)).smul
    contDiff_const).add
    ((Real.contDiff_sin.comp (Real.contDiff_arctan.comp Real.contDiff_exp)).smul contDiff_const)

theorem contMDiff_sphereRay : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 sphereRay := by
  rw [← DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff]
  exact contDiff_sphereCurve.contMDiff.codRestrict_sphere sphereCurve_mem

theorem hasDerivAt_sphereCurve (t : ℝ) :
    HasDerivAt sphereCurve
      ((-Real.sin (sphereAngle t) * (1 / (1 + Real.exp t ^ 2) * Real.exp t)) •
          (EuclideanSpace.single 0 1 : E4) +
        (Real.cos (sphereAngle t) * (1 / (1 + Real.exp t ^ 2) * Real.exp t)) •
          EuclideanSpace.single 1 1) t :=
  (((Real.hasDerivAt_cos _).comp t (hasDerivAt_sphereAngle t)).smul_const _).add
    (((Real.hasDerivAt_sin _).comp t (hasDerivAt_sphereAngle t)).smul_const _)

theorem dIncl_mfderiv_sphereRay (t : ℝ) :
    Geometry.dIncl (n := 3) (sphereRay t : RoundThree) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) sphereRay t 1) =
      (-Real.sin (sphereAngle t) * (1 / (1 + Real.exp t ^ 2) * Real.exp t)) •
          (EuclideanSpace.single 0 1 : E4) +
        (Real.cos (sphereAngle t) * (1 / (1 + Real.exp t ^ 2) * Real.exp t)) •
          EuclideanSpace.single 1 1 := by
  have hval : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : puncturedSphere → RoundThree)
      (sphereRay t) :=
    ((contMDiff_subtype_val (I := 𝓡 3) (U := puncturedSphere)).contMDiffAt).mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have hray : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) sphereRay t :=
    (contMDiff_sphereRay t).mdifferentiableAt one_ne_zero
  have hcomp := mfderiv_comp_apply t hval hray 1
  rw [mfderiv_subtype_val_apply] at hcomp
  have hcoe : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) ((↑) : RoundThree → E4)
      (sphereRay t : RoundThree) :=
    ((contMDiff_coe_sphere (n := 3) (m := ∞)).contMDiffAt).mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have h2 := mvfderiv_comp_apply t hcoe (hval.comp t hray) 1
  rw [hcomp] at h2
  unfold Geometry.dIncl
  refine Eq.trans h2.symm ?_
  change mvfderiv 𝓘(ℝ, ℝ) sphereCurve t 1 = _
  rw [mvfderiv_eq_fderiv, (hasDerivAt_sphereCurve t).hasFDerivAt.fderiv]
  exact one_smul ℝ _

theorem sphericalModel_puncture_rejected :
    HasThurstonAtlas (sphericalModelMetric.restrictOpen puncturedSphere) .spherical ∧
      ¬ RiemannianMetricComplete (sphericalModelMetric.restrictOpen puncturedSphere) := by
  refine ⟨ModelAtlas.restrictOpen (ModelAtlas.refl _) puncturedSphere,
    not_riemannianMetricComplete_restrictOpen_of_escaping_ray _ puncturedSphere
      sphereRay contMDiff_sphereRay (fun h => h rfl) ?_ fun t => ?_⟩
  · have hθ : Filter.Tendsto sphereAngle Filter.atBot (𝓝 0) := by
      have h := (Real.continuous_arctan.tendsto 0).comp Real.tendsto_exp_atBot
      rwa [Real.arctan_zero] at h
    have h := (((Real.continuous_cos.tendsto 0).comp hθ).smul_const
      (EuclideanSpace.single 0 1 : E4)).add
      (((Real.continuous_sin.tendsto 0).comp hθ).smul_const (EuclideanSpace.single 1 1 : E4))
    rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] at h
    exact tendsto_subtype_rng.mpr h
  · rw [SmoothRiemannianMetric.restrictOpen_inner]
    change inner ℝ (Geometry.dIncl (n := 3) (sphereRay t : RoundThree)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) sphereRay t 1))
      (Geometry.dIncl (n := 3) (sphereRay t : RoundThree)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) sphereRay t 1)) ≤ _
    rw [dIncl_mfderiv_sphereRay, real_inner_self_eq_norm_sq, DifferentialGeometry.Analysis.norm_cos_smul_add_sin_smul]
    set d := 1 / (1 + Real.exp t ^ 2) * Real.exp t
    have hd : 0 ≤ d := by positivity
    have hle : d ≤ Real.exp t := by
      have h1 : 1 / (1 + Real.exp t ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg (Real.exp t)]
      exact (mul_le_of_le_one_left (Real.exp_pos t).le h1)
    calc (-Real.sin (sphereAngle t) * d) ^ 2 + (Real.cos (sphereAngle t) * d) ^ 2 =
          d ^ 2 * (Real.sin (sphereAngle t) ^ 2 + Real.cos (sphereAngle t) ^ 2) := by ring
      _ = d ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
      _ ≤ Real.exp t ^ 2 := pow_le_pow_left₀ hd hle 2

end Spherical

theorem inner_self_le_coordinateInner_hyperbolic (p v : E3) (hp : p 2 ≤ 0) :
    inner ℝ v v ≤ coordinateInner .hyperbolic p v v := by
  have he : 1 ≤ Real.exp (-p 2) := Real.one_le_exp (neg_nonneg.mpr hp)
  have he2 : 1 ≤ Real.exp (-p 2) * Real.exp (-p 2) := by nlinarith
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  simp [coordinateInner, coordinateCoframe, Fin.sum_univ_three]
  nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]

private theorem euclideanSpace_proj_two_ne_zero :
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) ≠ 0 := by
  intro h
  have hz := congrArg (fun f : E3 →L[ℝ] ℝ => f modelZAxis) h
  simp [modelZAxis, EuclideanSpace.proj] at hz

theorem coordinateHyperbolic_volume_eq_top :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) E3 (coordinateModelMetric .hyperbolic)
      Set.univ = ⊤ := by
  let s : Set E3 := {p | p 2 ≤ 0}
  have hs : @MeasurableSet E3 (borel E3) s := by
    let : MeasurableSpace E3 := borel E3
    have : BorelSpace E3 := ⟨rfl⟩
    exact (isClosed_le (PiLp.continuous_apply 2 _ 2) continuous_const).measurableSet
  have hle := Analysis.Integration.Measure.Riemannian.volumeMeasure_restrict_le (coordinateModelMetric .hyperbolic)
    euclideanModelMetric one_pos hs (fun x hx v => by
      have h := inner_self_le_coordinateInner_hyperbolic x v hx
      rw [one_mul]
      exact h.trans_eq (coordinateModelMetric_inner .hyperbolic x v v).symm)
  have heuc : Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) E3 euclideanModelMetric s = ⊤ := by
    let : MeasurableSpace E3 := borel E3
    have : BorelSpace E3 := ⟨rfl⟩
    have hv : Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) E3 euclideanModelMetric =
        (MeasureTheory.volume : MeasureTheory.Measure E3) :=
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_euclideanMetric
    rw [hv]
    simpa using
      Measure.addHaar_halfSpace_eq_top MeasureTheory.volume (EuclideanSpace.proj (2 : Fin 3))
        euclideanSpace_proj_two_ne_zero 0
  have h1 := MeasureTheory.Measure.le_iff'.mp hle Set.univ
  rw [MeasureTheory.Measure.restrict_apply_univ, smul_apply,
    MeasureTheory.Measure.restrict_apply_univ, one_pow, Real.sqrt_one, ENNReal.ofReal_one,
    one_smul, heuc] at h1
  exact top_unique (h1.trans (MeasureTheory.measure_mono (Set.subset_univ s)))

theorem no_geometricStructure_coordinateHyperbolic :
    ¬ ∃ G : GeometricStructure (𝓡 3) E3,
      G.model = .hyperbolic ∧ G.metric = coordinateModelMetric .hyperbolic := by
  rintro ⟨G, hmodel, hmetric⟩
  have h := G.hyperbolic_finite_volume hmodel
  rw [hmetric, coordinateHyperbolic_volume_eq_top] at h
  exact lt_irrefl _ h


namespace Thurston

open DifferentialGeometry.Geometry.Thurston
open DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
universe u

theorem order_eight_raw :
    Nat.card (spaceForm 2).group = 8 ∧
      (∃ a b : (spaceForm 2).group, a * b ≠ b * a) ∧
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier
        ((spaceForm 2).manifold.ulift.{0, u}))) :=
  noncyclic_prismRaw 2 le_rfl

theorem order_twelve_raw :
    Nat.card (spaceForm 3).group = 12 ∧
      (∃ a b : (spaceForm 3).group, a * b ≠ b * a) ∧
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier
        ((spaceForm 3).manifold.ulift.{0, u}))) :=
  noncyclic_prismRaw 3 (by decide)

end Thurston

end DifferentialGeometry.Geometry

section QuaternionOrderEightHopfCircleBundle

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.Thurston
open DifferentialGeometry.Geometry.Thurston
open DifferentialGeometry.Geometry.Thurston
open DifferentialGeometry.Geometry.Thurston
open DifferentialGeometry.Geometry.Thurston
open DifferentialGeometry.Topology.ThreeManifold.SphericalSpaceForm

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [local instance] uliftChartedSpace isManifold_ulift finrank_real_complex_fact'
attribute [local instance] EuclideanSpace.instFactEqNatFinrankFin

private theorem rootComplex_two : rootComplex 2 = Complex.I := by
  rw [rootComplex]
  have harg : (Real.pi * Complex.I : ℂ) / ((2 : ℕ) : ℝ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

private theorem characterQ_two_val (k : ℕ) :
    (characterQ 2 (k : ZMod (2 * 2)) : Quaternion ℝ) =
      (⟨0, 1, 0, 0⟩ : Quaternion ℝ) ^ k := by
  have h := congrArg Subtype.val (characterQ_natCast 2 k)
  rw [h]
  simp only [SubmonoidClass.coe_pow]
  have hI : (rootComplex 2 : Quaternion ℝ) = ⟨0, 1, 0, 0⟩ := by
    rw [rootComplex_two]
    apply Quaternion.ext <;> simp
  rw [hI]

theorem quaternionEightHom_eq_prismHom_two (q : QuaternionGroup 2) :
    quaternionEightHom q = hom 2 q := by
  apply Subtype.ext
  rcases q with i | i
  · change quaternionEightValue (.a i) = (value 2 (.a i) : Quaternion ℝ)
    fin_cases i
    · change (1 : Quaternion ℝ) = (characterQ 2 (0 : ℕ) : Quaternion ℝ)
      rw [characterQ_two_val]
      apply Quaternion.ext <;> simp
    · change (⟨0, 1, 0, 0⟩ : Quaternion ℝ) = (characterQ 2 (1 : ℕ) : Quaternion ℝ)
      rw [characterQ_two_val]
      apply Quaternion.ext <;> simp
    · change (-1 : Quaternion ℝ) = (characterQ 2 (2 : ℕ) : Quaternion ℝ)
      rw [characterQ_two_val, pow_two]
      apply Quaternion.ext <;> norm_num
    · change (⟨0, -1, 0, 0⟩ : Quaternion ℝ) = (characterQ 2 (3 : ℕ) : Quaternion ℝ)
      rw [characterQ_two_val, pow_succ, pow_two]
      apply Quaternion.ext <;> norm_num
  · change quaternionEightValue (.xa i) = (value 2 (.xa i) : Quaternion ℝ)
    change _ = jQuaternion * (characterQ 2 i : Quaternion ℝ)
    fin_cases i
    · change (⟨0, 0, 1, 0⟩ : Quaternion ℝ) = jQuaternion * (characterQ 2 (0 : ℕ) : Quaternion ℝ)
      rw [characterQ_two_val]
      apply Quaternion.ext <;> norm_num [jQuaternion]
    · change (⟨0, 0, 0, -1⟩ : Quaternion ℝ) = jQuaternion * (characterQ 2 (1 : ℕ) : Quaternion ℝ)
      rw [characterQ_two_val]
      apply Quaternion.ext <;> norm_num [jQuaternion]
    · change (⟨0, 0, -1, 0⟩ : Quaternion ℝ) = jQuaternion * (characterQ 2 (2 : ℕ) : Quaternion ℝ)
      rw [characterQ_two_val, pow_two]
      apply Quaternion.ext <;> norm_num [jQuaternion]
    · change (⟨0, 0, 0, 1⟩ : Quaternion ℝ) = jQuaternion * (characterQ 2 (3 : ℕ) : Quaternion ℝ)
      rw [characterQ_two_val, pow_succ, pow_two]
      apply Quaternion.ext <;> norm_num [jQuaternion]

theorem quaternionEightHom_range_eq : quaternionEightHom.range = (hom 2).range := by
  ext x
  simp [MonoidHom.mem_range, quaternionEightHom_eq_prismHom_two]

theorem quaternionEightSpaceForm_group_eq :
    quaternionEightSpaceForm.group = (spaceForm 2).group := by
  change quaternionEightHom.range.map quaternionLeftHom = (hom 2).range.map quaternionLeftHom
  rw [quaternionEightHom_range_eq]

private theorem quaternionEightHom_val (q : QuaternionGroup 2) :
    (quaternionEightHom q : Quaternion ℝ) = quaternionEightValue q := rfl

private theorem star_rotateUnit_mul_hom_two (q : QuaternionGroup 2) :
    ∃ q' : QuaternionGroup 2,
      star (rotateUnit : Quaternion ℝ) * (hom 2 q : Quaternion ℝ) * (rotateUnit : Quaternion ℝ) =
        (hom 2 q' : Quaternion ℝ) := by
  have hr : (rotateUnit : Quaternion ℝ) = ⟨halfRoot, 0, -halfRoot, 0⟩ := rfl
  have hrs : star (rotateUnit : Quaternion ℝ) = ⟨halfRoot, 0, halfRoot, 0⟩ := by
    rw [hr]
    apply Quaternion.ext <;> simp
  rcases q with i | i
  · fin_cases i
    · refine ⟨.a 0, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.xa 1, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.a 2, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.xa 3, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
  · fin_cases i
    · refine ⟨.xa 0, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.a 3, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.xa 2, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.a 1, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]

private theorem rotateUnit_mul_hom_two_star (q : QuaternionGroup 2) :
    ∃ q' : QuaternionGroup 2,
      (rotateUnit : Quaternion ℝ) * (hom 2 q : Quaternion ℝ) * star (rotateUnit : Quaternion ℝ) =
        (hom 2 q' : Quaternion ℝ) := by
  have hr : (rotateUnit : Quaternion ℝ) = ⟨halfRoot, 0, -halfRoot, 0⟩ := rfl
  have hrs : star (rotateUnit : Quaternion ℝ) = ⟨halfRoot, 0, halfRoot, 0⟩ := by
    rw [hr]
    apply Quaternion.ext <;> simp
  rcases q with i | i
  · fin_cases i
    · refine ⟨.a 0, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.xa 3, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.a 2, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.xa 1, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
  · fin_cases i
    · refine ⟨.xa 0, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.a 1, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.xa 2, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]
    · refine ⟨.a 3, ?_⟩
      rw [← quaternionEightHom_eq_prismHom_two, ← quaternionEightHom_eq_prismHom_two,
        quaternionEightHom_val, quaternionEightHom_val, hrs, hr]
      (apply Quaternion.ext <;> simp [quaternionEightValue]); nlinarith [halfRoot_sq]

private theorem rotateAmbient_symm_conj_mem_spaceForm (γ : quaternionEightSpaceForm.group) :
    MulAut.conj rotateAmbient.symm γ.val ∈ (spaceForm 2).group := by
  have hmem : γ.val ∈ (spaceForm 2).group := quaternionEightSpaceForm_group_eq ▸ γ.property
  obtain ⟨u, hu, hγ⟩ := Subgroup.mem_map.mp hmem
  obtain ⟨q, hq⟩ := hu
  obtain ⟨q', hq'⟩ := star_rotateUnit_mul_hom_two q
  refine Subgroup.mem_map.mpr ⟨hom 2 q', ⟨q', rfl⟩, ?_⟩
  apply LinearIsometryEquiv.ext
  intro x
  apply s3Quat.injective
  rw [quaternionLeftHom_apply, ← hq', MulAut.conj_apply]
  have h1 : ∀ y : E4, s3Quat (rotateAmbient y) = (rotateUnit : Quaternion ℝ) * s3Quat y :=
    quaternionLeftHom_apply rotateUnit
  have h2 : ∀ y : E4, s3Quat (rotateAmbient.symm y) =
      star (rotateUnit : Quaternion ℝ) * s3Quat y := by
    intro y
    have hmul := h1 (rotateAmbient.symm y)
    rw [LinearIsometryEquiv.apply_symm_apply] at hmul
    have hu1 : star (rotateUnit : Quaternion ℝ) * (rotateUnit : Quaternion ℝ) = 1 :=
      Unitary.coe_star_mul_self rotateUnit
    calc
      s3Quat (rotateAmbient.symm y) =
          (star (rotateUnit : Quaternion ℝ) * (rotateUnit : Quaternion ℝ)) *
            s3Quat (rotateAmbient.symm y) := by rw [hu1, one_mul]
      _ = star (rotateUnit : Quaternion ℝ) *
            ((rotateUnit : Quaternion ℝ) * s3Quat (rotateAmbient.symm y)) := mul_assoc _ _ _
      _ = star (rotateUnit : Quaternion ℝ) * s3Quat y := by rw [← hmul]
  change _ = s3Quat (rotateAmbient.symm (γ.val (rotateAmbient x)))
  rw [← hγ, ← hq, h2, quaternionLeftHom_apply, h1]
  simp only [mul_assoc]

private theorem rotateAmbient_conj_mem_quaternionEightSpaceForm (η : (spaceForm 2).group) :
    MulAut.conj rotateAmbient η.val ∈ quaternionEightSpaceForm.group := by
  rw [quaternionEightSpaceForm_group_eq]
  obtain ⟨u, hu, hη⟩ := Subgroup.mem_map.mp η.property
  obtain ⟨q, hq⟩ := hu
  obtain ⟨q', hq'⟩ := rotateUnit_mul_hom_two_star q
  refine Subgroup.mem_map.mpr ⟨hom 2 q', ⟨q', rfl⟩, ?_⟩
  apply LinearIsometryEquiv.ext
  intro x
  apply s3Quat.injective
  rw [quaternionLeftHom_apply, ← hq', MulAut.conj_apply]
  have h1 : ∀ y : E4, s3Quat (rotateAmbient y) = (rotateUnit : Quaternion ℝ) * s3Quat y :=
    quaternionLeftHom_apply rotateUnit
  have h2 : ∀ y : E4, s3Quat (rotateAmbient.symm y) =
      star (rotateUnit : Quaternion ℝ) * s3Quat y := by
    intro y
    have hmul := h1 (rotateAmbient.symm y)
    rw [LinearIsometryEquiv.apply_symm_apply] at hmul
    have hu1 : star (rotateUnit : Quaternion ℝ) * (rotateUnit : Quaternion ℝ) = 1 :=
      Unitary.coe_star_mul_self rotateUnit
    calc
      s3Quat (rotateAmbient.symm y) =
          (star (rotateUnit : Quaternion ℝ) * (rotateUnit : Quaternion ℝ)) *
            s3Quat (rotateAmbient.symm y) := by rw [hu1, one_mul]
      _ = star (rotateUnit : Quaternion ℝ) *
            ((rotateUnit : Quaternion ℝ) * s3Quat (rotateAmbient.symm y)) := mul_assoc _ _ _
      _ = star (rotateUnit : Quaternion ℝ) * s3Quat y := by rw [← hmul]
  change _ = s3Quat (rotateAmbient (η.val (rotateAmbient.symm x)))
  rw [← hη, ← hq, h1, quaternionLeftHom_apply, h2]
  simp only [mul_assoc]

private theorem sphereDiffeo_conj_apply_local (φ γ : E4 ≃ₗᵢ[ℝ] E4) (x : Metric.sphere (0 : E4) 1) :
    DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) (MulAut.conj φ γ)
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ x) =
      DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) φ
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) γ x) := by
  apply Subtype.ext
  simp only [DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe, MulAut.conj_apply]
  rw [show (φ * γ * φ⁻¹) (φ x) = φ (γ (φ⁻¹ (φ x))) by simp]
  simp

theorem quaternionEight_orbitSetoid_iff_prism (a b : Metric.sphere (0 : E4) 1) :
    quaternionEightSpaceForm.orbitSetoid a b ↔
      (spaceForm 2).orbitSetoid
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm a)
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm b) := by
  have hq1 : quaternionEightSpaceForm.orbitSetoid a b ↔
      quaternionEightSpaceForm.projection a = quaternionEightSpaceForm.projection b :=
    Quotient.eq.symm
  have hq2 : (spaceForm 2).orbitSetoid
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm a)
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm b) ↔
      (spaceForm 2).projection
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm a) =
      (spaceForm 2).projection
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm b) :=
    Quotient.eq.symm
  rw [hq1, hq2, SphericalSpaceFormGroup.projection_eq_iff,
    SphericalSpaceFormGroup.projection_eq_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨⟨MulAut.conj rotateAmbient.symm γ.val,
      rotateAmbient_symm_conj_mem_spaceForm γ⟩, ?_⟩
    change DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) (MulAut.conj rotateAmbient.symm γ.val)
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm a) =
      DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm b
    rw [sphereDiffeo_conj_apply_local, hγ]
  · rintro ⟨η, hη⟩
    refine ⟨⟨MulAut.conj rotateAmbient η.val,
      rotateAmbient_conj_mem_quaternionEightSpaceForm η⟩, ?_⟩
    have hη' : DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3)
          (MulAut.conj rotateAmbient η.val)
          (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient
            (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm a)) =
        DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient
          (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm b) := by
      rw [sphereDiffeo_conj_apply_local]
      exact congrArg (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient) hη
    have hid : ∀ z : Metric.sphere (0 : E4) 1,
        DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient
          (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm z) = z := fun z => by
      apply Subtype.ext
      simp [DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe]
    rw [hid a, hid b] at hη'
    exact hη'

noncomputable def quaternionEightToPrismOrbitEquiv :
    quaternionEightSpaceForm.Orbit ≃ (spaceForm 2).Orbit :=
  Quotient.congr
    (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm).toEquiv
    quaternionEight_orbitSetoid_iff_prism

theorem quaternionEightToPrismOrbitEquiv_projection (x : Metric.sphere (0 : E4) 1) :
    quaternionEightToPrismOrbitEquiv (quaternionEightSpaceForm.projection x) =
      (spaceForm 2).projection
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm x) :=
  Quotient.congr_mk _ quaternionEight_orbitSetoid_iff_prism x

theorem quaternionEightToPrismOrbitEquiv_symm_projection (x : Metric.sphere (0 : E4) 1) :
    quaternionEightToPrismOrbitEquiv.symm ((spaceForm 2).projection x) =
      quaternionEightSpaceForm.projection
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient x) := by
  have h := quaternionEightToPrismOrbitEquiv_projection
    (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient x)
  have hid : DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient x) = x := by
    apply Subtype.ext
    simp [DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe]
  rw [hid] at h
  rw [← h, Equiv.symm_apply_apply]

noncomputable def quaternionEightToPrismOrbitDiffeomorph :
    quaternionEightSpaceForm.Orbit ≃ₘ⟮𝓡 3, 𝓡 3⟯ (spaceForm 2).Orbit where
  toEquiv := quaternionEightToPrismOrbitEquiv
  contMDiff_toFun := by
    refine IsLocalDiffeomorph.contMDiff_of_comp_of_surjective
      quaternionEightSpaceForm.projection_isLocalDiffeomorph
      quaternionEightSpaceForm.projection_surjective ?_
    have hcomp :
        ⇑quaternionEightToPrismOrbitEquiv ∘ quaternionEightSpaceForm.projection =
        (spaceForm 2).projection ∘
          (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm) :=
      funext quaternionEightToPrismOrbitEquiv_projection
    rw [hcomp]
    exact (spaceForm 2).projection_isLocalDiffeomorph.contMDiff.comp
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm).contMDiff
  contMDiff_invFun := by
    refine IsLocalDiffeomorph.contMDiff_of_comp_of_surjective
      (spaceForm 2).projection_isLocalDiffeomorph
      (spaceForm 2).projection_surjective ?_
    have hcomp :
        ⇑quaternionEightToPrismOrbitEquiv.symm ∘ (spaceForm 2).projection =
        quaternionEightSpaceForm.projection ∘
          (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient) :=
      funext quaternionEightToPrismOrbitEquiv_symm_projection
    rw [hcomp]
    exact quaternionEightSpaceForm.projection_isLocalDiffeomorph.contMDiff.comp
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient).contMDiff

theorem quaternionEightToPrismOrbitDiffeomorph_projection (x : Metric.sphere (0 : E4) 1) :
    quaternionEightToPrismOrbitDiffeomorph (quaternionEightSpaceForm.projection x) =
      (spaceForm 2).projection
        (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm x) :=
  quaternionEightToPrismOrbitEquiv_projection x

theorem prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph
    (x : quaternionEightSpaceForm.Orbit) :
    prismProjectedHopf 2 (quaternionEightToPrismOrbitDiffeomorph x) =
      quaternionEightProjectedHopf x := by
  obtain ⟨z, rfl⟩ := quaternionEightSpaceForm.projection_surjective x
  rw [quaternionEightToPrismOrbitDiffeomorph_projection, prismProjectedHopf_projection,
    quaternionEightProjectedHopf_projection]
  change projectedHopf (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient
    (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm z)) = projectedHopf z
  have hid : DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) rotateAmbient.symm z) = z := by
    apply Subtype.ext
    simp [DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe]
  rw [hid]

theorem quaternionEightProjectedHopf_isProper :
    IsProperMap quaternionEightProjectedHopf := by
  have hcomp : quaternionEightProjectedHopf =
      prismProjectedHopf 2 ∘ quaternionEightToPrismOrbitDiffeomorph := by
    funext x
    exact (prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph x).symm
  rw [hcomp]
  exact (dicyclicHopfCircleFibration 2).1.comp
    quaternionEightToPrismOrbitDiffeomorph.toHomeomorph.isProperMap

theorem quaternionEightProjectedHopf_mfderiv_surjective
    (x : quaternionEightSpaceForm.Orbit) :
    Function.Surjective (mfderiv (𝓡 3) (𝓡 2)
      quaternionEightProjectedHopf x) := by
  have hcomp : quaternionEightProjectedHopf =
      prismProjectedHopf 2 ∘ quaternionEightToPrismOrbitDiffeomorph := by
    funext z
    exact (prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph z).symm
  rw [hcomp]
  have hchain := mfderiv_comp x
    ((prismProjectedHopf_smooth 2).mdifferentiableAt (by simp))
    (quaternionEightToPrismOrbitDiffeomorph.contMDiff.mdifferentiableAt (by simp))
  intro y
  obtain ⟨w, hw⟩ := (dicyclicHopfCircleFibration 2).2.1
    (quaternionEightToPrismOrbitDiffeomorph x) y
  obtain ⟨v, hv⟩ :=
    (quaternionEightToPrismOrbitDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).surjective w
  refine ⟨v, ?_⟩
  have hc := congrArg (fun L => L v) hchain
  have hv' : mfderiv (𝓡 3) (𝓡 3) quaternionEightToPrismOrbitDiffeomorph x v = w := by
    rw [← quaternionEightToPrismOrbitDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact hv
  exact (hc.trans (congrArg (mfderiv (𝓡 3) (𝓡 2) (prismProjectedHopf 2)
    (quaternionEightToPrismOrbitDiffeomorph x)) hv')).trans hw

theorem quaternionEightProjectedHopf_mfderiv_surjective_at_projection
    (x : Metric.sphere (0 : E4) 1) :
    Function.Surjective (mfderiv (𝓡 3) (𝓡 2)
      quaternionEightProjectedHopf (quaternionEightSpaceForm.projection x)) :=
  quaternionEightProjectedHopf_mfderiv_surjective _

theorem quaternionEightProjectedHopf_fiber_connected
    (y : quaternionEightSpaceForm.Orbit) :
    IsConnected {z | quaternionEightProjectedHopf z =
      quaternionEightProjectedHopf y} := by
  have himg : quaternionEightToPrismOrbitDiffeomorph.symm ''
      {w | prismProjectedHopf 2 w = prismProjectedHopf 2 (quaternionEightToPrismOrbitDiffeomorph y)} =
      {z | quaternionEightProjectedHopf z = quaternionEightProjectedHopf y} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : prismProjectedHopf 2 w =
          prismProjectedHopf 2 (quaternionEightToPrismOrbitDiffeomorph y) := hw
      change quaternionEightProjectedHopf (quaternionEightToPrismOrbitDiffeomorph.symm w) =
        quaternionEightProjectedHopf y
      rw [← prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph,
        Diffeomorph.apply_symm_apply, hw',
        prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph]
    · intro hz
      refine ⟨quaternionEightToPrismOrbitDiffeomorph z, ?_,
        quaternionEightToPrismOrbitDiffeomorph.symm_apply_apply z⟩
      have hz' : quaternionEightProjectedHopf z = quaternionEightProjectedHopf y := hz
      change prismProjectedHopf 2 (quaternionEightToPrismOrbitDiffeomorph z) =
        prismProjectedHopf 2 (quaternionEightToPrismOrbitDiffeomorph y)
      rw [prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph,
        prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph]
      exact hz'
  rw [← himg]
  exact ((dicyclicHopfCircleFibration 2).2.2.1
    (quaternionEightToPrismOrbitDiffeomorph y)).image _
    quaternionEightToPrismOrbitDiffeomorph.symm.continuous.continuousOn

def quaternionEightProjectedHopfTopMap :
    C((⊤ : TopologicalSpace.Opens quaternionEightSpaceForm.Orbit),
      RealProjectivePlane) :=
  ⟨fun x => quaternionEightProjectedHopf x.val,
    quaternionEightProjectedHopf_smooth.continuous.comp
      continuous_subtype_val⟩

abbrev quaternionEightProjectedHopfFullPreimage
    (Q : TopologicalSpace.Opens RealProjectivePlane) :
    TopologicalSpace.Opens quaternionEightSpaceForm.Orbit :=
  ⟨quaternionEightProjectedHopf ⁻¹' Q,
    Q.isOpen.preimage quaternionEightProjectedHopf_smooth.continuous⟩

def quaternionEightProjectedHopfOpenTransport
    (Q : TopologicalSpace.Opens RealProjectivePlane) :
    TopologicalSpace.Opens.comap quaternionEightProjectedHopfTopMap Q ≃ₘ⟮
      𝓡 3, 𝓡 3⟯ quaternionEightProjectedHopfFullPreimage Q where
  toEquiv :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, by simp⟩, x.property⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun x => by ext; rfl }
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff
      (quaternionEightProjectedHopfFullPreimage Q) _).mp
    change ContMDiff (𝓡 3) (𝓡 3) ∞
      ((Subtype.val : (⊤ : TopologicalSpace.Opens
        quaternionEightSpaceForm.Orbit) → quaternionEightSpaceForm.Orbit) ∘
        (Subtype.val : TopologicalSpace.Opens.comap
          quaternionEightProjectedHopfTopMap Q →
          (⊤ : TopologicalSpace.Opens quaternionEightSpaceForm.Orbit)))
    exact contMDiff_subtype_val.comp contMDiff_subtype_val
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff
      (TopologicalSpace.Opens.comap quaternionEightProjectedHopfTopMap Q) _).mp
    apply (ContMDiff.subtypeVal_comp_iff
      (⊤ : TopologicalSpace.Opens quaternionEightSpaceForm.Orbit) _).mp
    exact contMDiff_subtype_val

def quaternionEightToPrismComapDiffeomorph
    (Q : TopologicalSpace.Opens RealProjectivePlane) :
    TopologicalSpace.Opens.comap quaternionEightProjectedHopfTopMap Q ≃ₘ⟮𝓡 3, 𝓡 3⟯
      TopologicalSpace.Opens.comap (prismProjectedHopfTopMap 2) Q where
  toEquiv :=
    { toFun := fun x =>
        ⟨⟨quaternionEightToPrismOrbitDiffeomorph x.val.val, by simp⟩, by
          change prismProjectedHopf 2 (quaternionEightToPrismOrbitDiffeomorph x.val.val) ∈ Q
          rw [prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph]
          exact x.property⟩
      invFun := fun y =>
        ⟨⟨quaternionEightToPrismOrbitDiffeomorph.symm y.val.val, by simp⟩, by
          have hy : prismProjectedHopf 2 y.val.val ∈ Q := y.property
          change quaternionEightProjectedHopf (quaternionEightToPrismOrbitDiffeomorph.symm y.val.val) ∈ Q
          rwa [← prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph,
            Diffeomorph.apply_symm_apply]⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        exact quaternionEightToPrismOrbitDiffeomorph.symm_apply_apply x.val.val
      right_inv := fun y => by
        apply Subtype.ext
        apply Subtype.ext
        exact quaternionEightToPrismOrbitDiffeomorph.apply_symm_apply y.val.val }
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    exact quaternionEightToPrismOrbitDiffeomorph.contMDiff.comp
      (contMDiff_subtype_val.comp contMDiff_subtype_val)
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    exact quaternionEightToPrismOrbitDiffeomorph.symm.contMDiff.comp
      (contMDiff_subtype_val.comp contMDiff_subtype_val)

noncomputable def quaternionEightHopfCircleFibration :
    Geometrization.GraphPresentation.CircleFibration (Geometrization.carrier quaternionEightSpaceForm.manifold) ⊤ :=
  let F := prismHopfCircleFibration 2
  { base := F.base
    projection := quaternionEightProjectedHopfTopMap
    surjective := by
      intro y
      obtain ⟨x, hx⟩ := quaternionEightProjectedHopf_surjective y
      exact ⟨⟨x, Set.mem_univ x⟩, hx⟩
    smooth := quaternionEightProjectedHopf_smooth.comp contMDiff_subtype_val
    neighborhood := F.neighborhood
    mem_neighborhood := F.mem_neighborhood
    trivialization := fun y =>
      (quaternionEightToPrismComapDiffeomorph (F.neighborhood y)).trans (F.trivialization y)
    projection_trivialization := fun y x => by
      have h := F.projection_trivialization y
        (quaternionEightToPrismComapDiffeomorph (F.neighborhood y) x)
      exact h.trans (prismProjectedHopf_comp_quaternionEightToPrismOrbitDiffeomorph x.val.val) }

noncomputable def quaternionEightHopfRawPresentation :
    Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier quaternionEightSpaceForm.manifold) :=
  Geometrization.GraphPresentation.RawGraphPresentation.ofClosedCircleFibration quaternionEightSpaceForm.manifold
    quaternionEightHopfCircleFibration

universe u

theorem quaternionEightHopfRawPresentation_ulift :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier
      quaternionEightSpaceForm.manifold.ulift.{0, u})) :=
  nonempty_rawGraphPresentation_transport_universe
    (ClosedOrientedManifold.uliftDiffeomorph.{0, u}
      quaternionEightSpaceForm.manifold.toClosedOrientedManifold)
    (ClosedOrientedManifold.uliftDiffeomorph_preservesOrientation.{0, u}
      quaternionEightSpaceForm.manifold.toClosedOrientedManifold)
    ⟨quaternionEightHopfRawPresentation⟩


end QuaternionOrderEightHopfCircleBundle
