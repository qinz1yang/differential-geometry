module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
public import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import DifferentialGeometry.Geometry.Thurston.Descent
public import Mathlib.Topology.Compactness.LocallyCompact
public import DifferentialGeometry.Geometry.Thurston.Homogeneous
public import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
public import DifferentialGeometry.Geometry.Thurston.Models.CoordinateMetrics
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.Star.Int
public import DifferentialGeometry.Geometry.Hyperbolic.ModularGroup
public import DifferentialGeometry.Geometry.Hyperbolic.CoordinateIsometries

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Hyperbolic UpperHalfPlane Matrix MulAction CongruenceSubgroup
open scoped Manifold ContDiff MatrixGroups UpperHalfPlane

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

def mobiusLog (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) :
    ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates where
  toFun := mobiusLogMap g 0
  invFun := mobiusLogMap g⁻¹ 0
  left_inv p := by rw [mobiusLogMap_mobiusLogMap, inv_mul_cancel, add_zero, mobiusLogMap_one]
  right_inv p := by rw [mobiusLogMap_mobiusLogMap, mul_inv_cancel, add_zero, mobiusLogMap_one]
  contMDiff_toFun := (contDiff_mobiusLogMap hg 0).contMDiff
  contMDiff_invFun := (contDiff_mobiusLogMap (by simpa using hg) 0).contMDiff

theorem mobiusLog_inner (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) (p : ModelCoordinates)
    (v w : TangentSpace (𝓡 3) p) :
    coordinateInner .hyperbolicProduct (mobiusLog g hg p)
      (mfderiv (𝓡 3) (𝓡 3) (mobiusLog g hg) p v) (mfderiv (𝓡 3) (𝓡 3) (mobiusLog g hg) p w) =
      coordinateInner .hyperbolicProduct p v w := by
  have h : (mobiusLog g hg : ModelCoordinates → ModelCoordinates) = mobiusLogMap g 0 := rfl
  rw [h]
  exact (coordinateModelMetric_inner _ _ _ _).symm.trans
    ((mobiusLogMap_isometry hg 0 p v w).trans (coordinateModelMetric_inner _ _ _ _))

def pantsU₄ : SL(2, ℤ) :=
  ⟨!![1, 0; 4, 1], by simp [Matrix.det_fin_two_of]⟩

def pantsGroup : Subgroup SL(2, ℤ) :=
  Subgroup.closure {ModularGroup.T, pantsU₄}

theorem pantsGroup_le_gamma1 : pantsGroup ≤ Gamma1 4 := by
  rw [pantsGroup, Subgroup.closure_le]
  rintro γ (rfl | rfl)
  · refine (Gamma1_mem 4 _).2 ⟨?_, ?_, ?_⟩ <;> simp [ModularGroup.coe_T]
  · refine (Gamma1_mem 4 _).2 ⟨by simp [pantsU₄], by simp [pantsU₄], ?_⟩
    have h : (pantsU₄ 1 0 : ℤ) = 4 := rfl
    rw [h]
    decide

def pantsSMul (γ : pantsGroup × Multiplicative ℤ) (p : ModelCoordinates) : ModelCoordinates :=
  logCoords ((γ.1 : SL(2, ℤ)) • logPoint p) (p 2 + (Multiplicative.toAdd γ.2 : ℤ))

instance pantsAction : MulAction (pantsGroup × Multiplicative ℤ) ModelCoordinates where
  smul := pantsSMul
  one_smul p := by
    change pantsSMul 1 p = p
    simp [pantsSMul]
  mul_smul a b p := by
    change pantsSMul (a * b) p = pantsSMul a (pantsSMul b p)
    simp only [pantsSMul, logPoint_logCoords, logCoords_two, Prod.fst_mul, Prod.snd_mul,
      Subgroup.coe_mul, mul_smul, toAdd_mul, Int.cast_add]
    congr 1
    ring

theorem pants_smul_def (γ : pantsGroup × Multiplicative ℤ) (p : ModelCoordinates) :
    γ • p = pantsSMul γ p :=
  rfl

theorem pants_smul_eq_mobiusLogMap (γ : pantsGroup × Multiplicative ℤ) (p : ModelCoordinates) :
    γ • p = mobiusLogMap ((γ.1 : SL(2, ℤ)) : GL (Fin 2) ℝ) (Multiplicative.toAdd γ.2 : ℤ) p :=
  rfl

theorem logPoint_pants_smul (γ : pantsGroup × Multiplicative ℤ) (p : ModelCoordinates) :
    logPoint (γ • p) = (γ.1 : SL(2, ℤ)) • logPoint p :=
  logPoint_logCoords _ _

theorem pants_smul_two (γ : pantsGroup × Multiplicative ℤ) (p : ModelCoordinates) :
    (γ • p) 2 = p 2 + (Multiplicative.toAdd γ.2 : ℤ) :=
  logCoords_two _ _

theorem eq_one_of_pants_smul_eq (γ : pantsGroup × Multiplicative ℤ) (p : ModelCoordinates)
    (h : γ • p = p) : γ = 1 := by
  have h1 : (γ.1 : SL(2, ℤ)) • logPoint p = logPoint p := by
    rw [← logPoint_pants_smul, h]
  have h2 : ((Multiplicative.toAdd γ.2 : ℤ) : ℝ) = 0 := by
    have := congrArg (fun q : ModelCoordinates => q 2) h
    simp only [pants_smul_two] at this
    linarith
  have hγ1 : (γ.1 : SL(2, ℤ)) = 1 := Hyperbolic.gamma1_four_free (pantsGroup_le_gamma1 γ.1.2) h1
  have hγ2 : Multiplicative.toAdd γ.2 = 0 := by exact_mod_cast h2
  exact Prod.ext (Subtype.ext hγ1) (Multiplicative.toAdd.injective (hγ2.trans toAdd_one.symm))

instance : ContinuousConstSMul (pantsGroup × Multiplicative ℤ) ModelCoordinates :=
  ⟨fun γ => (contDiff_mobiusLogMap (Hyperbolic.det_coe_sl_pos γ.1) _).continuous⟩

instance : ContMDiffConstSMul (𝓡 3) ∞ (pantsGroup × Multiplicative ℤ) ModelCoordinates :=
  ⟨fun γ => (contDiff_mobiusLogMap (Hyperbolic.det_coe_sl_pos γ.1) _).contMDiff⟩

instance : IsCancelSMul (pantsGroup × Multiplicative ℤ) ModelCoordinates :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr eq_one_of_pants_smul_eq

instance : ProperlyDiscontinuousSMul (pantsGroup × Multiplicative ℤ) ModelCoordinates := by
  refine ⟨fun {K L} hK hL => ?_⟩
  have h1 := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := pantsGroup)
    (hK.image continuous_logPoint) (hL.image continuous_logPoint)
  obtain ⟨R, hR⟩ := (hK.union hL).exists_bound_of_continuousOn (DifferentialGeometry.Geometry.Thurston.Models.coord 2).continuous.continuousOn
  let B : ℤ := ⌈2 * R⌉
  have h2 : (Multiplicative.toAdd ⁻¹' Set.Icc (-B) B).Finite :=
    (Set.finite_Icc (-B) B).preimage Multiplicative.toAdd.injective.injOn
  refine (h1.prod h2).subset ?_
  rintro ⟨γ, n⟩ ⟨_, ⟨k, hk, rfl⟩, hl⟩
  dsimp only at hl
  refine ⟨⟨logPoint ((γ, n) • k), ⟨logPoint k, ⟨k, hk, rfl⟩, (logPoint_pants_smul _ _).symm⟩,
    ⟨_, hl, rfl⟩⟩, ?_⟩
  have hk' := hR k (Or.inl hk)
  have hl' := hR _ (Or.inr hl)
  simp only [PiLp.proj_apply, Real.norm_eq_abs, pants_smul_two] at hk' hl'
  have hB : 2 * R ≤ (B : ℝ) := Int.le_ceil _
  obtain ⟨a1, a2⟩ := abs_le.mp hk'
  obtain ⟨b1, b2⟩ := abs_le.mp hl'
  constructor
  · have : ((-B : ℤ) : ℝ) ≤ (Multiplicative.toAdd n : ℤ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((Multiplicative.toAdd n : ℤ) : ℝ) ≤ (B : ℝ) := by linarith
    exact_mod_cast this

theorem pullbackMetric_pants_smul (γ : pantsGroup × Multiplicative ℤ) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (coordinateModelMetric .hyperbolicProduct)
      (MulAction.smulDiffeomorph (n := ∞) (𝓡 3) γ) = coordinateModelMetric .hyperbolicProduct := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hfun : ((MulAction.smulDiffeomorph (n := ∞) (𝓡 3) γ :
      ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates) : ModelCoordinates → ModelCoordinates) =
      mobiusLogMap ((γ.1 : SL(2, ℤ)) : GL (Fin 2) ℝ) (Multiplicative.toAdd γ.2 : ℤ) :=
    rfl
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, hfun]
  exact mobiusLogMap_isometry (Hyperbolic.det_coe_sl_pos γ.1) _ x v w

abbrev PantsQuotient := orbitRel.Quotient (pantsGroup × Multiplicative ℤ) ModelCoordinates

def pantsQuotientGeometry : GeometricStructure (𝓡 3) PantsQuotient :=
  (coordinateGeometricStructure .hyperbolicProduct (by decide)).quotient
    (pantsGroup × Multiplicative ℤ) pullbackMetric_pants_smul (fun h => by cases h)

theorem pantsQuotientGeometry_model : pantsQuotientGeometry.model = .hyperbolicProduct :=
  rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
