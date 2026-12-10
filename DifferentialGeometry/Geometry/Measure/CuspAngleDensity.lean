module

public import Mathlib.Analysis.Matrix.Order
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.HaarBasis
public import DifferentialGeometry.Geometry.Measure.TorusAngleMeasure
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Function Matrix
open DifferentialGeometry.Analysis.Integration.Measure.Chart DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff ENNReal Real

namespace DifferentialGeometry.Geometry.Measure

local notation "E₂" => EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

local instance CuspAngleDensity.instMeasE₂ : MeasurableSpace E₂ := borel E₂
private local instance instBorelE₂ : BorelSpace E₂ := ⟨rfl⟩
local instance CuspAngleDensity.instMeasE₃ : MeasurableSpace E₃ := borel E₃
private local instance instBorelE₃ : BorelSpace E₃ := ⟨rfl⟩

def cuspCoordEquiv : E₃ ≃L[ℝ] E₂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
  { toFun := fun v => ((WithLp.toLp 2 (fun _ => v 0), WithLp.toLp 2 (fun _ => v 1)), v 2)
    invFun := fun p => WithLp.toLp 2 ![p.1.1 0, p.1.2 0, p.2]
    map_add' := fun v w => by
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · ext i; simp
      · ext i; simp
      · simp
    map_smul' := fun c v => by
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · ext i; simp
      · ext i; simp
      · simp
    left_inv := fun v => by
      ext i
      fin_cases i <;> simp
    right_inv := fun p => by
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · ext i; rw [Subsingleton.elim i 0]; simp
      · ext i; rw [Subsingleton.elim i 0]; simp
      · simp }

@[simp] theorem cuspCoordEquiv_apply_snd (v : E₃) : (cuspCoordEquiv v).2 = v 2 := rfl

def cuspModelForm (gT : SmoothRiemannianMetric torusModel Topology.Torus) (u : E₂) (s : ℝ) :
    LinearMap.BilinForm ℝ (E₂ × ℝ) :=
  Real.exp (-s) • ((gT.inner (Measure.torusAngleParam u)).toLinearMap₁₂.compl₁₂
      (mfderiv 𝓘(ℝ, E₂) torusModel Measure.torusAngleParam u).toLinearMap
      (mfderiv 𝓘(ℝ, E₂) torusModel Measure.torusAngleParam u).toLinearMap).compl₁₂
      (LinearMap.fst ℝ E₂ ℝ) (LinearMap.fst ℝ E₂ ℝ) +
    (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.snd ℝ E₂ ℝ) (LinearMap.snd ℝ E₂ ℝ)

theorem cuspModelForm_apply (gT : SmoothRiemannianMetric torusModel Topology.Torus) (u : E₂) (s : ℝ)
    (x y : E₂ × ℝ) :
    cuspModelForm gT u s x y = Real.exp (-s) * gT.inner (Measure.torusAngleParam u)
      (mfderiv 𝓘(ℝ, E₂) torusModel Measure.torusAngleParam u x.1)
      (mfderiv 𝓘(ℝ, E₂) torusModel Measure.torusAngleParam u y.1) + x.2 * y.2 :=
  rfl

def cuspProdBasis : Module.Basis (Fin (Module.finrank ℝ E₂) ⊕ Fin 1) ℝ (E₂ × ℝ) :=
  (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E₂).prod (Module.Basis.singleton (Fin 1) ℝ)

theorem torusAngle_inner_zero_right (gT : SmoothRiemannianMetric torusModel Topology.Torus) (u x : E₂) :
    gT.inner (Measure.torusAngleParam u) (mfderiv 𝓘(ℝ, E₂) torusModel Measure.torusAngleParam u x)
      (mfderiv 𝓘(ℝ, E₂) torusModel Measure.torusAngleParam u 0) = 0 := by
  rw [ContinuousLinearMap.map_zero, ContinuousLinearMap.map_zero]

theorem torusAngle_inner_zero_left (gT : SmoothRiemannianMetric torusModel Topology.Torus) (u x : E₂) :
    gT.inner (Measure.torusAngleParam u) (mfderiv 𝓘(ℝ, E₂) torusModel Measure.torusAngleParam u 0)
      (mfderiv 𝓘(ℝ, E₂) torusModel Measure.torusAngleParam u x) = 0 := by
  rw [ContinuousLinearMap.map_zero, ContinuousLinearMap.map_zero, _root_.zero_apply]

theorem toMatrix_cuspModelForm (gT : SmoothRiemannianMetric torusModel Topology.Torus) (u : E₂) (s : ℝ) :
    LinearMap.BilinForm.toMatrix cuspProdBasis (cuspModelForm gT u s) =
      fromBlocks (Real.exp (-s) • Analysis.Integration.Measure.Parametric.paramGramMatrix gT Measure.torusAngleParam u) 0 0 1 := by
  ext (i | i) (j | j)
  · simp [LinearMap.BilinForm.toMatrix_apply, cuspModelForm_apply, cuspProdBasis]
  · rw [LinearMap.BilinForm.toMatrix_apply, cuspModelForm_apply, fromBlocks_apply₁₂]
    simp only [cuspProdBasis, Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inr_fst,
      Module.Basis.prod_apply_inl_snd, Module.Basis.prod_apply_inr_snd]
    erw [torusAngle_inner_zero_right]
    simp
  · rw [LinearMap.BilinForm.toMatrix_apply, cuspModelForm_apply, fromBlocks_apply₂₁]
    simp only [cuspProdBasis, Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inr_fst,
      Module.Basis.prod_apply_inl_snd, Module.Basis.prod_apply_inr_snd]
    erw [torusAngle_inner_zero_left]
    simp
  · rw [LinearMap.BilinForm.toMatrix_apply, cuspModelForm_apply, fromBlocks_apply₂₂]
    simp only [cuspProdBasis, Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd]
    erw [torusAngle_inner_zero_left]
    obtain rfl := Subsingleton.elim i j
    simp

theorem finrank_torusModelSpace' : Module.finrank ℝ E₂ = 2 := by
  simp [Module.finrank_prod]

theorem det_toMatrix_cuspModelForm (gT : SmoothRiemannianMetric torusModel Topology.Torus) (u : E₂) (s : ℝ) :
    (LinearMap.BilinForm.toMatrix cuspProdBasis (cuspModelForm gT u s)).det =
      Real.exp (-s) ^ 2 * (Analysis.Integration.Measure.Parametric.paramGramMatrix gT Measure.torusAngleParam u).det := by
  have h2 : Real.exp (-s) ^ Module.finrank ℝ E₂ = Real.exp (-s) ^ 2 := by
    rw [finrank_torusModelSpace']
  rw [toMatrix_cuspModelForm, det_fromBlocks_zero₂₁, det_one, mul_one, det_smul, Fintype.card_fin,
    h2]

def cuspIndexEquiv : Fin (Module.finrank ℝ E₂) ⊕ Fin 1 ≃ Fin (Module.finrank ℝ E₃) :=
  Fintype.equivOfCardEq (by simp [Module.finrank_prod])

def cuspAngleBasis : Module.Basis (Fin (Module.finrank ℝ E₃)) ℝ E₃ :=
  (cuspProdBasis.map cuspCoordEquiv.symm.toLinearEquiv).reindex cuspIndexEquiv

def cuspAngleConstant : ℝ :=
  |cuspAngleBasis.det (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E₃)|

theorem cuspAngleConstant_nonneg : 0 ≤ cuspAngleConstant := abs_nonneg _

theorem det_toMatrix_cuspAngleBasis (B : LinearMap.BilinForm ℝ (E₂ × ℝ)) :
    (LinearMap.BilinForm.toMatrix cuspAngleBasis
        (B.compl₁₂ cuspCoordEquiv.toLinearMap cuspCoordEquiv.toLinearMap)).det =
      (LinearMap.BilinForm.toMatrix cuspProdBasis B).det := by
  have h : LinearMap.BilinForm.toMatrix cuspAngleBasis
      (B.compl₁₂ cuspCoordEquiv.toLinearMap cuspCoordEquiv.toLinearMap) =
      reindex cuspIndexEquiv cuspIndexEquiv (LinearMap.BilinForm.toMatrix cuspProdBasis B) := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, cuspAngleBasis]
  rw [h, det_reindex_self]

theorem sqrt_det_toMatrix_cuspModelForm_comp (gT : SmoothRiemannianMetric torusModel Topology.Torus)
    (u : E₂) (s : ℝ) :
    Real.sqrt (LinearMap.BilinForm.toMatrix (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E₃)
        ((cuspModelForm gT u s).compl₁₂ cuspCoordEquiv.toLinearMap cuspCoordEquiv.toLinearMap)).det =
      cuspAngleConstant * (Real.exp (-s) * Analysis.Integration.Measure.Parametric.paramDensity gT Measure.torusAngleParam u) := by
  rw [LinearMap.BilinForm.sqrt_det_toMatrix_basis_change _ cuspAngleBasis, det_toMatrix_cuspAngleBasis,
    det_toMatrix_cuspModelForm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  rfl

theorem addHaar_basis_singleton_real : (Module.Basis.singleton (Fin 1) ℝ).addHaar = volume := by
  rw [Module.Basis.addHaar_eq_iff, Module.Basis.coe_parallelepiped]
  have h := parallelepiped_orthonormalBasis_one_dim (OrthonormalBasis.singleton (Fin 1) ℝ)
  have hc : ⇑(OrthonormalBasis.singleton (Fin 1) ℝ) = ⇑(Module.Basis.singleton (Fin 1) ℝ) := by
    funext i
    simp
  rw [hc] at h
  rcases h with h | h <;> erw [h] <;> simp

theorem smul_modelHaar_eq_map_prod :
    ENNReal.ofReal cuspAngleConstant • modelHaar (E := E₃) =
      Measure.map cuspCoordEquiv.symm ((modelHaar (E := E₂)).prod volume) := by
  have h1 : ENNReal.ofReal cuspAngleConstant • modelHaar (E := E₃) = cuspAngleBasis.addHaar :=
    Module.Basis.det_smul_addHaar cuspAngleBasis _
  rw [h1, cuspAngleBasis, Module.Basis.addHaar_reindex, ← Module.Basis.map_addHaar,
    cuspProdBasis, Module.Basis.prod_addHaar, addHaar_basis_singleton_real]
  rfl

theorem setLIntegral_smul_modelHaar_eq {K : Set E₃} (hK : MeasurableSet K)
    {F : E₂ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v in K, F (cuspCoordEquiv v) ∂(ENNReal.ofReal cuspAngleConstant • modelHaar (E := E₃)) =
      ∫⁻ w in cuspCoordEquiv.symm ⁻¹' K, F w ∂((modelHaar (E := E₂)).prod volume) := by
  rw [smul_modelHaar_eq_map_prod]
  have h := setLIntegral_map (μ := (modelHaar (E := E₂)).prod volume) hK
    (hF.comp cuspCoordEquiv.continuous.measurable) cuspCoordEquiv.symm.continuous.measurable
  simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

end DifferentialGeometry.Geometry.Measure
