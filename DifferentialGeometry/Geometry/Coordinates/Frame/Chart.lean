module

public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import DifferentialGeometry.Geometry.Bundle.TangentSpace
public import DifferentialGeometry.Analysis.Multilinear.Coordinates.ModelBasis

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Coordinates.Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [Module.Finite ℝ E] in
lemma trivializationAt_baseSet_eq_chartAt_source (x₀ : M) :
    (trivializationAt E (TangentSpace I) x₀).baseSet =
      (chartAt H x₀).source :=
  rfl

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
lemma extChartAt_source_eq_chartAt_source (x₀ : M) :
    (extChartAt I x₀).source = (chartAt H x₀).source := by
  rw [extChartAt_source]

omit [Module.Finite ℝ E] in
lemma extChartAt_symm_mem_trivializationAt_baseSet (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) :
    (extChartAt I x₀).symm y ∈
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  have hsource : (extChartAt I x₀).symm y ∈ (extChartAt I x₀).source :=
    (extChartAt I x₀).map_target hy
  rw [extChartAt_source_eq_chartAt_source (I := I)] at hsource
  exact hsource

def centeredChartTangentEquiv (x : M) : TangentSpace I x ≃L[ℝ] E :=
  (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)

def centeredChartTangentBasis (x : M) :
    Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
  (Analysis.Multilinear.Coordinates.chartModelBasis E).map
    (centeredChartTangentEquiv (I := I) x).symm.toLinearEquiv

omit [Module.Finite ℝ E] in
@[simp] lemma centeredChartTangentEquiv_apply (x : M) (v : TangentSpace I x) :
    centeredChartTangentEquiv (I := I) x v =
      tangentSpaceModelContinuousLinearEquiv (I := I) x v := by
  rw [tangentSpaceModelContinuousLinearEquiv_apply]
  rw [centeredChartTangentEquiv]
  rw [Trivialization.coe_continuousLinearEquivAt_eq]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
    (b₀ := x) (b := x) (mem_chart_source H x)]
  exact (tangentBundleCore I M).coordChange_self (achart H x) x
    (by rw [tangentBundleCore_baseSet, coe_achart]; exact mem_chart_source H x) v

omit [Module.Finite ℝ E] in
@[simp] lemma centeredChartTangentEquiv_symm_apply (x : M) (v : E) :
    (centeredChartTangentEquiv (I := I) x).symm v = v := by
  let vT : TangentSpace I x := v
  change (centeredChartTangentEquiv (I := I) x).symm v = vT
  apply (centeredChartTangentEquiv (I := I) x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have hv : centeredChartTangentEquiv (I := I) x vT = v := by
    rw [centeredChartTangentEquiv_apply,
      tangentSpaceModelContinuousLinearEquiv_apply]
  exact hv.symm

@[simp] lemma centeredChartTangentBasis_apply (x : M)
    (i : Fin (Module.finrank ℝ E)) :
    centeredChartTangentBasis (I := I) x i =
      (centeredChartTangentEquiv (I := I) x).symm (Analysis.Multilinear.Coordinates.chartModelBasis E i) := by
  rfl

lemma tangent_model_equiv_centered_chart_basis (x : M)
    (i : Fin (Module.finrank ℝ E)) :
    tangentSpaceModelContinuousLinearEquiv (I := I) x
        (centeredChartTangentBasis (I := I) x i) =
      Analysis.Multilinear.Coordinates.chartModelBasis E i := by
  calc
    tangentSpaceModelContinuousLinearEquiv (I := I) x
        (centeredChartTangentBasis (I := I) x i) =
      centeredChartTangentEquiv (I := I) x
        (centeredChartTangentBasis (I := I) x i) := by
          exact (centeredChartTangentEquiv_apply (I := I) x _).symm
    _ = Analysis.Multilinear.Coordinates.chartModelBasis E i := by
      rw [centeredChartTangentBasis_apply, ContinuousLinearEquiv.apply_symm_apply]

lemma tangent_model_equiv_symm_chart_basis (x : M)
    (i : Fin (Module.finrank ℝ E)) :
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
        (Analysis.Multilinear.Coordinates.chartModelBasis E i) =
      centeredChartTangentBasis (I := I) x i := by
  apply (tangentSpaceModelContinuousLinearEquiv (I := I) x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,
    tangent_model_equiv_centered_chart_basis]

@[simp] lemma centeredChartTangentBasis_repr (x : M) (v : TangentSpace I x) :
    (centeredChartTangentBasis (I := I) x).repr v =
      (Analysis.Multilinear.Coordinates.chartModelBasis E).repr (centeredChartTangentEquiv (I := I) x v) := by
  simp only [centeredChartTangentBasis, Module.Basis.map_repr,
    LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_symm_toLinearEquiv,
    ContinuousLinearEquiv.symm_symm]

def chartBasisVecFiber (x₀ : M) (i : Fin (Module.finrank ℝ E)) (x : M) :
    TangentSpace I x :=
  (trivializationAt E (TangentSpace I) x₀).symmL ℝ x ((Analysis.Multilinear.Coordinates.chartModelBasis E) i)

theorem localFrame_eq_chartBasisVec
    (alpha : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) alpha).baseSet)
    (i : Fin (Module.finrank Real E)) :
    (trivializationAt E (TangentSpace I) alpha).localFrame
        (Analysis.Multilinear.Coordinates.chartModelBasis E) i x =
      chartBasisVecFiber (I := I) alpha i x := by
  rw [(trivializationAt E (TangentSpace I) alpha).localFrame_apply_of_mem_baseSet
    (Analysis.Multilinear.Coordinates.chartModelBasis E) hx]
  rw [Bundle.Trivialization.basisAt, Module.Basis.map_apply]
  change ((trivializationAt E (TangentSpace I) alpha).linearEquivAt Real x hx).symm
      (Analysis.Multilinear.Coordinates.chartModelBasis E i) =
    (trivializationAt E (TangentSpace I) alpha).symmL Real x (Analysis.Multilinear.Coordinates.chartModelBasis E i)
  rw [(trivializationAt E (TangentSpace I) alpha).symmL_apply hx]
  rfl

def chartBasisVec (x₀ : M) (i : Fin (Module.finrank ℝ E)) :
    M → TotalSpace E (TangentSpace I : M → Type _) :=
  fun x => TotalSpace.mk' E x (chartBasisVecFiber (I := I) x₀ i x)

@[simp] lemma chartBasisVec_proj (x₀ : M) (i : Fin (Module.finrank ℝ E)) (x : M) :
    (chartBasisVec (I := I) x₀ i x).proj = x := rfl

@[simp] lemma chartBasisVec_snd (x₀ : M) (i : Fin (Module.finrank ℝ E)) (x : M) :
    (chartBasisVec (I := I) x₀ i x).2 = chartBasisVecFiber (I := I) x₀ i x := rfl

lemma trivializationAt_chartBasisVec_snd
    (x₀ : M) (i : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    (trivializationAt E (TangentSpace I) x₀
        ⟨x, chartBasisVecFiber (I := I) x₀ i x⟩).2
      = (Analysis.Multilinear.Coordinates.chartModelBasis E) i := by
  have h := (trivializationAt E (TangentSpace I) x₀).apply_mk_symm hx
    ((Analysis.Multilinear.Coordinates.chartModelBasis E) i)
  rw [chartBasisVecFiber, Trivialization.symmL_apply _ hx]
  exact congrArg Prod.snd h

lemma chartBasisVec_contMDiffOn
    (x₀ : M) (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (chartBasisVec (I := I) x₀ i)
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  have hiff :=
    ((trivializationAt E (TangentSpace I) x₀)).contMDiffOn_section_baseSet_iff
      (IB := I) (n := ∞) (s := fun x => chartBasisVecFiber (I := I) x₀ i x)
  refine hiff.mpr ?_
  have hconst : ContMDiffOn I 𝓘(ℝ, E) ∞
      (fun _ : M => (Analysis.Multilinear.Coordinates.chartModelBasis E) i)
      (trivializationAt E (TangentSpace I) x₀).baseSet :=
    contMDiffOn_const
  refine hconst.congr ?_
  intro x hx
  exact (trivializationAt_chartBasisVec_snd (I := I) x₀ i hx)

lemma chartAlphaFrame_section_contMDiffOn
    (α : M) (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I I.tangent ∞
      (fun b : M => TotalSpace.mk' E b
        ((trivializationAt E (TangentSpace I) α).symmL ℝ b
          (Analysis.Multilinear.Coordinates.chartModelBasis E i)))
      (chartAt H α).source := by
  have h_baseSet :
      (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source :=
    TangentBundle.trivializationAt_baseSet (I := I) α
  rw [← h_baseSet]
  refine (chartBasisVec_contMDiffOn (I := I) α i).congr ?_
  intro b hb
  simp only [chartBasisVec, chartBasisVecFiber,
    Trivialization.symmL_apply _ hb]

def chartBasisFamily (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
  (Analysis.Multilinear.Coordinates.chartModelBasis E).map
    (ContinuousLinearEquiv.toLinearEquiv
      ((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x hx).symm)

lemma chartBasisFamily_apply (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (i : Fin (Module.finrank ℝ E)) :
    chartBasisFamily (I := I) x₀ hx i =
      chartBasisVecFiber (I := I) x₀ i x := by
  unfold chartBasisFamily chartBasisVecFiber
  rw [Module.Basis.map_apply]
  exact congrFun ((trivializationAt E (TangentSpace I) x₀).symm_continuousLinearEquivAt_eq hx)
    ((Analysis.Multilinear.Coordinates.chartModelBasis E) i)

lemma chartBasisFamily_linearIndependent (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    LinearIndependent ℝ
      (fun i : Fin (Module.finrank ℝ E) =>
        chartBasisVecFiber (I := I) x₀ i x) := by
  have h := (chartBasisFamily (I := I) x₀ hx).linearIndependent
  have hcongr : (chartBasisFamily (I := I) x₀ hx : Fin (Module.finrank ℝ E) → TangentSpace I x)
      = fun i => chartBasisVecFiber (I := I) x₀ i x := by
    funext i
    exact chartBasisFamily_apply (I := I) x₀ hx i
  rw [← hcongr]
  exact h

theorem mfderiv_chartModelBasis_eq_sum
    (f : E → M) {x : E} (hf : MDifferentiableAt (modelWithCornersSelf ℝ E) I f x)
    (y₀ : M) (hy : f x ∈ (trivializationAt E (TangentSpace I) y₀).baseSet)
    (i : Fin (Module.finrank ℝ E)) :
    mfderiv (modelWithCornersSelf ℝ E) I f x ((Analysis.Multilinear.Coordinates.chartModelBasis E) i) =
      ∑ k, (LinearMap.toMatrix (Analysis.Multilinear.Coordinates.chartModelBasis E) (Analysis.Multilinear.Coordinates.chartModelBasis E)
            (fderiv ℝ (fun z : E => extChartAt I y₀ (f z)) x).toLinearMap) k i •
        chartBasisVecFiber (I := I) y₀ k (f x) := by
  have hy_chart : f x ∈ (chartAt H y₀).source := by
    simpa only [trivializationAt_baseSet_eq_chartAt_source (I := I)] using hy
  have hchart : MDifferentiableAt I (modelWithCornersSelf ℝ E) (extChartAt I y₀) (f x) :=
    mdifferentiableAt_extChartAt (I := I) (x := y₀) (y := f x) hy_chart
  have hchain :
      fderiv ℝ (fun z : E => extChartAt I y₀ (f z)) x =
        (mfderiv I (modelWithCornersSelf ℝ E) (extChartAt I y₀) (f x)).comp
          (mfderiv (modelWithCornersSelf ℝ E) I f x) := by
    have hchain' := mfderiv_comp (I := (modelWithCornersSelf ℝ E)) (I' := I) (I'' := (modelWithCornersSelf ℝ E))
      (g := extChartAt I y₀) (f := f) (x := x) hchart hf
    rw [mfderiv_eq_fderiv] at hchain'
    exact hchain'
  let T₀ : Trivialization E (π E (TangentSpace I : M → Type _)) :=
    trivializationAt E (TangentSpace I) y₀
  apply (T₀.continuousLinearEquivAt ℝ (f x) hy).injective
  have hrepr :
      (fderiv ℝ (fun z : E => extChartAt I y₀ (f z)) x) ((Analysis.Multilinear.Coordinates.chartModelBasis E) i) =
        ∑ k, (LinearMap.toMatrix (Analysis.Multilinear.Coordinates.chartModelBasis E) (Analysis.Multilinear.Coordinates.chartModelBasis E)
              (fderiv ℝ (fun z : E => extChartAt I y₀ (f z)) x).toLinearMap) k i •
          (Analysis.Multilinear.Coordinates.chartModelBasis E) k := by
    simp only [LinearMap.toMatrix_apply]
    exact
      (((Analysis.Multilinear.Coordinates.chartModelBasis E).sum_repr
        ((fderiv ℝ (fun z : E => extChartAt I y₀ (f z)) x)
          ((Analysis.Multilinear.Coordinates.chartModelBasis E) i))).symm)
  calc
    T₀.continuousLinearEquivAt ℝ (f x) hy
        (mfderiv (modelWithCornersSelf ℝ E) I f x ((Analysis.Multilinear.Coordinates.chartModelBasis E) i))
        = (fderiv ℝ (fun z : E => extChartAt I y₀ (f z)) x)
            ((Analysis.Multilinear.Coordinates.chartModelBasis E) i) := by
          rw [Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ) T₀ hy]
          rw [TangentBundle.continuousLinearMapAt_trivializationAt
            (I := I) (x₀ := y₀) (x := f x) hy_chart]
          rw [hchain]
          rfl
    _ = ∑ k, (LinearMap.toMatrix (Analysis.Multilinear.Coordinates.chartModelBasis E) (Analysis.Multilinear.Coordinates.chartModelBasis E)
          (fderiv ℝ (fun z : E => extChartAt I y₀ (f z)) x).toLinearMap) k i •
            (Analysis.Multilinear.Coordinates.chartModelBasis E) k := hrepr
    _ = T₀.continuousLinearEquivAt ℝ (f x) hy
          (∑ k, (LinearMap.toMatrix (Analysis.Multilinear.Coordinates.chartModelBasis E) (Analysis.Multilinear.Coordinates.chartModelBasis E)
              (fderiv ℝ (fun z : E => extChartAt I y₀ (f z)) x).toLinearMap) k i •
            chartBasisVecFiber (I := I) y₀ k (f x)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [map_smul]
          have hbasis :
              chartBasisVecFiber (I := I) y₀ k (f x) =
                (T₀.continuousLinearEquivAt ℝ (f x) hy).symm
                  ((Analysis.Multilinear.Coordinates.chartModelBasis E) k) := by
            unfold chartBasisVecFiber
            exact (congrFun (T₀.symm_continuousLinearEquivAt_eq hy)
              ((Analysis.Multilinear.Coordinates.chartModelBasis E) k)).symm
          rw [hbasis, ContinuousLinearEquiv.apply_symm_apply]

end DifferentialGeometry.Geometry.Coordinates.Frame
