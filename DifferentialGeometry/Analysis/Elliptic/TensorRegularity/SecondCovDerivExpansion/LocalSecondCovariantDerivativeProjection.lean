module

public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.ComponentSecondFormula
public import DifferentialGeometry.Geometry.Connection.CovApplyCovRSChartBasisExtension
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.LocalCongruence

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity

local instance localSecondCovariantDerivative_leviCivitaConnectionSmooth
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    [T2Space N] [BoundarylessManifold J N]
    (g : SmoothRiemannianMetric J N) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := J) g) ∞ :=
  DifferentialGeometry.Geometry.Connection.LeviCivita_eq_leviCivitaConnection (I := J) g ▸
    DifferentialGeometry.Geometry.Connection.LeviCivita_isContMDiff (I := J) g


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart

def packageAsCc
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
                fun b : M => TensorRSSpace r s I b⟯) :
    SmoothCcTensor g r s where
  toSection := S
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma packageAsCc_toSection
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
                fun b : M => TensorRSSpace r s I b⟯) :
    (packageAsCc (I := I) (M := M) g r s S).toSection = S := rfl

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_chartProjection_secondCovDeriv_eq_covDerivComponentEuclid
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (k l : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b₀ : M} (hb₀ : b₀ ∈ chartLeviCivitaGoodSet (I := I) α) :
    ∃ S_k_ext : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
                       fun b : M => TensorRSSpace r s I b⟯,
    ∃ U : Set M, IsOpen U ∧ b₀ ∈ U ∧ U ⊆ chartLeviCivitaGoodSet (I := I) α ∧
      ∀ b ∈ U,
        tensorChartComponentProjection (E := E) r s Idx Jdx
            ((trivializationAt (TensorRSModel r s ℝ E)
                (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
              ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                  (leviCivitaConnection (I := I) g)).toFun
                (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
                  (leviCivitaConnection (I := I) g))
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) T₀.toSection) b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b))) =
        covDerivComponentEuclid (I := I) (M := M) g r s α
          (packageAsCc (I := I) (M := M) g r s S_k_ext) l Idx Jdx
          ((toEuclidean (E := E)) ((extChartAt I α) b)) := by
  classical
  let _h_top : TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E)
        (fun x : M => TensorRSSpace r s I x)) :=
    tensorRSBundleTopology r s
  let _h_fib : FiberBundle (TensorRSModel r s ℝ E)
      (fun x : M => TensorRSSpace r s I x) :=
    tensorRSBundleFiber r s
  obtain ⟨S_k_ext, U, hU_open, hb₀_U, hU_sub_good, hU_eq⟩ :=
    covApply_covRS_chartBasis_globalSmoothExtension
      (I := I) (M := M) g r s α T₀ k (b₀ := b₀) hb₀
  refine ⟨S_k_ext, U, hU_open, hb₀_U, hU_sub_good, ?_⟩
  intro b hb_U
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α := hU_sub_good hb_U
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb_good
  set cov := TensorRSNabla.tensorRSCovariantDerivative I M r s
    (leviCivitaConnection (I := I) g) with hcov_def
  set σ : Π y : M, TensorRSSpace r s I y :=
    covApply cov (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) T₀.toSection with hσ_def
  set σ' : Π y : M, TensorRSSpace r s I y :=
    fun y : M => (S_k_ext : Π y' : M, TensorRSSpace r s I y') y with hσ'_def
  set S_k_packed : SmoothCcTensor g r s :=
    packageAsCc (I := I) (M := M) g r s S_k_ext with hS_k_packed_def
  have hσ'_eq_packed :
      σ' = (fun y : M => S_k_packed.toSection y) := by
    funext y
    simp [hσ'_def, hS_k_packed_def, packageAsCc_toSection]
  have hagree_σ_σ' : ∀ᶠ y in 𝓝 b, σ y = σ' y := by
    have hU_nhds : U ∈ 𝓝 b := hU_open.mem_nhds hb_U
    refine Filter.eventually_of_mem hU_nhds (fun y hy_U => ?_)
    have hSk_y :
        (S_k_ext : Π y' : M, TensorRSSpace r s I y') y =
          covApply cov (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) T₀.toSection y :=
      hU_eq y hy_U
    change covApply cov (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) T₀.toSection y =
        (S_k_ext : Π y' : M, TensorRSSpace r s I y') y
    exact hSk_y.symm
  have hσ'_total_smooth :
      ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) y (σ' y)) :=
    S_k_ext.contMDiff
  have hσ'_total_mdiff :
      MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
        (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) y (σ' y)) b :=
    (hσ'_total_smooth b).mdifferentiableAt (by simp)
  have htotal_agree :
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) y (σ y)) =ᶠ[𝓝 b]
        (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) y (σ' y)) := by
    refine hagree_σ_σ'.mono (fun y hy => ?_)
    change TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (σ y) =
      TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (σ' y)
    rw [hy]
  have hσ_total_mdiff :
      MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
        (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) y (σ y)) b :=
    (htotal_agree.mdifferentiableAt_iff (𝕜 := ℝ) (I := I)
      (I' := I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))).mpr hσ'_total_mdiff
  have hcov_local : cov.toFun σ b = cov.toFun σ' b :=
    tensorRSCovariantDerivative_congr_of_eventuallyEq
      (I := I) (M := M) g r s
      (σ := σ) (σ' := σ') (x := b) hagree_σ_σ' hσ_total_mdiff hσ'_total_mdiff
  have hcov_local_at_v :
      cov.toFun σ b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) =
      cov.toFun σ' b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) := by
    rw [hcov_local]
  have hcov_σ'_eq_packed :
      cov.toFun σ' b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) =
      cov.toFun (fun y : M => S_k_packed.toSection y) b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) := by
    rw [hσ'_eq_packed]
  have hcov_tensor :
      cov.toFun (fun y : M => S_k_packed.toSection y) b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) =
      tensorCovDerivAt (I := I) (M := M) g r s S_k_packed b
        (tangentSpaceModelContinuousLinearEquiv (I := I) b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) := by
    rw [hcov_def, tensorCovDerivAt_def]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hcov_chart :
      tensorCovDerivAt (I := I) (M := M) g r s S_k_packed b
        (tangentSpaceModelContinuousLinearEquiv (I := I) b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) =
      chartTensorRSCovariantDerivative (I := I) r s g α S_k_packed.toSection
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l) b :=
    tensorCovDerivAt_eq_chartTensorRSCovariantDerivative
      (I := I) (M := M) g r s S_k_packed α l (b := b) hb_good
  have hinner :
      cov.toFun σ b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) =
      chartTensorRSCovariantDerivative (I := I) r s g α S_k_packed.toSection
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l) b := by
    rw [hcov_local_at_v, hcov_σ'_eq_packed, hcov_tensor, hcov_chart]
  rw [hinner]
  rw [covDerivComponentEuclid_def]
  have hsymm_te :
      (toEuclidean (E := E)).symm
        ((toEuclidean (E := E)) ((extChartAt I α) b)) =
        (extChartAt I α) b :=
    (toEuclidean (E := E)).symm_apply_apply _
  have hleft_inv : (extChartAt I α).symm ((extChartAt I α) b) = b :=
    (extChartAt I α).left_inv hb_source
  rw [hsymm_te, hleft_inv]

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry

end
