module

public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs
public import DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS.Basic
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Defs

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

local instance (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (leviCivitaConnection (I := I) g) ∞ :=
  LeviCivita_isContMDiff (I := I) g

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private lemma exists_bump_tsupport_in_goodSet
    (α : M) {b₀ : M} (hb₀ : b₀ ∈ chartLeviCivitaGoodSet (I := I) α) :
    ∃ χ : SmoothBumpFunction I b₀,
      tsupport (fun y : M => (χ : M → ℝ) y) ⊆ chartLeviCivitaGoodSet (I := I) α := by
  classical
  have hopen : IsOpen (chartLeviCivitaGoodSet (I := I) α) :=
    chartLeviCivitaGoodSet_isOpen (I := I) α
  have hnhds : chartLeviCivitaGoodSet (I := I) α ∈ 𝓝 b₀ := hopen.mem_nhds hb₀
  obtain ⟨χ, _, hχ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) b₀).mem_iff.mp hnhds
  exact ⟨χ, hχ⟩

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
lemma bumpedChartBasis_contMDiff
    (α : M) {b₀ : M}
    (k : Fin (Module.finrank ℝ E))
    (χ : SmoothBumpFunction I b₀)
    (hχ_tsupp : tsupport (fun y : M => (χ : M → ℝ) y) ⊆
      chartLeviCivitaGoodSet (I := I) α) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun y : M => (χ : M → ℝ) y • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k y)) := by
  classical
  have hChart_baseSet : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVec (I := I) α k)
      (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) α k
  have hGood_sub_baseSet :
      chartLeviCivitaGoodSet (I := I) α ⊆
        (trivializationAt E (TangentSpace I) α).baseSet := by
    intro x hx
    exact chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  have hChart_on_good : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun y : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k y))
      (chartLeviCivitaGoodSet (I := I) α) :=
    hChart_baseSet.mono hGood_sub_baseSet
  have hχ_global : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : M => (χ : M → ℝ) y) :=
    χ.contMDiff
  have hχ_on_good : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y : M => (χ : M → ℝ) y)
      (chartLeviCivitaGoodSet (I := I) α) :=
    hχ_global.contMDiffOn
  exact ContMDiffOn.smul_section_of_tsupport hχ_on_good
    (chartLeviCivitaGoodSet_isOpen (I := I) α) hχ_tsupp hChart_on_good

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covApply_covRS_chartBasis_globalSmoothExtension
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s) (k : Fin (Module.finrank ℝ E))
    {b₀ : M} (hb₀ : b₀ ∈ chartLeviCivitaGoodSet (I := I) α) :
    ∃ (S_k_ext : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
                       fun b : M => TensorRSSpace r s I b⟯),
      ∃ U : Set M, IsOpen U ∧ b₀ ∈ U ∧
        U ⊆ chartLeviCivitaGoodSet (I := I) α ∧
        ∀ y ∈ U,
          (S_k_ext : Π b : M, TensorRSSpace r s I b) y =
            covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
                (leviCivitaConnection (I := I) g))
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) T₀.toSection y := by
  classical
  let _h_top : TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E)
        (fun x : M => TensorRSSpace r s I x)) :=
    tensorRSBundleTopology r s
  let _h_fib : FiberBundle (TensorRSModel r s ℝ E)
      (fun x : M => TensorRSSpace r s I x) :=
    tensorRSBundleFiber r s
  set cov := TensorRSNabla.tensorRSCovariantDerivative I M r s
    (leviCivitaConnection (I := I) g) with hcov_def
  have hT_smooth : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (T% (fun y : M => T₀.toSection y)) :=
    T₀.toSection.contMDiff
  have hT_plus : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
      ((∞ : WithTop ℕ∞) + 1)
      (T% (fun y : M => T₀.toSection y)) := by
    rw [show ((∞ : WithTop ℕ∞) + 1) = ∞ from rfl]
    exact hT_smooth
  have hChart_baseSet : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVec (I := I) α k)
      (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) α k
  have hGood_sub_baseSet :
      chartLeviCivitaGoodSet (I := I) α ⊆
        (trivializationAt E (TangentSpace I) α).baseSet := by
    intro y hy
    exact chartLeviCivitaGoodSet_mem_baseSet (I := I) hy
  have hChart_on_good : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun y : M =>
        DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k y))
      (chartLeviCivitaGoodSet (I := I) α) :=
    hChart_baseSet.mono hGood_sub_baseSet
  obtain ⟨Xext, hXext⟩ := _root_.exists_contMDiffSection_eqOn_nhd
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) (ι := Unit)
    (s := fun _ y =>
      DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k y)
    (fun _ => hChart_on_good) (chartLeviCivitaGoodSet_isOpen (I := I) α) hb₀
  have hXext_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun y : M => Xext Unit.unit y)) :=
    (Xext Unit.unit).contMDiff
  have hSk_univ : ContMDiffOn I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (T% (fun y : M =>
        covApply cov (fun z : M => Xext Unit.unit z) T₀.toSection y))
      Set.univ :=
    covApply_contMDiffOn (cov := cov) hXext_smooth hT_plus
  have hSk_global : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (T% (fun y : M =>
        covApply cov (fun z : M => Xext Unit.unit z) T₀.toSection y)) := by
    intro y
    exact (hSk_univ y (Set.mem_univ y)).contMDiffAt Filter.univ_mem
  let S : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
      fun b : M => TensorRSSpace r s I b⟯ :=
    { toFun := fun y : M =>
        covApply cov (fun z : M => Xext Unit.unit z) T₀.toSection y
      contMDiff_toFun := hSk_global }
  obtain ⟨W, hW_nhds, hW_eq⟩ := Filter.eventually_iff_exists_mem.mp hXext
  obtain ⟨V_open, hV_sub_W, hV_open_isOpen, hb₀_in_V_open⟩ :=
    mem_nhds_iff.mp hW_nhds
  refine ⟨S, V_open ∩ chartLeviCivitaGoodSet (I := I) α,
    hV_open_isOpen.inter (chartLeviCivitaGoodSet_isOpen (I := I) α),
    ⟨hb₀_in_V_open, hb₀⟩, fun y hy => hy.2, ?_⟩
  intro y hyU
  have hXy : Xext Unit.unit y =
      DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k y :=
    hW_eq y (hV_sub_W hyU.1) Unit.unit
  change covApply cov (fun z : M => Xext Unit.unit z) T₀.toSection y =
    covApply cov
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k)
      T₀.toSection y
  simp only [covApply_apply, hXy]

end Connection
end Geometry
end DifferentialGeometry

end
