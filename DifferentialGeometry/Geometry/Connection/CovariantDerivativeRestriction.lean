module

public import DifferentialGeometry.Geometry.Connection.CovariantDerivativeRegularity
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.OpenRestriction
public import DifferentialGeometry.Topology.Manifold.OpenSubtype

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle TopologicalSpace
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorLieDeriv
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]

section Restriction

local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

variable {U : TopologicalSpace.Opens M}

private theorem totalCovDerivTensor0S_connEnd [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (covU : CovariantDerivative I E (TangentSpace I : U → Type _))
    (hU : ∀ (x : U) (v w : E),
      (covU (tangentConstInChart (𝕜 := ℝ) (I := I) x v) x) w =
        (cov (tangentConstInChart (𝕜 := ℝ) (I := I) (x : M) v) (x : M)) w)
    (x : U) :
    connectionEndomorphismInChartL (𝕜 := ℝ) (I := I) (M := U) covU x (extChartAt I x x) =
      connectionEndomorphismInChartL (𝕜 := ℝ) (I := I) (M := M) cov (x : M)
        (extChartAt I (x : M) (x : M)) := by
  have hxs : (x : M) ∈ (chartAt H (x : M)).source := mem_chart_source H (x : M)
  have hxsU : x ∈ (chartAt H x).source := mem_chart_source H x
  ext X v
  rw [connectionEndomorphismInChartL_apply_of_mem (𝕜 := ℝ) (I := I) _ x
      (mem_extChartAt_target (I := I) x),
    connectionEndomorphismInChartL_apply_of_mem (𝕜 := ℝ) (I := I) _ (x : M)
      (mem_extChartAt_target (I := I) (x : M)),
    extChartAt_to_inv, extChartAt_to_inv,
    TangentBundle.symmL_trivializationAt_eq_core hxsU,
    TangentBundle.symmL_trivializationAt_eq_core hxs,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hxsU,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hxs,
    tangentCoordChange_opens (I := I) x x x hxs]
  have hcoord : (tangentBundleCore I M).coordChange (achart H (x : M))
      (achart H (x : M)) (x : M) = ContinuousLinearMap.id ℝ E := by
    ext w
    exact (tangentBundleCore I M).coordChange_self (achart H (x : M)) (x : M)
      (mem_chart_source H (x : M)) w
  rw [hcoord]
  change (covU (tangentConstInChart x v) x) X =
    (cov (tangentConstInChart (x : M) v) (x : M)) X
  exact hU x v X

private theorem totalCovDerivTensor0S_model_eq {s : ℕ} (U : Opens M)
    (A : (x : M) → Tensor0SSpace s I x)
    (x : U) {y : E} (hy : y ∈ (extChartAt I x).target) :
    tensor0SModelInChart (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := U) s x
        (fun z : U => Tensor0SSpace.ofModel (I := I) (x := z)
          (Tensor0SSpace.toModel (A (z : M)))) y =
      tensor0SModelInChart (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s (x : M) A y := by
  have hsrc := (extChartAt I x).map_target hy
  rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_source] at hsrc
  have hval : (((extChartAt I x).symm y : U) : M) = (extChartAt I (x : M)).symm y := by
    have hyt : I.symm y ∈ (chartAt H x).target := by
      rw [extChartAt_target] at hy
      exact hy.1
    rw [TopologicalSpace.Opens.chartAt_eq] at hyt
    have h := (chartAt H (x : M)).subtypeRestr_symm_apply ⟨x⟩ hyt
    simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans_symm,
      ModelWithCorners.toPartialEquiv_coe_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
      Function.comp_apply, TopologicalSpace.Opens.chartAt_eq] at h ⊢
    exact h
  unfold tensor0SModelInChart
  rw [tensor0SModelAt_opens s x ((extChartAt I x).symm y) hsrc]
  rw [hval]

private theorem totalCovDerivTensor0S_model_center {r : ℕ} (x : M)
    (B : Tensor0SSpace r I x) (c : Fin r → E) :
    tensor0SModelAt (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r x x B c = B c := by
  rw [tensor0SModelAt_apply, TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H x)]
  congr 1
  funext a
  exact (tangentBundleCore I M).coordChange_self (achart H x) x
    (by simp) (c a)

theorem totalCovDerivTensor0S_restrictOpen_of_tangentConst [T2Space M] [T2Space U]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (covU : CovariantDerivative I E (TangentSpace I : U → Type _))
    (hU : ∀ (x : U) (v w : E),
      (covU (tangentConstInChart (𝕜 := ℝ) (I := I) x v) x) w =
        (cov (tangentConstInChart (𝕜 := ℝ) (I := I) (x : M) v) (x : M)) w)
    (s : ℕ) (A : (x : M) → Tensor0SSpace s I x) (x : U) :
    totalCovDerivTensor0S s covU
        (fun z : U => Tensor0SSpace.ofModel (I := I) (x := z)
          (Tensor0SSpace.toModel (A (z : M)))) x =
      Tensor0SSpace.ofModel (I := I) (x := x)
        (Tensor0SSpace.toModel (totalCovDerivTensor0S s cov A (x : M))) := by
  have hxs : (x : M) ∈ (chartAt H (x : M)).source := mem_chart_source H (x : M)
  have hfd : fderivWithin ℝ (tensor0SModelInChart (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := U) s x
        (fun z : U => Tensor0SSpace.ofModel (I := I) (x := z)
          (Tensor0SSpace.toModel (A (z : M))))) (Set.range I) (extChartAt I x x) =
      fderivWithin ℝ (tensor0SModelInChart (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s
        (x : M) A) (Set.range I) (extChartAt I (x : M) (x : M)) := by
    apply Filter.EventuallyEq.fderivWithin_eq_of_mem _
      (extChartAt_target_subset_range x (mem_extChartAt_target (I := I) x))
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with y hy
    exact totalCovDerivTensor0S_model_eq U A x hy
  apply tensor0SSpace_ext (I := I) (s + 1) x
  intro slots
  rw [← totalCovDerivTensor0S_model_center (M := U) x (totalCovDerivTensor0S s covU
      (fun z : U => Tensor0SSpace.ofModel (I := I) (x := z)
        (Tensor0SSpace.toModel (A (z : M)))) x) slots,
    ← totalCovDerivTensor0S_model_center (M := U) x (Tensor0SSpace.ofModel (I := I) (x := x)
      (Tensor0SSpace.toModel (totalCovDerivTensor0S s cov A (x : M)))) slots]
  congr 1
  rw [tensor0SModelAt_opens (s + 1) x x hxs]
  unfold totalCovDerivTensor0S
  rw [tensor0SModelAt_trivializationAt_symm, tensor0SModelAt_trivializationAt_symm, hfd,
    totalCovDerivTensor0S_connEnd cov covU hU x]
  congr 1
  exact tensor0SModelAt_opens s x x hxs (A x)


noncomputable def extendSection (U : Opens M) (σ : Π x : U, V x) : Π x : M, V x := by
  classical
  exact fun y => if hy : y ∈ U then σ ⟨y, hy⟩ else 0

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [∀ (x : M), Module ℝ (V x)]
  [∀ (x : M), IsTopologicalAddGroup (V x)] [∀ (x : M), ContinuousSMul ℝ (V x)]
  [VectorBundle ℝ F V] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private theorem mdifferentiableAt_extendSection
    (U : Opens M) (σ : Π x : U, V x) (x : U)
    (hσ : MDiffAt (fun y : U => (⟨y, σ y⟩ : TotalSpace F V)) x) :
    MDiffAt (fun y : M => (⟨y, extendSection U σ y⟩ : TotalSpace F V)) (x : M) := by
  rw [← mdifferentiableAt_subtype_iff (U := U)
    (f := fun y : M => (⟨y, extendSection U σ y⟩ : TotalSpace F V)) (x := x)]
  apply hσ.congr_of_eventuallyEq
  filter_upwards with y
  simp [extendSection]

noncomputable def _root_.CovariantDerivative.restrictOpen
    (cov : CovariantDerivative I F V) (U : Opens M)
    (σ : Π x : U, V x) (x : U) : TangentSpace I x →L[ℝ] V x :=
  cov (extendSection U σ) x

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
theorem _root_.CovariantDerivative.restrictOpen_apply
    (cov : CovariantDerivative I F V) (U : Opens M)
    (σ : Π x : M, V x) (x : U)
    (hσ : MDiffAt (fun y : M => (⟨y, σ y⟩ : TotalSpace F V)) (x : M)) :
    cov.restrictOpen U (fun y : U => σ y) x = cov σ (x : M) := by
  unfold CovariantDerivative.restrictOpen
  have hσU : MDiffAt (fun y : U => (⟨y, σ y⟩ : TotalSpace F V)) x :=
    (mdifferentiableAt_subtype_iff (U := U)
      (f := fun y : M => (⟨y, σ y⟩ : TotalSpace F V)) (x := x)).mpr hσ
  apply cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
  · exact mdifferentiableAt_extendSection U (fun y : U => σ y) x hσU
  · exact hσ
  · exact Filter.univ_mem
  · filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    simp only [extendSection]
    split_ifs with h
    · rfl
    · exact (h hy).elim



end Restriction

end DifferentialGeometry.Geometry.Connection
