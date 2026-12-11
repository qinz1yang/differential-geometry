module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Support
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs
public import DifferentialGeometry.Analysis.Calculus.ChartPushforward
public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Geometry.Coordinates.Tensor.Components.Defs

@[expose] public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Geometry.Coordinates.Tensor




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

section NormedComponents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma dualCoordinateProductMultilinearMap_apply (r : ℕ)
    (Idx : Fin r → Fin (Module.finrank ℝ E)) (v : Fin r → E) :
    Components.dualCoordinateProductMultilinearMap (E := E) r Idx v =
      ∏ k : Fin r, ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord (Idx k)) (v k) := by
  classical
  unfold Components.dualCoordinateProductMultilinearMap
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma dualCoordinateProductMultilinearMap_apply_basis_tuple (r : ℕ)
    (Idx Jdx : Fin r → Fin (Module.finrank ℝ E)) :
    Components.dualCoordinateProductMultilinearMap (E := E) r Idx
        (fun k : Fin r => DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (Jdx k)) =
      if Idx = Jdx then (1 : ℝ) else 0 := by
  classical
  rw [dualCoordinateProductMultilinearMap_apply]
  by_cases hEq : Idx = Jdx
  · subst hEq
    rw [ite_eq_left rfl]
    have hone : ∀ k : Fin r,
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord (Idx k)) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (Idx k)) = 1 := by
      intro k
      rw [Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, ite_eq_left rfl]
    rw [Finset.prod_congr rfl (fun k _ => hone k)]
    simp
  · rw [ite_eq_right hEq]
    have h_exists : ∃ k : Fin r, Idx k ≠ Jdx k := by
      by_contra h_all
      apply hEq
      funext k
      by_contra hne
      exact h_all ⟨k, hne⟩
    obtain ⟨k₀, hk₀⟩ := h_exists
    have hzero : ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord (Idx k₀)) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (Jdx k₀)) = 0 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
      exact ite_eq_right hk₀.symm
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    exact hzero

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma tensorChartComponentProjection_apply (r s : ℕ)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (T : TensorRSModel r s ℝ E) :
    Components.tensorChartComponentProjection (E := E) r s Idx Jdx T =
      T (Components.dualCoordinateProductMultilinearMap (E := E) r Idx)
        (fun k : Fin s => DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (Jdx k)) := rfl

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma tensorChartBasisElement_apply (r s : ℕ)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (w : ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ) :
    Components.tensorChartBasisElement (E := E) r s Idx Jdx w =
      w (fun k : Fin r => DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (Idx k)) •
        Components.dualCoordinateProductMultilinearMap (E := E) s Jdx := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorChartComponentProjection_basisElement (r s : ℕ)
    (Idx₁ Idx₂ : Fin r → Fin (Module.finrank ℝ E))
    (Jdx₁ Jdx₂ : Fin s → Fin (Module.finrank ℝ E)) :
    Components.tensorChartComponentProjection (E := E) r s Idx₁ Jdx₁
        (Components.tensorChartBasisElement (E := E) r s Idx₂ Jdx₂) =
      (if Idx₁ = Idx₂ then (1 : ℝ) else 0) *
        (if Jdx₂ = Jdx₁ then (1 : ℝ) else 0) := by
  classical
  rw [tensorChartComponentProjection_apply, tensorChartBasisElement_apply]
  rw [smul_apply,
    dualCoordinateProductMultilinearMap_apply_basis_tuple (E := E) s Jdx₂ Jdx₁,
    dualCoordinateProductMultilinearMap_apply_basis_tuple (E := E) r Idx₁ Idx₂,
    smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
private lemma cmm_eq_sum_basis_coeffs (s : ℕ)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) :
    f = ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          f (fun k : Fin s => DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (Jdx k)) •
            Components.dualCoordinateProductMultilinearMap (E := E) s Jdx := by
  classical
  ext v
  have hexpand : ∀ k : Fin s,
      v k = ∑ i : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i) (v k) • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i := by
    intro k
    have hrep := (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).sum_repr (v k)
    conv_lhs => rw [← hrep]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Module.Basis.coord_apply]
  have h_v_eq : v =
      fun k : Fin s => ∑ i : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i) (v k) • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i := by
    funext k; exact hexpand k
  rw [show f v = f (fun k : Fin s =>
        ∑ i : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i) (v k) • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i) from
    congrArg f h_v_eq]
  rw [ContinuousMultilinearMap.map_sum
    (f := f)
    (g := fun (k : Fin s) (i : Fin (Module.finrank ℝ E)) =>
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i) (v k) • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i)]
  have h_pull : ∀ Jdx : Fin s → Fin (Module.finrank ℝ E),
      f (fun k : Fin s =>
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord (Jdx k)) (v k) • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (Jdx k)) =
        (∏ k : Fin s, ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord (Jdx k)) (v k)) *
          f (fun k : Fin s => DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (Jdx k)) := by
    intro Jdx
    have hpull := f.toMultilinearMap.map_smul_univ
      (c := fun k : Fin s => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord (Jdx k)) (v k))
      (m := fun k : Fin s => DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (Jdx k))
    have hpull' :
        f (fun k : Fin s => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord (Jdx k)) (v k) •
            DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (Jdx k)) =
        (∏ k : Fin s, ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord (Jdx k)) (v k)) •
          f (fun k : Fin s => DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (Jdx k)) := hpull
    rw [hpull']
    rfl
  rw [show ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
        f (fun k : Fin s =>
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord (Jdx k)) (v k) • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (Jdx k)) =
      ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
        (∏ k : Fin s, ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord (Jdx k)) (v k)) *
          f (fun k : Fin s => DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (Jdx k)) from
    Finset.sum_congr rfl (fun Jdx _ => h_pull Jdx)]
  have h_rhs_eq :
      (∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          f (fun k : Fin s => DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (Jdx k)) •
            Components.dualCoordinateProductMultilinearMap (E := E) s Jdx) v =
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          f (fun k : Fin s => DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (Jdx k)) *
            (∏ k : Fin s, ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord (Jdx k)) (v k)) := by
    classical
    rw [sum_apply]
    refine Finset.sum_congr rfl ?_
    intro Jdx _
    rw [smul_apply,
      dualCoordinateProductMultilinearMap_apply (E := E) s Jdx v]
    rfl
  rw [h_rhs_eq]
  refine Finset.sum_congr rfl ?_
  intro Jdx _
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorRSModel_eq_sum_basis (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    T = ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            Components.tensorChartComponentProjection (E := E) r s Idx Jdx T •
              Components.tensorChartBasisElement (E := E) r s Idx Jdx := by
  classical
  refine ContinuousLinearMap.ext ?_
  intro w
  have hw := cmm_eq_sum_basis_coeffs (E := E) r w
  set c : (Fin r → Fin (Module.finrank ℝ E)) → ℝ := fun Idx =>
    w (fun k : Fin r => DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (Idx k)) with hc_def
  have hw' : w = ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
      c Idx • Components.dualCoordinateProductMultilinearMap (E := E) r Idx := hw
  have hT : T w = ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
      c Idx • T (Components.dualCoordinateProductMultilinearMap (E := E) r Idx) := by
    conv_lhs => rw [hw']
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro Idx _
    rw [ContinuousLinearMap.map_smul]
  rw [hT]
  have hT_inner : ∀ Idx : Fin r → Fin (Module.finrank ℝ E),
      T (Components.dualCoordinateProductMultilinearMap (E := E) r Idx) =
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          T (Components.dualCoordinateProductMultilinearMap (E := E) r Idx)
              (fun k : Fin s => DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (Jdx k)) •
            Components.dualCoordinateProductMultilinearMap (E := E) s Jdx := fun Idx =>
    cmm_eq_sum_basis_coeffs (E := E) s (T (Components.dualCoordinateProductMultilinearMap (E := E) r Idx))
  have hrhs :
      (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            Components.tensorChartComponentProjection (E := E) r s Idx Jdx T •
              Components.tensorChartBasisElement (E := E) r s Idx Jdx) w =
        ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            Components.tensorChartComponentProjection (E := E) r s Idx Jdx T •
              (Components.tensorChartBasisElement (E := E) r s Idx Jdx w) := by
    classical
    rw [sum_apply]
    refine Finset.sum_congr rfl ?_
    intro Idx _
    rw [sum_apply]
    refine Finset.sum_congr rfl ?_
    intro Jdx _
    rfl
  rw [hrhs]
  have hrhs_simplified : ∀ Idx : Fin r → Fin (Module.finrank ℝ E),
      (∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
        Components.tensorChartComponentProjection (E := E) r s Idx Jdx T •
          (Components.tensorChartBasisElement (E := E) r s Idx Jdx w)) =
      c Idx •
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          T (Components.dualCoordinateProductMultilinearMap (E := E) r Idx)
              (fun k : Fin s => DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E (Jdx k)) •
            Components.dualCoordinateProductMultilinearMap (E := E) s Jdx := by
    intro Idx
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro Jdx _
    rw [tensorChartBasisElement_apply, tensorChartComponentProjection_apply,
      smul_smul, smul_smul]
    congr 1
    exact mul_comm _ _
  refine Finset.sum_congr rfl ?_
  intro Idx _
  rw [hrhs_simplified Idx, ← hT_inner Idx]

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorChartBasisNormConstant_nonneg (r s : ℕ) :
    0 ≤ Components.tensorChartBasisNormConstant (E := E) r s :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorChartBasisElement_norm_le (r s : ℕ)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ‖Components.tensorChartBasisElement (E := E) r s Idx Jdx‖ ≤
      Components.tensorChartBasisNormConstant (E := E) r s := by
  have h := Finset.single_le_sum
    (s := (Finset.univ : Finset ((Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)))))
    (f := fun p : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)) =>
      ‖Components.tensorChartBasisElement (E := E) r s p.1 p.2‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ (Idx, Jdx))
  exact h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma tensorChartComponentRaw_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (x : M) :
    Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx x =
      Components.tensorChartComponentProjection (E := E) r s Idx Jdx
        (Components.tensorTrivProj (I := I) (M := M) g r s S α x) := rfl

end NormedComponents

section EuclideanComponents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] lemma tensorChartComponent_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    Components.tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx =
      Analysis.Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (Components.tensorChartComponentPou (I := I) (M := M) g r s S α Idx Jdx) := rfl

section RawComponentSmoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorRS_baseSet_eq_chart_source (α : M) (r s : ℕ) :
    (trivializationAt (TensorRSModel r s ℝ E)
        (fun x : M => TensorRSSpace r s I x) α).baseSet =
      (chartAt H α).source := by
  change ((trivializationAt (Tensor0SModel r ℝ E) (fun x : M => Tensor0SSpace r I x) α).baseSet) ∩
      ((trivializationAt (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x) α).baseSet) =
        (chartAt H α).source
  change (trivializationAt E (TangentSpace I) α).baseSet ∩
        (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source
  rw [Set.inter_self]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorTrivProj_contMDiffOn_chart_source
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M) :
    ContMDiffOn I (𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (Components.tensorTrivProj (I := I) (M := M) g r s S α)
      ((chartAt H α).source) := by
  classical
  have hbase := tensorRS_baseSet_eq_chart_source (I := I) (M := M) α r s
  have hsmooth_total :
      ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (TensorRSModel r s ℝ E) x (S.toSection x)) :=
    S.toSection.contMDiff
  have hrewrite := (Bundle.Trivialization.contMDiffOn_section_baseSet_iff
    (e := trivializationAt (TensorRSModel r s ℝ E)
      (fun x : M => TensorRSSpace r s I x) α)).mp hsmooth_total.contMDiffOn
  rw [hbase] at hrewrite
  refine ContMDiffOn.congr hrewrite ?_
  intro x hx
  have hx_base : x ∈ (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).baseSet := by
    rw [hbase]; exact hx
  unfold Components.tensorTrivProj
  change (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).linearMapAt ℝ x (S.toSection x) = _
  rw [Bundle.Trivialization.linearMapAt_apply, ite_eq_left hx_base]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorChartComponentRaw_contMDiffOn_chart_source
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContMDiffOn I (𝓘(ℝ, ℝ)) ∞
      (Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)
      ((chartAt H α).source) := by
  classical
  have hsmooth := tensorTrivProj_contMDiffOn_chart_source
    (I := I) (M := M) g r s S α
  have hCLM :
      ContMDiff (𝓘(ℝ, TensorRSModel r s ℝ E)) (𝓘(ℝ, ℝ)) ∞
        (Components.tensorChartComponentProjection (E := E) r s Idx Jdx) :=
    (Components.tensorChartComponentProjection (E := E) r s Idx Jdx).contMDiff
  exact hCLM.comp_contMDiffOn hsmooth

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma tensorChartComponentPou_support_subset_chart_source
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tsupport (Components.tensorChartComponentPou (I := I) (M := M)
        g r s S α Idx Jdx) ⊆
      (chartAt H α).source := by
  classical
  unfold Components.tensorChartComponentPou
  have hsub :
      tsupport (fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x *
        Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx x) ⊆
      tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
    have h_eq : (fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x *
        Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx x) =
        (fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x •
          Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx x) := by
      funext x; rfl
    rw [h_eq]
    exact tsupport_smul_subset_left
      (f := fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
      (g := Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)
  exact hsub.trans (chartAtlasPOU_isSubordinate (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] in
private lemma contMDiff_of_tsupport_subset_of_contMDiffOn
    (f : M → ℝ) (U : Set M) (hU : IsOpen U)
    (hf_support : tsupport f ⊆ U)
    (hf_smooth : ContMDiffOn I (𝓘(ℝ, ℝ)) ∞ f U) :
    ContMDiff I (𝓘(ℝ, ℝ)) ∞ f := by
  classical
  intro x
  by_cases hx : x ∈ U
  · exact hf_smooth.contMDiffAt (hU.mem_nhds hx)
  · have hx_off : x ∉ tsupport f := fun h => hx (hf_support h)
    apply ContMDiffAt.congr_of_eventuallyEq
      (f := fun _ : M => (0 : ℝ)) contMDiffAt_const
    have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
    filter_upwards [hopen.mem_nhds hx_off] with y hy
    by_contra hne
    exact hy (subset_tsupport f hne)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem tensorChartComponentPou_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContMDiff I (𝓘(ℝ, ℝ)) ∞
      (Components.tensorChartComponentPou (I := I) (M := M) g r s S α Idx Jdx) := by
  apply contMDiff_of_tsupport_subset_of_contMDiffOn (I := I) (M := M)
    (Components.tensorChartComponentPou (I := I) (M := M) g r s S α Idx Jdx)
    ((chartAt H α).source) (chartAt H α).open_source
    (tensorChartComponentPou_support_subset_chart_source
      (I := I) (M := M) g r s S α Idx Jdx)
  have hPOU : ContMDiff I (𝓘(ℝ, ℝ)) ∞
      (fun y : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) y) :=
    (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff
  exact hPOU.contMDiffOn.mul
    (tensorChartComponentRaw_contMDiffOn_chart_source
      (I := I) (M := M) g r s S α Idx Jdx)

end RawComponentSmoothness

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorChartComponent_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (𝓘(ℝ, ℝ)) ∞
      (Components.tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx) := by
  exact (DifferentialGeometry.Analysis.Calculus.contMDiff_chartPushedRaw_of_tsupport_subset
    (I := I) (M := M) α
    (tensorChartComponentPou_contMDiff (I := I) (M := M) g r s S α Idx Jdx)
    (HasCompactSupport.of_compactSpace
      (Components.tensorChartComponentPou (I := I) (M := M) g r s S α Idx Jdx))
    (tensorChartComponentPou_support_subset_chart_source
      (I := I) (M := M) g r s S α Idx Jdx)).1

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorChartComponent_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    HasCompactSupport
      (Components.tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx) := by
  exact DifferentialGeometry.Analysis.Calculus.hasCompactSupport_chartPushedRaw_of_tsupport_subset
    (I := I) (M := M) α
    (HasCompactSupport.of_compactSpace
      (Components.tensorChartComponentPou (I := I) (M := M) g r s S α Idx Jdx))
    (tensorChartComponentPou_support_subset_chart_source
      (I := I) (M := M) g r s S α Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorTrivProj_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (α : M) (x : M) :
    Components.tensorTrivProj (I := I) (M := M) g r s (S₁ + S₂) α x =
      Components.tensorTrivProj (I := I) (M := M) g r s S₁ α x +
        Components.tensorTrivProj (I := I) (M := M) g r s S₂ α x := by
  unfold Components.tensorTrivProj
  rw [show (S₁ + S₂).toSection x = S₁.toSection x + S₂.toSection x from
    by rw [SmoothCcTensor.toSection_add]; rfl]
  exact ContinuousLinearMap.map_add _ _ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorTrivProj_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (S : SmoothCcTensor g r s) (α : M) (x : M) :
    Components.tensorTrivProj (I := I) (M := M) g r s (c • S) α x =
      c • Components.tensorTrivProj (I := I) (M := M) g r s S α x := by
  unfold Components.tensorTrivProj
  rw [show (c • S).toSection x = c • S.toSection x from
    by rw [SmoothCcTensor.toSection_smul]; rfl]
  exact ContinuousLinearMap.map_smul _ _ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorChartComponentRaw_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) (x : M) :
    Components.tensorChartComponentRaw (I := I) (M := M) g r s (S₁ + S₂) α Idx Jdx x =
      Components.tensorChartComponentRaw (I := I) (M := M) g r s S₁ α Idx Jdx x +
        Components.tensorChartComponentRaw (I := I) (M := M) g r s S₂ α Idx Jdx x := by
  unfold Components.tensorChartComponentRaw
  rw [tensorTrivProj_add (I := I) (M := M) g r s S₁ S₂ α x]
  exact ContinuousLinearMap.map_add _ _ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorChartComponentRaw_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) (x : M) :
    Components.tensorChartComponentRaw (I := I) (M := M) g r s (c • S) α Idx Jdx x =
      c • Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx x := by
  unfold Components.tensorChartComponentRaw
  rw [tensorTrivProj_smul (I := I) (M := M) g r s c S α x]
  exact ContinuousLinearMap.map_smul _ _ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma tensorChartComponentPou_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    Components.tensorChartComponentPou (I := I) (M := M) g r s (S₁ + S₂) α Idx Jdx =
      Components.tensorChartComponentPou (I := I) (M := M) g r s S₁ α Idx Jdx +
        Components.tensorChartComponentPou (I := I) (M := M) g r s S₂ α Idx Jdx := by
  funext x
  unfold Components.tensorChartComponentPou
  rw [tensorChartComponentRaw_add (I := I) (M := M) g r s S₁ S₂ α Idx Jdx x,
    Pi.add_apply]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma tensorChartComponentPou_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    Components.tensorChartComponentPou (I := I) (M := M) g r s (c • S) α Idx Jdx =
      c • Components.tensorChartComponentPou (I := I) (M := M) g r s S α Idx Jdx := by
  funext x
  unfold Components.tensorChartComponentPou
  rw [tensorChartComponentRaw_smul (I := I) (M := M) g r s c S α Idx Jdx x,
    Pi.smul_apply]
  change _ * (c * _) = c * (_ * _)
  ring

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma chartPushedRaw_add (α : M) (u₁ u₂ : M → ℝ) :
    DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw (I := I)
        (M := M) α (u₁ + u₂) =
      DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw (I := I)
          (M := M) α u₁ +
        DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw (I := I)
          (M := M) α u₂ := by
  funext y
  rw [Pi.add_apply]
  by_cases hy :
      y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α
  · rw [DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw_apply_of_mem
      (I := I) (M := M) α _ hy,
      DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw_apply_of_mem
      (I := I) (M := M) α _ hy,
      DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw_apply_of_mem
      (I := I) (M := M) α _ hy]
    rfl
  · rw [DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw_apply_of_notMem
      (I := I) (M := M) α _ hy,
      DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw_apply_of_notMem
      (I := I) (M := M) α _ hy,
      DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw_apply_of_notMem
      (I := I) (M := M) α _ hy]
    ring

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma chartPushedRaw_smul (α : M) (c : ℝ) (u : M → ℝ) :
    DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw (I := I)
        (M := M) α (c • u) =
      c • DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw (I := I)
        (M := M) α u := by
  funext y
  rw [Pi.smul_apply]
  by_cases hy :
      y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α
  · rw [DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw_apply_of_mem
      (I := I) (M := M) α _ hy,
      DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw_apply_of_mem
      (I := I) (M := M) α _ hy]
    rfl
  · rw [DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw_apply_of_notMem
      (I := I) (M := M) α _ hy,
      DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw_apply_of_notMem
      (I := I) (M := M) α _ hy]
    change (0 : ℝ) = c * 0
    ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem tensorChartComponent_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    Components.tensorChartComponent (I := I) (M := M) g r s (S₁ + S₂) α Idx Jdx =
      Components.tensorChartComponent (I := I) (M := M) g r s S₁ α Idx Jdx +
        Components.tensorChartComponent (I := I) (M := M) g r s S₂ α Idx Jdx := by
  unfold Components.tensorChartComponent
  rw [tensorChartComponentPou_add (I := I) (M := M) g r s S₁ S₂ α Idx Jdx,
    chartPushedRaw_add (I := I) (M := M) α]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem tensorChartComponent_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    Components.tensorChartComponent (I := I) (M := M) g r s (c • S) α Idx Jdx =
      c • Components.tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx := by
  unfold Components.tensorChartComponent
  rw [tensorChartComponentPou_smul (I := I) (M := M) g r s c S α Idx Jdx,
    chartPushedRaw_smul (I := I) (M := M) α]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma tensorChartPushedRawModel_apply_of_mem
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :
    Components.tensorChartPushedRawModel (I := I) (M := M) g r s S α y =
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) •
        Components.tensorTrivProj (I := I) (M := M) g r s S α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  classical
  unfold Components.tensorChartPushedRawModel
  exact ite_eq_left hy

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma tensorChartPushedRawModel_apply_of_notMem
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∉ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :
    Components.tensorChartPushedRawModel (I := I) (M := M) g r s S α y = 0 := by
  classical
  unfold Components.tensorChartPushedRawModel
  exact ite_eq_right hy

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem chartPushedRaw_eq_sum_tensorChartComponent
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Components.tensorChartPushedRawModel (I := I) (M := M) g r s S α y =
      ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          Components.tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx y •
            Components.tensorChartBasisElement (E := E) r s Idx Jdx := by
  classical
  by_cases hy :
      y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α
  · rw [tensorChartPushedRawModel_apply_of_mem
      (I := I) (M := M) g r s S α hy]
    set x : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hx_def
    have hexpand := tensorRSModel_eq_sum_basis (E := E) r s
      (Components.tensorTrivProj (I := I) (M := M) g r s S α x)
    have hscaled :
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x •
            Components.tensorTrivProj (I := I) (M := M) g r s S α x =
          ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
            ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x *
                Components.tensorChartComponentProjection (E := E) r s Idx Jdx
                  (Components.tensorTrivProj (I := I) (M := M) g r s S α x)) •
                Components.tensorChartBasisElement (E := E) r s Idx Jdx := by
      rw [show (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x •
            Components.tensorTrivProj (I := I) (M := M) g r s S α x =
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x •
            (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
              ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
                Components.tensorChartComponentProjection (E := E) r s Idx Jdx
                    (Components.tensorTrivProj (I := I) (M := M) g r s S α x) •
                  Components.tensorChartBasisElement (E := E) r s Idx Jdx) from
        by rw [← hexpand]]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl ?_
      intro Idx _
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl ?_
      intro Jdx _
      rw [smul_smul]
    rw [hscaled]
    refine Finset.sum_congr rfl ?_
    intro Idx _
    refine Finset.sum_congr rfl ?_
    intro Jdx _
    rw [tensorChartComponent_def]
    rw [DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw_apply_of_mem
      (I := I) (M := M) α _ hy]
    rfl
  · rw [tensorChartPushedRawModel_apply_of_notMem
      (I := I) (M := M) g r s S α hy]
    symm
    refine Finset.sum_eq_zero ?_
    intro Idx _
    refine Finset.sum_eq_zero ?_
    intro Jdx _
    rw [tensorChartComponent_def]
    rw [DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw_apply_of_notMem
      (I := I) (M := M) α _ hy]
    rw [zero_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem chartPushedRaw_norm_sq_le_sum_tensorChartComponent_sq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g r s,
        ∀ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
          ‖Components.tensorChartPushedRawModel (I := I) (M := M) g r s S α y‖^2 ≤
            C * ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
                  ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
                    (Components.tensorChartComponent (I := I) (M := M)
                        g r s S α Idx Jdx y)^2 := by
  classical
  set V : Finset ((Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E))) := Finset.univ with hV_def
  set Ncard : ℕ := V.card with hN_def
  set Bnorm : ℝ := Components.tensorChartBasisNormConstant (E := E) r s with hBnorm_def
  have hBnorm_nonneg : 0 ≤ Bnorm := tensorChartBasisNormConstant_nonneg (E := E) r s
  refine ⟨(Ncard : ℝ) * Bnorm ^ 2, ?_, ?_⟩
  · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  intro S y
  set u : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)) → ℝ := fun p =>
    Components.tensorChartComponent (I := I) (M := M) g r s S α p.1 p.2 y with hu_def
  have hrec :
      Components.tensorChartPushedRawModel (I := I) (M := M) g r s S α y =
        ∑ p ∈ V, u p •
          Components.tensorChartBasisElement (E := E) r s p.1 p.2 := by
    rw [chartPushedRaw_eq_sum_tensorChartComponent
      (I := I) (M := M) g r s S α y]
    rw [show V = (Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))) ×ˢ
        (Finset.univ : Finset (Fin s → Fin (Module.finrank ℝ E))) from
      Finset.univ_product_univ.symm]
    rw [Finset.sum_product (s := (Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))))
            (t := (Finset.univ : Finset (Fin s → Fin (Module.finrank ℝ E))))
            (f := fun p : (Fin r → Fin (Module.finrank ℝ E)) ×
                    (Fin s → Fin (Module.finrank ℝ E)) =>
              u p • Components.tensorChartBasisElement (E := E) r s p.1 p.2)]
  have h_norm_le : ‖Components.tensorChartPushedRawModel (I := I) (M := M) g r s S α y‖ ≤
      ∑ p ∈ V, |u p| * Bnorm := by
    rw [hrec]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum ?_
    intro p _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (tensorChartBasisElement_norm_le (E := E) r s p.1 p.2) (abs_nonneg _)
  have h_factor : (∑ p ∈ V, |u p| * Bnorm) = (∑ p ∈ V, |u p|) * Bnorm := by
    rw [Finset.sum_mul]
  rw [h_factor] at h_norm_le
  have h_lhs_nonneg :
      0 ≤ ‖Components.tensorChartPushedRawModel (I := I) (M := M) g r s S α y‖ := norm_nonneg _
  have h_sum_abs_nonneg : 0 ≤ ∑ p ∈ V, |u p| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have h_rhs_nonneg : 0 ≤ (∑ p ∈ V, |u p|) * Bnorm :=
    mul_nonneg h_sum_abs_nonneg hBnorm_nonneg
  have h_norm_sq : ‖Components.tensorChartPushedRawModel (I := I) (M := M) g r s S α y‖^2 ≤
      ((∑ p ∈ V, |u p|) * Bnorm) ^ 2 := by
    have hmul := mul_le_mul h_norm_le h_norm_le h_lhs_nonneg h_rhs_nonneg
    simpa [sq] using hmul
  have hCS : (∑ p ∈ V, |u p|) ^ 2 ≤ (Ncard : ℝ) * ∑ p ∈ V, (u p) ^ 2 := by
    have hbase :
        (∑ p ∈ V, (1 : ℝ) * |u p|) ^ 2 ≤
          (∑ p ∈ V, (1 : ℝ) ^ 2) * ∑ p ∈ V, |u p| ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq V (fun _ => (1 : ℝ)) (fun p => |u p|)
    have h1 : (∑ p ∈ V, (1 : ℝ) * |u p|) = ∑ p ∈ V, |u p| := by
      refine Finset.sum_congr rfl ?_
      intro p _; ring
    have h2 : (∑ p ∈ V, (1 : ℝ) ^ 2) = (Ncard : ℝ) := by
      simp [Ncard, V]
    have h3 : (∑ p ∈ V, |u p| ^ 2) = (∑ p ∈ V, (u p) ^ 2) := by
      refine Finset.sum_congr rfl ?_
      intro p _
      rw [sq_abs]
    rw [h1, h2, h3] at hbase
    exact hbase
  have hBnorm_sq_nonneg : 0 ≤ Bnorm ^ 2 := sq_nonneg _
  have hCS_mul :
      (∑ p ∈ V, |u p|) ^ 2 * Bnorm ^ 2 ≤
        (Ncard : ℝ) * (∑ p ∈ V, (u p) ^ 2) * Bnorm ^ 2 :=
    mul_le_mul_of_nonneg_right hCS hBnorm_sq_nonneg
  have h_sq_eq : ((∑ p ∈ V, |u p|) * Bnorm) ^ 2 =
      (∑ p ∈ V, |u p|) ^ 2 * Bnorm ^ 2 := by ring
  rw [h_sq_eq] at h_norm_sq
  have h_double_sum_eq :
      (∑ p ∈ V, (u p) ^ 2) =
        ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            (Components.tensorChartComponent (I := I) (M := M)
              g r s S α Idx Jdx y) ^ 2 := by
    rw [show V = (Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))) ×ˢ
        (Finset.univ : Finset (Fin s → Fin (Module.finrank ℝ E))) from
      Finset.univ_product_univ.symm]
    rw [Finset.sum_product (s := (Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))))
      (t := (Finset.univ : Finset (Fin s → Fin (Module.finrank ℝ E))))
      (f := fun p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)) => (u p) ^ 2)]
  have h_const_eq : (Ncard : ℝ) * (∑ p ∈ V, (u p) ^ 2) * Bnorm ^ 2 =
      ((Ncard : ℝ) * Bnorm ^ 2) *
        ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            (Components.tensorChartComponent (I := I) (M := M)
              g r s S α Idx Jdx y) ^ 2 := by
    rw [h_double_sum_eq]; ring
  rw [h_const_eq] at hCS_mul
  exact le_trans h_norm_sq hCS_mul

end EuclideanComponents




end DifferentialGeometry.Geometry.Coordinates.Tensor

end
