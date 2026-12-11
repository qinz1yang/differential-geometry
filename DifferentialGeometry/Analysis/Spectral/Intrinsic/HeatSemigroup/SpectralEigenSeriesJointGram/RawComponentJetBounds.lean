module

public import DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.SobolevDecay
public import DifferentialGeometry.Analysis.Sobolev.Embedding.ChartComponent
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.GramRealizeDifferenceJet
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance tensorRSRiemannianNormedAddCommGroup_local
    (r s : ℕ)
    [h : Bundle.RiemannianBundle (fun b : M ↦ DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b)] (b : M) :
    NormedAddCommGroup (DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative (eigenvectorSmooth) in
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components (tensorChartComponentRaw) in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma ccTensorBilinSymm_eq_half_rawComponent
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 2)
    (α : M) (a b : Fin (Module.finrank ℝ E)) {p : M}
    (hp : p ∈ (chartAt H α).source) :
    ccTensorBilinSymm (I := I) g S p
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α a p) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α b p) =
      (1 / 2 : ℝ) *
        (tensorChartComponentRaw (I := I) (M := M) g 0 2 S α ![] ![a, b] p +
          tensorChartComponentRaw (I := I) (M := M) g 0 2 S α ![] ![b, a] p) := by
  classical
  rw [ccTensorBilinSymm_apply]
  have hrawAB := tensorChartComponentRaw_eq_chartFrame (I := I) (M := M) g 0 2
    S α hp (![] : Fin 0 → Fin (Module.finrank ℝ E))
    (![a, b] : Fin 2 → Fin (Module.finrank ℝ E))
  have hrawBA := tensorChartComponentRaw_eq_chartFrame (I := I) (M := M) g 0 2
    S α hp (![] : Fin 0 → Fin (Module.finrank ℝ E))
    (![b, a] : Fin 2 → Fin (Module.finrank ℝ E))
  have hframe : chartFrameBasisModel (I := I) (M := M) α p 0
      (![] : Fin 0 → Fin (Module.finrank ℝ E)) =
      (ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => TangentSpace I p) (1 : ℝ)) := by
    apply ContinuousMultilinearMap.ext
    intro v
    have h := chartFrameBasisModel_apply (I := I) (M := M) α p 0
      (![] : Fin 0 → Fin (Module.finrank ℝ E)) v
    rw [Fin.prod_univ_zero] at h
    rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
    exact h
  rw [hframe] at hrawAB hrawBA
  have hbilin : ∀ (i j : Fin (Module.finrank ℝ E)),
      (S.toSection p
          (ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 => TangentSpace I p) (1 : ℝ)) :
        ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I p) ℝ)
          (fun k : Fin 2 =>
            DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α ((![i, j] : Fin 2 → _) k) p) =
        Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g S p
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i p) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j p) := by
    intro i j
    have hvecAB : (fun k : Fin 2 =>
        DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α ((![i, j] : Fin 2 → _) k) p) =
        ![DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i p, DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j p] := by
      funext k; fin_cases k <;> rfl
    rw [hvecAB, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply]
    rfl
  rw [hrawAB, hrawBA, hbilin a b, hbilin b a]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [BoundarylessManifold I M] in
lemma exists_rawCompOnE_jet_le_toHs_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) (m k : ℕ)
    (h_super : 2 * k > Module.finrank ℝ E + 2 * m)
    {B : Set E} (hB_compact : IsCompact B)
    (hB : B ⊆ interior (extChartAt I α).target) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g 0 2), ∀ y ∈ B,
        ‖iteratedFDerivWithin ℝ m (tensorChartComponentOnModel (I := I) (M := M) g S α Jdx)
            (interior (extChartAt I α).target) y‖ ≤
          C * ‖TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := 2) (2 * k) S‖ := by
  classical
  obtain ⟨C, hC_nn, hC⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_iteratedFDerivWithin_chartComponent_le_toHs
      (I := I) (M := M) g α 0 2 m k h_super
      (![] : Fin 0 → Fin (Module.finrank ℝ E)) Jdx hB_compact hB
  refine ⟨C, hC_nn, ?_⟩
  intro S y hy
  change ‖iteratedFDerivWithin ℝ m
      (fun z : E =>
        DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw
          (I := I) (M := M) g 0 2 S α
          (![] : Fin 0 → Fin (Module.finrank ℝ E)) Jdx ((extChartAt I α).symm z))
      (interior (extChartAt I α).target) y‖ ≤
    C * ‖TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := 2) (2 * k) S‖
  exact hC S y hy

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative (eigenvectorSmooth) in
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components (tensorChartComponentRaw) in
lemma exists_rawCompOnE_eigen_jet_le_lambda_pow
    (g : SmoothRiemannianMetric I M) (α : M)
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) (m : ℕ)
    {B : Set E} (hB_compact : IsCompact B) (hB : B ⊆ interior (extChartAt I α).target) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧
      ∀ (m' : ℕ), m' ≤ m → ∀ (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2), ∀ y ∈ B,
        ‖iteratedFDerivWithin ℝ m' (tensorChartComponentOnModel (I := I) (M := M) g
            (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx)
            (interior (extChartAt I α).target) y‖ ≤
          C * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ p := by
  classical
  set kE : ℕ := Module.finrank ℝ E + 2 * m + 1 with hkE_def
  obtain ⟨Cdec, hCdec_nn, hCdec⟩ :=
    eigenvectorSmooth_toHs_norm_le_lambda_pow (I := I) (M := M) g kE
  have hper : ∀ m' : ℕ, m' ≤ m → ∃ Cm' : ℝ, 0 ≤ Cm' ∧
      ∀ (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2), ∀ y ∈ B,
        ‖iteratedFDerivWithin ℝ m' (tensorChartComponentOnModel (I := I) (M := M) g
            (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx)
            (interior (extChartAt I α).target) y‖ ≤
          Cm' * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * kE) := by
    intro m' hm'
    have h_super : 2 * kE > Module.finrank ℝ E + 2 * m' := by rw [hkE_def]; omega
    obtain ⟨Cj, hCj_nn, hCj⟩ :=
      exists_rawCompOnE_jet_le_toHs_on_compact (I := I) (M := M) g α Jdx m' kE h_super
        hB_compact hB
    refine ⟨Cj * Cdec, by positivity, fun i y hy => ?_⟩
    have h1 := hCj (eigenvectorSmooth (I := I) (M := M) g 0 2 i) y hy
    have h2 := hCdec i
    have hbase_nn : (0 : ℝ) ≤ (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * kE) := by
      have := tensor_lambda_nonneg (I := I) (M := M) i; positivity
    calc ‖iteratedFDerivWithin ℝ m' (tensorChartComponentOnModel (I := I) (M := M) g
            (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α Jdx)
            (interior (extChartAt I α).target) y‖
        ≤ Cj * ‖TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := 2) (2 * kE)
            (eigenvectorSmooth (I := I) (M := M) g 0 2 i)‖ := h1
      _ ≤ Cj * (Cdec * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * kE)) :=
          mul_le_mul_of_nonneg_left h2 hCj_nn
      _ = Cj * Cdec * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * kE) := by ring
  choose Cf hCf_nn hCf using hper
  set Cmax : ℝ := (Finset.range (m + 1)).sup'
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
    (fun b => if hb : b ≤ m then Cf b hb else 0) with hCmax_def
  have hCmax_ge : ∀ (m' : ℕ) (h : m' ≤ m), Cf m' h ≤ Cmax := by
    intro m' h
    rw [hCmax_def]
    refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun b => if hb : b ≤ m then Cf b hb else 0)
      (Finset.mem_range.mpr (by omega : m' < m + 1)))
    rw [dite_eq_left h]
  refine ⟨Cmax, 2 * kE, ?_, fun m' hm' i y hy => ?_⟩
  · exact le_trans (hCf_nn 0 (Nat.zero_le m)) (hCmax_ge 0 (Nat.zero_le m))
  · refine le_trans (hCf m' hm' i y hy) ?_
    refine mul_le_mul_of_nonneg_right (hCmax_ge m' hm') ?_
    have := tensor_lambda_nonneg (I := I) (M := M) i; positivity

end Spectral
end Analysis
end DifferentialGeometry

end
