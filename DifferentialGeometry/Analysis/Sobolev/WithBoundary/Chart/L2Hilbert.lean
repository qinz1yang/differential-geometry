module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.NullSubmodule
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Basic
public import DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.Defs
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedL2
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.SupportAndDomain.IteratedSobolevHalfSpace

@[expose] public section

section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary.Chart

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

def wkpNormL2SqHalfSpace (k : ℕ) (u : E → ℝ) (Ω : Set E) : ℝ≥0∞ :=
  Sobolev.Euclidean.wkpNormL2Sq (d := d) k u (Sobolev.Euclidean.interiorHalfSpace Ω)

def wkpNormL2HalfSpace (k : ℕ) (u : E → ℝ) (Ω : Set E) : ℝ≥0∞ :=
  Sobolev.Euclidean.wkpNormL2 (d := d) k u (Sobolev.Euclidean.interiorHalfSpace Ω)

@[simp] lemma wkpNormL2SqHalfSpace_def
    (k : ℕ) (u : E → ℝ) (Ω : Set E) :
    wkpNormL2SqHalfSpace (d := d) k u Ω =
      Sobolev.Euclidean.wkpNormL2Sq (d := d) k u (Sobolev.Euclidean.interiorHalfSpace Ω) := rfl

@[simp] lemma wkpNormL2HalfSpace_def
    (k : ℕ) (u : E → ℝ) (Ω : Set E) :
    wkpNormL2HalfSpace (d := d) k u Ω =
      Sobolev.Euclidean.wkpNormL2 (d := d) k u (Sobolev.Euclidean.interiorHalfSpace Ω) := rfl

theorem wkpNormL2HalfSpace_eq_rpow
    (k : ℕ) (u : E → ℝ) (Ω : Set E) :
    wkpNormL2HalfSpace (d := d) k u Ω =
      wkpNormL2SqHalfSpace (d := d) k u Ω ^ ((1 : ℝ) / 2) := by
  unfold wkpNormL2HalfSpace wkpNormL2SqHalfSpace
  exact Sobolev.Euclidean.wkpNormL2_eq_rpow (d := d) k u (Sobolev.Euclidean.interiorHalfSpace Ω)

def wkpInnerL2HalfSpace (k : ℕ) (u v : E → ℝ) (Ω : Set E) : ℝ :=
  Sobolev.Euclidean.wkpInnerL2 (d := d) k u v (Sobolev.Euclidean.interiorHalfSpace Ω)

@[simp] lemma wkpInnerL2HalfSpace_def
    (k : ℕ) (u v : E → ℝ) (Ω : Set E) :
    wkpInnerL2HalfSpace (d := d) k u v Ω =
      Sobolev.Euclidean.wkpInnerL2 (d := d) k u v (Sobolev.Euclidean.interiorHalfSpace Ω) := rfl

theorem wkpNormL2SqHalfSpace_zero
    (u : E → ℝ) (Ω : Set E) :
    wkpNormL2SqHalfSpace (d := d) 0 u Ω =
      eLpNorm u 2 ((volume : Measure E).restrict (Sobolev.Euclidean.interiorHalfSpace Ω)) ^ (2 : ℕ) := by
  unfold wkpNormL2SqHalfSpace
  exact Sobolev.Euclidean.wkpNormL2Sq_zero (d := d) u (Sobolev.Euclidean.interiorHalfSpace Ω)

theorem wkpNormL2SqHalfSpace_zero_fun_zero
    {k : ℕ} {Ω : Set E} (hΩ : Sobolev.Euclidean.IsHalfSpaceRelOpen (d := d) Ω) :
    wkpNormL2SqHalfSpace (d := d) k (fun _ : E => (0 : ℝ)) Ω = 0 := by
  unfold wkpNormL2SqHalfSpace
  exact Sobolev.Euclidean.wkpNormL2Sq_zero_fun_zero (d := d) (Sobolev.Euclidean.interiorHalfSpace_isOpen hΩ)

theorem wkpNormL2HalfSpace_zero_fun_zero
    {k : ℕ} {Ω : Set E} (hΩ : Sobolev.Euclidean.IsHalfSpaceRelOpen (d := d) Ω) :
    wkpNormL2HalfSpace (d := d) k (fun _ : E => (0 : ℝ)) Ω = 0 := by
  unfold wkpNormL2HalfSpace
  exact Sobolev.Euclidean.wkpNormL2_zero_fun_zero (d := d) (Sobolev.Euclidean.interiorHalfSpace_isOpen hΩ)

theorem wkpNormL2SqHalfSpace_lt_top_of_memWkpHalfSpace
    {k : ℕ} {u : E → ℝ} {Ω : Set E}
    (h : Sobolev.Euclidean.MemWkpHalfSpace (d := d) k 2 u Ω) :
    wkpNormL2SqHalfSpace (d := d) k u Ω < ∞ := by
  unfold wkpNormL2SqHalfSpace
  exact Sobolev.Euclidean.wkpNormL2Sq_lt_top_of_memWkp (d := d) h

theorem wkpNormL2HalfSpace_lt_top_of_memWkpHalfSpace
    {k : ℕ} {u : E → ℝ} {Ω : Set E}
    (h : Sobolev.Euclidean.MemWkpHalfSpace (d := d) k 2 u Ω) :
    wkpNormL2HalfSpace (d := d) k u Ω < ∞ := by
  unfold wkpNormL2HalfSpace
  exact Sobolev.Euclidean.wkpNormL2_lt_top_of_memWkp (d := d) h

theorem wkpNormL2SqHalfSpace_congr_ae
    {k : ℕ} {Ω : Set E} (hΩ : Sobolev.Euclidean.IsHalfSpaceRelOpen (d := d) Ω)
    {u v : E → ℝ}
    (huv : u =ᵐ[(volume : Measure E).restrict (Sobolev.Euclidean.interiorHalfSpace Ω)] v) :
    wkpNormL2SqHalfSpace (d := d) k u Ω =
      wkpNormL2SqHalfSpace (d := d) k v Ω := by
  unfold wkpNormL2SqHalfSpace
  exact Sobolev.Euclidean.wkpNormL2Sq_congr_ae (d := d) (Sobolev.Euclidean.interiorHalfSpace_isOpen hΩ) huv

theorem wkpNormL2HalfSpace_congr_ae
    {k : ℕ} {Ω : Set E} (hΩ : Sobolev.Euclidean.IsHalfSpaceRelOpen (d := d) Ω)
    {u v : E → ℝ}
    (huv : u =ᵐ[(volume : Measure E).restrict (Sobolev.Euclidean.interiorHalfSpace Ω)] v) :
    wkpNormL2HalfSpace (d := d) k u Ω =
      wkpNormL2HalfSpace (d := d) k v Ω := by
  unfold wkpNormL2HalfSpace
  exact Sobolev.Euclidean.wkpNormL2_congr_ae (d := d) (Sobolev.Euclidean.interiorHalfSpace_isOpen hΩ) huv

theorem wkpNormL2SqHalfSpace_congr_ae_of_carrier
    {k : ℕ} {Ω : Set E} (hΩ : Sobolev.Euclidean.IsHalfSpaceRelOpen (d := d) Ω)
    {u v : E → ℝ}
    (huv : u =ᵐ[(volume : Measure E).restrict Ω] v) :
    wkpNormL2SqHalfSpace (d := d) k u Ω =
      wkpNormL2SqHalfSpace (d := d) k v Ω := by
  rw [Sobolev.Euclidean.volume_restrict_interiorHalfSpace_eq hΩ] at huv
  exact wkpNormL2SqHalfSpace_congr_ae (d := d) hΩ huv

theorem wkpNormL2HalfSpace_congr_ae_of_carrier
    {k : ℕ} {Ω : Set E} (hΩ : Sobolev.Euclidean.IsHalfSpaceRelOpen (d := d) Ω)
    {u v : E → ℝ}
    (huv : u =ᵐ[(volume : Measure E).restrict Ω] v) :
    wkpNormL2HalfSpace (d := d) k u Ω =
      wkpNormL2HalfSpace (d := d) k v Ω := by
  rw [Sobolev.Euclidean.volume_restrict_interiorHalfSpace_eq hΩ] at huv
  exact wkpNormL2HalfSpace_congr_ae (d := d) hΩ huv

theorem wkpNormL2HalfSpace_sq_eq_wkpNormL2SqHalfSpace
    (k : ℕ) (u : E → ℝ) (Ω : Set E) :
    wkpNormL2HalfSpace (d := d) k u Ω ^ (2 : ℕ) =
      wkpNormL2SqHalfSpace (d := d) k u Ω := by
  unfold wkpNormL2HalfSpace wkpNormL2SqHalfSpace
  exact Sobolev.Euclidean.wkpNormL2_sq_eq_wkpNormL2Sq (d := d) k u (Sobolev.Euclidean.interiorHalfSpace Ω)

theorem wkpNormL2HalfSpace_add_le
    {k : ℕ} {Ω : Set E} (hΩ : Sobolev.Euclidean.IsHalfSpaceRelOpen (d := d) Ω)
    {u v : E → ℝ}
    (hu : Sobolev.Euclidean.MemWkpHalfSpace (d := d) k 2 u Ω)
    (hv : Sobolev.Euclidean.MemWkpHalfSpace (d := d) k 2 v Ω) :
    wkpNormL2HalfSpace (d := d) k (fun x => u x + v x) Ω ≤
      wkpNormL2HalfSpace (d := d) k u Ω +
        wkpNormL2HalfSpace (d := d) k v Ω := by
  unfold wkpNormL2HalfSpace
  exact Sobolev.Euclidean.wkpNormL2_add_le (d := d) (Sobolev.Euclidean.interiorHalfSpace_isOpen hΩ) hu hv

theorem wkpNormL2SqHalfSpace_const_smul
    {k : ℕ} {Ω : Set E} (hΩ : Sobolev.Euclidean.IsHalfSpaceRelOpen (d := d) Ω)
    {u : E → ℝ} (hu : Sobolev.Euclidean.MemWkpHalfSpace (d := d) k 2 u Ω) (c : ℝ) :
    wkpNormL2SqHalfSpace (d := d) k (fun x => c * u x) Ω =
      ‖c‖ₑ ^ (2 : ℕ) * wkpNormL2SqHalfSpace (d := d) k u Ω := by
  unfold wkpNormL2SqHalfSpace
  exact Sobolev.Euclidean.wkpNormL2Sq_const_smul (d := d) (Sobolev.Euclidean.interiorHalfSpace_isOpen hΩ) hu c

theorem wkpNormL2HalfSpace_const_smul
    {k : ℕ} {Ω : Set E} (hΩ : Sobolev.Euclidean.IsHalfSpaceRelOpen (d := d) Ω)
    {u : E → ℝ} (hu : Sobolev.Euclidean.MemWkpHalfSpace (d := d) k 2 u Ω) (c : ℝ) :
    wkpNormL2HalfSpace (d := d) k (fun x => c * u x) Ω =
      ‖c‖ₑ * wkpNormL2HalfSpace (d := d) k u Ω := by
  unfold wkpNormL2HalfSpace
  exact Sobolev.Euclidean.wkpNormL2_const_smul (d := d) (Sobolev.Euclidean.interiorHalfSpace_isOpen hΩ) hu c

theorem wkpNormL2HalfSpace_le_wkpNormHalfSpace
    {k : ℕ} {u : E → ℝ} {Ω : Set E}
    (hu : Sobolev.Euclidean.MemWkpHalfSpace (d := d) k 2 u Ω) :
    wkpNormL2HalfSpace (d := d) k u Ω ≤
      Sobolev.Euclidean.wkpNormHalfSpace (d := d) k 2 u Ω := by
  unfold wkpNormL2HalfSpace Sobolev.Euclidean.wkpNormHalfSpace
  exact Sobolev.Euclidean.wkpNormL2_le_wkpNorm (d := d) hu

theorem wkpNormHalfSpace_le_sqrt_card_mul_wkpNormL2HalfSpace
    {k : ℕ} {u : E → ℝ} {Ω : Set E}
    (hu : Sobolev.Euclidean.MemWkpHalfSpace (d := d) k 2 u Ω) :
    Sobolev.Euclidean.wkpNormHalfSpace (d := d) k 2 u Ω ≤
      ENNReal.ofReal (Real.sqrt (Sobolev.Euclidean.multiIndexUpToOrderCard k d)) *
        wkpNormL2HalfSpace (d := d) k u Ω := by
  unfold wkpNormL2HalfSpace Sobolev.Euclidean.wkpNormHalfSpace
  exact Sobolev.Euclidean.wkpNorm_le_sqrt_card_mul_wkpNormL2 (d := d) hu

theorem wkpInnerL2HalfSpace_comm
    (k : ℕ) (u v : E → ℝ) (Ω : Set E) :
    wkpInnerL2HalfSpace (d := d) k u v Ω =
      wkpInnerL2HalfSpace (d := d) k v u Ω := by
  unfold wkpInnerL2HalfSpace
  exact Sobolev.Euclidean.wkpInnerL2_comm (d := d) k u v (Sobolev.Euclidean.interiorHalfSpace Ω)

theorem wkpInnerL2HalfSpace_self_nonneg
    (k : ℕ) (u : E → ℝ) (Ω : Set E) :
    0 ≤ wkpInnerL2HalfSpace (d := d) k u u Ω := by
  unfold wkpInnerL2HalfSpace
  exact Sobolev.Euclidean.wkpInnerL2_self_nonneg (d := d) k u (Sobolev.Euclidean.interiorHalfSpace Ω)

theorem wkpInnerL2HalfSpace_add_left
    {k : ℕ} {Ω : Set E} (hΩ : Sobolev.Euclidean.IsHalfSpaceRelOpen (d := d) Ω)
    {u₁ u₂ v : E → ℝ}
    (hu₁ : Sobolev.Euclidean.MemWkpHalfSpace (d := d) k 2 u₁ Ω)
    (hu₂ : Sobolev.Euclidean.MemWkpHalfSpace (d := d) k 2 u₂ Ω)
    (hv : Sobolev.Euclidean.MemWkpHalfSpace (d := d) k 2 v Ω) :
    wkpInnerL2HalfSpace (d := d) k (fun x => u₁ x + u₂ x) v Ω =
      wkpInnerL2HalfSpace (d := d) k u₁ v Ω +
        wkpInnerL2HalfSpace (d := d) k u₂ v Ω := by
  unfold wkpInnerL2HalfSpace
  exact Sobolev.Euclidean.wkpInnerL2_add_left (d := d) (Sobolev.Euclidean.interiorHalfSpace_isOpen hΩ)
    hu₁ hu₂ hv

theorem wkpInnerL2HalfSpace_smul_left
    {k : ℕ} {Ω : Set E} (hΩ : Sobolev.Euclidean.IsHalfSpaceRelOpen (d := d) Ω)
    {u : E → ℝ} (v : E → ℝ)
    (hu : Sobolev.Euclidean.MemWkpHalfSpace (d := d) k 2 u Ω) (c : ℝ) :
    wkpInnerL2HalfSpace (d := d) k (fun x => c * u x) v Ω =
      c * wkpInnerL2HalfSpace (d := d) k u v Ω := by
  unfold wkpInnerL2HalfSpace
  exact Sobolev.Euclidean.wkpInnerL2_smul_left (d := d) (Sobolev.Euclidean.interiorHalfSpace_isOpen hΩ)
    v hu c

theorem wkpNormL2SqHalfSpace_toReal_eq_wkpInnerL2HalfSpace_self
    {k : ℕ} {u : E → ℝ} {Ω : Set E}
    (hu : Sobolev.Euclidean.MemWkpHalfSpace (d := d) k 2 u Ω) :
    (wkpNormL2SqHalfSpace (d := d) k u Ω).toReal =
      wkpInnerL2HalfSpace (d := d) k u u Ω := by
  unfold wkpNormL2SqHalfSpace wkpInnerL2HalfSpace
  exact Sobolev.Euclidean.wkpNormL2Sq_toReal_eq_wkpInnerL2_self (d := d) hu

theorem wkpNormL2HalfSpace_sq_toReal_eq_wkpInnerL2HalfSpace_self
    {k : ℕ} {u : E → ℝ} {Ω : Set E}
    (hu : Sobolev.Euclidean.MemWkpHalfSpace (d := d) k 2 u Ω) :
    ((wkpNormL2HalfSpace (d := d) k u Ω).toReal) ^ 2 =
      wkpInnerL2HalfSpace (d := d) k u u Ω := by
  unfold wkpNormL2HalfSpace wkpInnerL2HalfSpace
  exact Sobolev.Euclidean.wkpNormL2_sq_toReal_eq_wkpInnerL2_self (d := d) hu

end WithBoundary.Chart
end Sobolev
end Analysis
end DifferentialGeometry
end
end

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

def wkpNormChartL2Sq [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (u : M → ℝ) : ℝ≥0∞ :=
  ∑' α : M,
    DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace
      (d := n)
      k
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α u)
      (chartTargetEuclid (n := n) (M := M) α)

def wkpNormChartL2 [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (u : M → ℝ) : ℝ≥0∞ :=
  wkpNormChartL2Sq (n := n) (M := M) k u ^ ((1 : ℝ) / 2)

theorem wkpNormChartL2_eq_rpow
    [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (u : M → ℝ) :
    wkpNormChartL2 (n := n) (M := M) k u =
      wkpNormChartL2Sq (n := n) (M := M) k u ^ ((1 : ℝ) / 2) := rfl

theorem wkpNormChartL2Sq_eq_tsum
    [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (u : M → ℝ) :
    wkpNormChartL2Sq (n := n) (M := M) k u =
      ∑' α : M,
        DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace
          (d := n) k
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α) := rfl

private theorem wkpNormChartL2_eq_ofReal_sqrt_toReal
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {u : M → ℝ}
    (hSq : wkpNormChartL2Sq (n := n) (M := M) k u ≠ (⊤ : ℝ≥0∞)) :
    wkpNormChartL2 (n := n) (M := M) k u =
      ENNReal.ofReal (Real.sqrt
        (wkpNormChartL2Sq (n := n) (M := M) k u).toReal) := by
  unfold wkpNormChartL2
  have h_toReal_pow :
      (wkpNormChartL2Sq (n := n) (M := M) k u) ^ ((1 : ℝ) / 2) =
        ENNReal.ofReal
          ((wkpNormChartL2Sq (n := n) (M := M) k u).toReal ^ ((1 : ℝ) / 2)) := by
    rw [← ENNReal.ofReal_toReal hSq]
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
        (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [h_toReal_pow]
  rw [show (wkpNormChartL2Sq (n := n) (M := M) k u).toReal ^ ((1 : ℝ) / 2) =
      Real.sqrt (wkpNormChartL2Sq (n := n) (M := M) k u).toReal by
    rw [Real.sqrt_eq_rpow]]

theorem wkpNormChartL2Sq_zero_fun
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} :
    wkpNormChartL2Sq (n := n) (M := M) k (fun _ : M => (0 : ℝ)) = 0 := by
  unfold wkpNormChartL2Sq
  have hpt : ∀ α : M,
      DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace
        (d := n) k
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α
          (fun _ : M => (0 : ℝ)))
        (chartTargetEuclid (n := n) (M := M) α) = 0 := by
    intro α
    rw [chartPushed_zero]
    exact DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace_zero_fun_zero
      (d := n) (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
  rw [tsum_congr hpt]
  exact tsum_zero

theorem wkpNormChartL2_zero_fun
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} :
    wkpNormChartL2 (n := n) (M := M) k (fun _ : M => (0 : ℝ)) = 0 := by
  unfold wkpNormChartL2
  rw [wkpNormChartL2Sq_zero_fun (n := n) (M := M)]
  exact ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)

theorem wkpNormChartL2Sq_lt_top_of_memWkpChart
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {u : M → ℝ}
    (hu : MemWkpChart (n := n) (M := M) k 2 u) :
    wkpNormChartL2Sq (n := n) (M := M) k u < ⊤ := by
  classical
  unfold wkpNormChartL2Sq
  set f : M → ℝ≥0∞ := fun α =>
    DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace
      (d := n) k
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α u)
      (chartTargetEuclid (n := n) (M := M) α) with hf_def
  have hPOU_localFin : LocallyFinite
      (fun α : M => Function.support
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)) :=
    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
      (modelWithCornersEuclideanHalfSpace n) M).locallyFinite
  have hSupport_finite : {α : M | (Function.support
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
        (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)).Nonempty}.Finite :=
    hPOU_localFin.finite_nonempty_of_compact
  have hf_zero_off : ∀ α : M, (Function.support
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
        (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)) = ∅ →
        f α = 0 := by
    intro α hα
    have hρ_empty : ∀ x : M, (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
        (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ) x = 0 := by
      intro x
      have : x ∉ Function.support
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ) := by
        rw [hα]; exact Set.notMem_empty x
      simpa [Function.mem_support] using this
    have hChartPushed_zero : chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α u =
        (fun _ => (0 : ℝ)) := by
      funext y
      unfold chartPushed
      rw [hρ_empty]; ring
    change DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace
      (d := n) k
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α u)
      (chartTargetEuclid (n := n) (M := M) α) = 0
    rw [hChartPushed_zero]
    exact DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace_zero_fun_zero
      (d := n) (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
  set S : Set M := {α : M | (Function.support
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
        (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)).Nonempty}
      with hS_def
  have hS_finite : S.Finite := hSupport_finite
  have hf_support_S : Function.support f ⊆ S := by
    intro α hα
    by_contra hαS
    apply hα
    have h_not_in_S : (Function.support
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)) = ∅ := by
      have h_not_nonempty : ¬ (Function.support
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)).Nonempty := by
        intro hne; exact hαS hne
      exact Set.not_nonempty_iff_eq_empty.mp h_not_nonempty
    exact hf_zero_off α h_not_in_S
  have htsum_eq : ∑' α : M, f α = ∑ α ∈ hS_finite.toFinset, f α := by
    rw [tsum_eq_sum]
    intro α hα
    have hαS : α ∉ S := by
      intro hαS
      apply hα
      exact (Set.Finite.mem_toFinset _).mpr hαS
    have hempty : (Function.support
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)) = ∅ := by
      have h_not_nonempty : ¬ (Function.support
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)).Nonempty := by
        intro hne; exact hαS hne
      exact Set.not_nonempty_iff_eq_empty.mp h_not_nonempty
    exact hf_zero_off α hempty
  rw [htsum_eq]
  apply ENNReal.sum_lt_top.mpr
  intro α _
  rw [hf_def]
  exact
    DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace_lt_top_of_memWkpHalfSpace
    (d := n) (hu α)

theorem wkpNormChartL2_lt_top_of_memWkpChart
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {u : M → ℝ}
    (hu : MemWkpChart (n := n) (M := M) k 2 u) :
    wkpNormChartL2 (n := n) (M := M) k u < ⊤ := by
  unfold wkpNormChartL2
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (wkpNormChartL2Sq_lt_top_of_memWkpChart (n := n) (M := M) hu).ne

theorem wkpNormChartL2Sq_congr_chartPushed_ae
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {u v : M → ℝ}
    (huv : ChartPushedAEEq (n := n) (M := M) u v) :
    wkpNormChartL2Sq (n := n) (M := M) k u =
      wkpNormChartL2Sq (n := n) (M := M) k v := by
  unfold wkpNormChartL2Sq
  refine tsum_congr ?_
  intro α
  exact DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace_congr_ae
    (d := n) (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
    (huv α)

theorem wkpNormChartL2_congr_chartPushed_ae
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {u v : M → ℝ}
    (huv : ChartPushedAEEq (n := n) (M := M) u v) :
    wkpNormChartL2 (n := n) (M := M) k u =
      wkpNormChartL2 (n := n) (M := M) k v := by
  unfold wkpNormChartL2
  rw [wkpNormChartL2Sq_congr_chartPushed_ae (n := n) (M := M) huv]

theorem wkpNormChartL2Sq_const_smul
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} (c : ℝ) {u : M → ℝ}
    (hu : MemWkpChart (n := n) (M := M) k 2 u) :
    wkpNormChartL2Sq (n := n) (M := M) k (fun x => c * u x) =
      ‖c‖ₑ ^ (2 : ℕ) * wkpNormChartL2Sq (n := n) (M := M) k u := by
  unfold wkpNormChartL2Sq
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr ?_
  intro α
  rw [chartPushed_const_smul]
  exact DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace_const_smul
    (d := n) (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
    (hu α) c

theorem wkpNormChartL2_const_smul
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} (c : ℝ) {u : M → ℝ}
    (hu : MemWkpChart (n := n) (M := M) k 2 u) :
    wkpNormChartL2 (n := n) (M := M) k (fun x => c * u x) =
      ‖c‖ₑ * wkpNormChartL2 (n := n) (M := M) k u := by
  unfold wkpNormChartL2
  rw [wkpNormChartL2Sq_const_smul (n := n) (M := M) c hu]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  rw [show ((‖c‖ₑ : ℝ≥0∞) ^ (2 : ℕ)) = ‖c‖ₑ ^ ((2 : ℕ) : ℝ) by
    rw [ENNReal.rpow_natCast]]
  rw [← ENNReal.rpow_mul]
  norm_num

theorem wkpNormChartL2_add_le_aux
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    {k : ℕ}
    {u v : M → ℝ}
    (hu : MemWkpChart (n := n) (M := M) k 2 u)
    (hv : MemWkpChart (n := n) (M := M) k 2 v) :
    wkpNormChartL2 (n := n) (M := M) k (fun x => u x + v x) ≤
      wkpNormChartL2 (n := n) (M := M) k u +
        wkpNormChartL2 (n := n) (M := M) k v := by
  classical
  have h_per_α : ∀ α : M,
      DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2HalfSpace
        (d := n) k
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α
          (fun x => u x + v x))
        (chartTargetEuclid (n := n) (M := M) α) ≤
      DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2HalfSpace
          (d := n) k
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α) +
      DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2HalfSpace
          (d := n) k
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α v)
          (chartTargetEuclid (n := n) (M := M) α) := by
    intro α
    rw [chartPushed_add]
    exact DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2HalfSpace_add_le
      (d := n) (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
      (hu α) (hv α)
  set S : Set M := {α : M | (Function.support
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
        (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)).Nonempty}
      with hS_def
  have hPOU_localFin : LocallyFinite
      (fun α : M => Function.support
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)) :=
    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
      (modelWithCornersEuclideanHalfSpace n) M).locallyFinite
  have hS_finite : S.Finite := hPOU_localFin.finite_nonempty_of_compact
  set fU : M → ℝ≥0∞ := fun α =>
    DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2HalfSpace
      (d := n) k
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α u)
      (chartTargetEuclid (n := n) (M := M) α) with hfU_def
  set fV : M → ℝ≥0∞ := fun α =>
    DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2HalfSpace
      (d := n) k
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α v)
      (chartTargetEuclid (n := n) (M := M) α) with hfV_def
  set fUV : M → ℝ≥0∞ := fun α =>
    DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2HalfSpace
      (d := n) k
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α
        (fun x => u x + v x))
      (chartTargetEuclid (n := n) (M := M) α) with hfUV_def
  have h_finiteness_fU : ∀ α : M, fU α < (⊤ : ℝ≥0∞) := by
    intro α
    rw [hfU_def]
    exact
      DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2HalfSpace_lt_top_of_memWkpHalfSpace
      (d := n) (hu α)
  have h_finiteness_fV : ∀ α : M, fV α < (⊤ : ℝ≥0∞) := by
    intro α
    rw [hfV_def]
    exact
      DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2HalfSpace_lt_top_of_memWkpHalfSpace
      (d := n) (hv α)
  have h_finiteness_fUV : ∀ α : M, fUV α < (⊤ : ℝ≥0∞) := by
    intro α
    have := h_per_α α
    have h_rhs_ne : fU α + fV α ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨(h_finiteness_fU α).ne, (h_finiteness_fV α).ne⟩
    change fUV α < (⊤ : ℝ≥0∞)
    exact lt_of_le_of_lt this (lt_of_le_of_ne le_top h_rhs_ne)
  let fUR : M → ℝ := fun α => (fU α).toReal
  let fVR : M → ℝ := fun α => (fV α).toReal
  let fUVR : M → ℝ := fun α => (fUV α).toReal
  have hUR_nonneg : ∀ α, 0 ≤ fUR α := fun α => ENNReal.toReal_nonneg
  have hVR_nonneg : ∀ α, 0 ≤ fVR α := fun α => ENNReal.toReal_nonneg
  have hUVR_nonneg : ∀ α, 0 ≤ fUVR α := fun α => ENNReal.toReal_nonneg
  have h_per_α_R : ∀ α : M, fUVR α ≤ fUR α + fVR α := by
    intro α
    have h_lhs := h_per_α α
    have h_rhs_ne : fU α + fV α ≠ (⊤ : ℝ≥0∞) :=
      ENNReal.add_ne_top.mpr ⟨(h_finiteness_fU α).ne, (h_finiteness_fV α).ne⟩
    have h_lhs_le := ENNReal.toReal_mono h_rhs_ne h_lhs
    rw [ENNReal.toReal_add (h_finiteness_fU α).ne (h_finiteness_fV α).ne] at h_lhs_le
    exact h_lhs_le
  have h_zero_outside_U : ∀ α : M, α ∉ S → fU α = 0 := by
    intro α hα
    have hempty : (Function.support
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)) = ∅ := by
      rw [hS_def] at hα
      have h_not_nonempty : ¬ (Function.support
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)).Nonempty := by
        intro hne; exact hα hne
      exact Set.not_nonempty_iff_eq_empty.mp h_not_nonempty
    have hρ_empty : ∀ x : M, (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
        (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ) x = 0 := by
      intro x
      have : x ∉ Function.support
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ) := by
        rw [hempty]; exact Set.notMem_empty x
      simpa [Function.mem_support] using this
    have hChartPushed_zero : chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α u =
        (fun _ => (0 : ℝ)) := by
      funext y
      unfold chartPushed
      rw [hρ_empty]; ring
    change DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2HalfSpace
      (d := n) k _ _ = 0
    rw [hChartPushed_zero]
    exact DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2HalfSpace_zero_fun_zero
      (d := n) (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
  have h_zero_outside_V : ∀ α : M, α ∉ S → fV α = 0 := by
    intro α hα
    have hempty : (Function.support
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)) = ∅ := by
      rw [hS_def] at hα
      have h_not_nonempty : ¬ (Function.support
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)).Nonempty := by
        intro hne; exact hα hne
      exact Set.not_nonempty_iff_eq_empty.mp h_not_nonempty
    have hρ_empty : ∀ x : M, (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
        (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ) x = 0 := by
      intro x
      have : x ∉ Function.support
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ) := by
        rw [hempty]; exact Set.notMem_empty x
      simpa [Function.mem_support] using this
    have hChartPushed_zero : chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α v =
        (fun _ => (0 : ℝ)) := by
      funext y
      unfold chartPushed
      rw [hρ_empty]; ring
    change DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2HalfSpace
      (d := n) k _ _ = 0
    rw [hChartPushed_zero]
    exact DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2HalfSpace_zero_fun_zero
      (d := n) (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
  have h_zero_outside_UV : ∀ α : M, α ∉ S → fUV α = 0 := by
    intro α hα
    have hempty : (Function.support
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)) = ∅ := by
      rw [hS_def] at hα
      have h_not_nonempty : ¬ (Function.support
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)).Nonempty := by
        intro hne; exact hα hne
      exact Set.not_nonempty_iff_eq_empty.mp h_not_nonempty
    have hρ_empty : ∀ x : M, (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
        (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ) x = 0 := by
      intro x
      have : x ∉ Function.support
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ) := by
        rw [hempty]; exact Set.notMem_empty x
      simpa [Function.mem_support] using this
    have hChartPushed_zero : chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α
        (fun x => u x + v x) = (fun _ => (0 : ℝ)) := by
      funext y
      unfold chartPushed
      rw [hρ_empty]; ring
    change DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2HalfSpace
      (d := n) k _ _ = 0
    rw [hChartPushed_zero]
    exact DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2HalfSpace_zero_fun_zero
      (d := n) (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
  have htsum_eq_USq : ∑' α : M, (fU α) ^ (2 : ℕ) =
      ∑ α ∈ hS_finite.toFinset, (fU α) ^ (2 : ℕ) := by
    apply tsum_eq_sum
    intro α hα
    have hαS : α ∉ S := fun hαS => hα ((Set.Finite.mem_toFinset _).mpr hαS)
    rw [h_zero_outside_U α hαS]
    simp
  have htsum_eq_VSq : ∑' α : M, (fV α) ^ (2 : ℕ) =
      ∑ α ∈ hS_finite.toFinset, (fV α) ^ (2 : ℕ) := by
    apply tsum_eq_sum
    intro α hα
    have hαS : α ∉ S := fun hαS => hα ((Set.Finite.mem_toFinset _).mpr hαS)
    rw [h_zero_outside_V α hαS]
    simp
  have htsum_eq_UVSq : ∑' α : M, (fUV α) ^ (2 : ℕ) =
      ∑ α ∈ hS_finite.toFinset, (fUV α) ^ (2 : ℕ) := by
    apply tsum_eq_sum
    intro α hα
    have hαS : α ∉ S := fun hαS => hα ((Set.Finite.mem_toFinset _).mpr hαS)
    rw [h_zero_outside_UV α hαS]
    simp
  have h_chartL2Sq_U : wkpNormChartL2Sq (n := n) (M := M) k u =
      ∑ α ∈ hS_finite.toFinset, (fU α) ^ (2 : ℕ) := by
    unfold wkpNormChartL2Sq
    rw [show (∑' α : M,
        DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace
          (d := n) k
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α)) =
        ∑' α : M, (fU α) ^ (2 : ℕ) from
      tsum_congr (fun α => by
        rw [hfU_def,
          Sobolev.WithBoundary.Chart.wkpNormL2HalfSpace_sq_eq_wkpNormL2SqHalfSpace])]
    exact htsum_eq_USq
  have h_chartL2Sq_V : wkpNormChartL2Sq (n := n) (M := M) k v =
      ∑ α ∈ hS_finite.toFinset, (fV α) ^ (2 : ℕ) := by
    unfold wkpNormChartL2Sq
    rw [show (∑' α : M,
        DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace
          (d := n) k
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α v)
          (chartTargetEuclid (n := n) (M := M) α)) =
        ∑' α : M, (fV α) ^ (2 : ℕ) from
      tsum_congr (fun α => by
        rw [hfV_def,
          Sobolev.WithBoundary.Chart.wkpNormL2HalfSpace_sq_eq_wkpNormL2SqHalfSpace])]
    exact htsum_eq_VSq
  have h_chartL2Sq_UV : wkpNormChartL2Sq (n := n) (M := M) k (fun x => u x + v x) =
      ∑ α ∈ hS_finite.toFinset, (fUV α) ^ (2 : ℕ) := by
    unfold wkpNormChartL2Sq
    rw [show (∑' α : M,
        DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace
          (d := n) k
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α
            (fun x => u x + v x))
          (chartTargetEuclid (n := n) (M := M) α)) =
        ∑' α : M, (fUV α) ^ (2 : ℕ) from
      tsum_congr (fun α => by
        rw [hfUV_def,
          Sobolev.WithBoundary.Chart.wkpNormL2HalfSpace_sq_eq_wkpNormL2SqHalfSpace])]
    exact htsum_eq_UVSq
  have h_chartL2Sq_U_finite :
      wkpNormChartL2Sq (n := n) (M := M) k u ≠ (⊤ : ℝ≥0∞) := by
    rw [h_chartL2Sq_U]
    exact (ENNReal.sum_lt_top.mpr fun α _ =>
      ENNReal.pow_lt_top (h_finiteness_fU α)).ne
  have h_chartL2Sq_V_finite :
      wkpNormChartL2Sq (n := n) (M := M) k v ≠ (⊤ : ℝ≥0∞) := by
    rw [h_chartL2Sq_V]
    exact (ENNReal.sum_lt_top.mpr fun α _ =>
      ENNReal.pow_lt_top (h_finiteness_fV α)).ne
  have h_chartL2Sq_UV_finite :
      wkpNormChartL2Sq (n := n) (M := M) k (fun x => u x + v x) ≠ (⊤ : ℝ≥0∞) := by
    rw [h_chartL2Sq_UV]
    exact (ENNReal.sum_lt_top.mpr fun α _ =>
      ENNReal.pow_lt_top (h_finiteness_fUV α)).ne
  have h_chartL2Sq_U_toReal :
      (wkpNormChartL2Sq (n := n) (M := M) k u).toReal =
        ∑ α ∈ hS_finite.toFinset, fUR α ^ 2 := by
    rw [h_chartL2Sq_U]
    rw [ENNReal.toReal_sum (fun α _ => (ENNReal.pow_lt_top (h_finiteness_fU α)).ne)]
    refine Finset.sum_congr rfl ?_
    intro α _
    rw [ENNReal.toReal_pow]
  have h_chartL2Sq_V_toReal :
      (wkpNormChartL2Sq (n := n) (M := M) k v).toReal =
        ∑ α ∈ hS_finite.toFinset, fVR α ^ 2 := by
    rw [h_chartL2Sq_V]
    rw [ENNReal.toReal_sum (fun α _ => (ENNReal.pow_lt_top (h_finiteness_fV α)).ne)]
    refine Finset.sum_congr rfl ?_
    intro α _
    rw [ENNReal.toReal_pow]
  have h_chartL2Sq_UV_toReal :
      (wkpNormChartL2Sq (n := n) (M := M) k (fun x => u x + v x)).toReal =
        ∑ α ∈ hS_finite.toFinset, fUVR α ^ 2 := by
    rw [h_chartL2Sq_UV]
    rw [ENNReal.toReal_sum (fun α _ => (ENNReal.pow_lt_top (h_finiteness_fUV α)).ne)]
    refine Finset.sum_congr rfl ?_
    intro α _
    rw [ENNReal.toReal_pow]
  have h_real_triangle :
      Real.sqrt (∑ α ∈ hS_finite.toFinset, fUVR α ^ 2) ≤
        Real.sqrt (∑ α ∈ hS_finite.toFinset, fUR α ^ 2) +
          Real.sqrt (∑ α ∈ hS_finite.toFinset, fVR α ^ 2) := by
    let A : Type _ := { α : M // α ∈ hS_finite.toFinset }
    let aR : A → ℝ := fun α => fUR α.val
    let bR : A → ℝ := fun α => fVR α.val
    let cR : A → ℝ := fun α => fUVR α.val
    have h_per_a : ∀ a : A, cR a ≤ aR a + bR a := fun a => h_per_α_R a.val
    have hcR_nn : ∀ a : A, 0 ≤ cR a := fun a => hUVR_nonneg a.val
    have haR_nn : ∀ a : A, 0 ≤ aR a := fun a => hUR_nonneg a.val
    have hbR_nn : ∀ a : A, 0 ≤ bR a := fun a => hVR_nonneg a.val
    have h_eq_a :
        ∑ α ∈ hS_finite.toFinset, fUR α ^ 2 =
          ∑ a ∈ hS_finite.toFinset.attach, aR a ^ 2 :=
      (Finset.sum_attach hS_finite.toFinset (fun α => fUR α ^ 2)).symm
    have h_eq_b :
        ∑ α ∈ hS_finite.toFinset, fVR α ^ 2 =
          ∑ a ∈ hS_finite.toFinset.attach, bR a ^ 2 :=
      (Finset.sum_attach hS_finite.toFinset (fun α => fVR α ^ 2)).symm
    have h_eq_c :
        ∑ α ∈ hS_finite.toFinset, fUVR α ^ 2 =
          ∑ a ∈ hS_finite.toFinset.attach, cR a ^ 2 :=
      (Finset.sum_attach hS_finite.toFinset (fun α => fUVR α ^ 2)).symm
    rw [h_eq_a, h_eq_b, h_eq_c]
    have h_compsq_le : ∀ a ∈ hS_finite.toFinset.attach,
        cR a ^ 2 ≤ (aR a + bR a) ^ 2 := by
      intro a _
      have hcR_nn' : 0 ≤ cR a := hcR_nn a
      have hsum_nn : 0 ≤ aR a + bR a := add_nonneg (haR_nn a) (hbR_nn a)
      nlinarith [h_per_a a, hcR_nn', hsum_nn,
        sq_nonneg (cR a - (aR a + bR a)), sq_nonneg (cR a + (aR a + bR a))]
    have h_sqrt_le_sum :
        Real.sqrt (∑ a ∈ hS_finite.toFinset.attach, cR a ^ 2) ≤
          Real.sqrt (∑ a ∈ hS_finite.toFinset.attach, (aR a + bR a) ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum h_compsq_le)
    have h_minkowski :
        Real.sqrt (∑ a ∈ hS_finite.toFinset.attach, (aR a + bR a) ^ 2) ≤
          Real.sqrt (∑ a ∈ hS_finite.toFinset.attach, aR a ^ 2) +
          Real.sqrt (∑ a ∈ hS_finite.toFinset.attach, bR a ^ 2) := by
      let FR : EuclideanSpace ℝ A := WithLp.toLp 2 aR
      let GR : EuclideanSpace ℝ A := WithLp.toLp 2 bR
      have hFR_apply : ∀ a, FR a = aR a := fun a => rfl
      have hGR_apply : ∀ a, GR a = bR a := fun a => rfl
      have h_norm_FR : ‖FR‖ = Real.sqrt (∑ a ∈ hS_finite.toFinset.attach, aR a ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        rw [show (∑ a : A, ‖FR a‖ ^ 2) =
            ∑ a ∈ hS_finite.toFinset.attach, ‖FR a‖ ^ 2 from rfl]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [Real.norm_eq_abs, sq_abs, hFR_apply]
      have h_norm_GR : ‖GR‖ = Real.sqrt (∑ a ∈ hS_finite.toFinset.attach, bR a ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        rw [show (∑ a : A, ‖GR a‖ ^ 2) =
            ∑ a ∈ hS_finite.toFinset.attach, ‖GR a‖ ^ 2 from rfl]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [Real.norm_eq_abs, sq_abs, hGR_apply]
      have h_norm_FRpGR :
          ‖FR + GR‖ = Real.sqrt (∑ a ∈ hS_finite.toFinset.attach, (aR a + bR a) ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        rw [show (∑ a : A, ‖(FR + GR) a‖ ^ 2) =
            ∑ a ∈ hS_finite.toFinset.attach, ‖(FR + GR) a‖ ^ 2 from rfl]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [Real.norm_eq_abs, sq_abs]
        change ((FR a + GR a) ^ 2 : ℝ) = _
        rw [hFR_apply, hGR_apply]
      have h_lp_triangle : ‖FR + GR‖ ≤ ‖FR‖ + ‖GR‖ := norm_add_le FR GR
      rw [← h_norm_FRpGR, ← h_norm_FR, ← h_norm_GR]
      exact h_lp_triangle
    linarith
  rw [wkpNormChartL2_eq_ofReal_sqrt_toReal h_chartL2Sq_UV_finite]
  rw [wkpNormChartL2_eq_ofReal_sqrt_toReal h_chartL2Sq_U_finite]
  rw [wkpNormChartL2_eq_ofReal_sqrt_toReal h_chartL2Sq_V_finite]
  rw [h_chartL2Sq_U_toReal, h_chartL2Sq_V_toReal, h_chartL2Sq_UV_toReal]
  rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h_real_triangle

def wkpInnerChartL2
    [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (u v : M → ℝ) : ℝ :=
  ∑' α : M,
    DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpInnerL2HalfSpace
      (d := n)
      k
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α u)
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α v)
      (chartTargetEuclid (n := n) (M := M) α)

theorem wkpInnerChartL2_eq_tsum
    [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (u v : M → ℝ) :
    wkpInnerChartL2 (n := n) (M := M) k u v =
      ∑' α : M,
        DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpInnerL2HalfSpace
          (d := n)
          k
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α v)
          (chartTargetEuclid (n := n) (M := M) α) := rfl

theorem wkpInnerChartL2_comm
    [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (u v : M → ℝ) :
    wkpInnerChartL2 (n := n) (M := M) k u v =
      wkpInnerChartL2 (n := n) (M := M) k v u := by
  unfold wkpInnerChartL2
  refine tsum_congr ?_
  intro α
  exact DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpInnerL2HalfSpace_comm
    (d := n) k _ _ _

theorem wkpInnerChartL2_self_nonneg
    [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (u : M → ℝ) :
    0 ≤ wkpInnerChartL2 (n := n) (M := M) k u u := by
  unfold wkpInnerChartL2
  exact tsum_nonneg fun α =>
    DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpInnerL2HalfSpace_self_nonneg
      (d := n) k _ _

def WkpChartL2
    [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) : Type _ :=
  ↥(wkpChartSubmodule (n := n) (M := M) k 2 (by norm_num : (1 : ℝ≥0∞) ≤ 2))

instance instAddCommGroupWkpChartL2
    [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) :
    AddCommGroup (WkpChartL2 (n := n) (M := M) k) :=
  inferInstanceAs (AddCommGroup ↥(wkpChartSubmodule (n := n) (M := M) k 2
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)))

instance instModuleRealWkpChartL2
    [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) :
    Module ℝ (WkpChartL2 (n := n) (M := M) k) :=
  inferInstanceAs (Module ℝ ↥(wkpChartSubmodule (n := n) (M := M) k 2
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)))

def wkpChartL2Fun
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ}
    (u : WkpChartL2 (n := n) (M := M) k) : M → ℝ :=
  Subtype.val (α := (M → ℝ))
    (p := fun u => u ∈ wkpChartSubmodule (n := n) (M := M) k 2
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)) u

lemma wkpChartL2Fun_memWkpChart
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ}
    (u : WkpChartL2 (n := n) (M := M) k) :
    MemWkpChart (n := n) (M := M) k 2 (wkpChartL2Fun u) :=
  Subtype.property
    (α := (M → ℝ))
    (p := fun u => u ∈ wkpChartSubmodule (n := n) (M := M) k 2
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)) u

@[simp]
lemma wkpChartL2Fun_add
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ}
    (u v : WkpChartL2 (n := n) (M := M) k) :
    wkpChartL2Fun (u + v) = fun x => wkpChartL2Fun u x + wkpChartL2Fun v x := by
  ext x; rfl

@[simp]
lemma wkpChartL2Fun_smul
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ}
    (c : ℝ) (u : WkpChartL2 (n := n) (M := M) k) :
    wkpChartL2Fun (c • u) = fun x => c * wkpChartL2Fun u x := by
  ext x; rfl

@[simp]
lemma wkpChartL2Fun_zero
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} :
    wkpChartL2Fun (0 : WkpChartL2 (n := n) (M := M) k) = (fun _ => 0) := rfl

instance instNormWkpChartL2
    [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) :
    Norm (WkpChartL2 (n := n) (M := M) k) where
  norm u := (wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun u)).toReal

@[simp]
lemma norm_wkpChartL2_def
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ}
    (u : WkpChartL2 (n := n) (M := M) k) :
    ‖u‖ = (wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun u)).toReal := rfl

lemma wkpChartL2_seminormedSpace_core
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) :
    SeminormedSpace.Core ℝ (WkpChartL2 (n := n) (M := M) k) where
  norm_nonneg u := ENNReal.toReal_nonneg
  norm_smul c u := by
    have hu_mem := wkpChartL2Fun_memWkpChart u
    change (wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun (c • u))).toReal =
      ‖c‖ * (wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun u)).toReal
    rw [wkpChartL2Fun_smul]
    rw [wkpNormChartL2_const_smul (n := n) (M := M) c hu_mem]
    rw [ENNReal.toReal_mul, toReal_eNorm]
  norm_triangle u v := by
    have hu_mem := wkpChartL2Fun_memWkpChart u
    have hv_mem := wkpChartL2Fun_memWkpChart v
    change (wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun (u + v))).toReal ≤
      (wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun u)).toReal +
        (wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun v)).toReal
    rw [wkpChartL2Fun_add]
    have h_add_le := wkpNormChartL2_add_le_aux (n := n) (M := M) hu_mem hv_mem
    have hu_lt : wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun u) < ⊤ :=
      wkpNormChartL2_lt_top_of_memWkpChart (n := n) (M := M) hu_mem
    have hv_lt : wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun v) < ⊤ :=
      wkpNormChartL2_lt_top_of_memWkpChart (n := n) (M := M) hv_mem
    have hu_ne : wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun u) ≠ ⊤ := hu_lt.ne
    have hv_ne : wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun v) ≠ ⊤ := hv_lt.ne
    have hRHS_ne : wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun u) +
        wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun v) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hu_ne, hv_ne⟩
    have hToReal := ENNReal.toReal_mono hRHS_ne h_add_le
    rw [ENNReal.toReal_add hu_ne hv_ne] at hToReal
    exact hToReal

instance instSeminormedAddCommGroupWkpChartL2
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) :
    SeminormedAddCommGroup (WkpChartL2 (n := n) (M := M) k) :=
  SeminormedAddCommGroup.ofCore (wkpChartL2_seminormedSpace_core (n := n) (M := M) k)

instance instNormedSpaceRealWkpChartL2
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) :
    NormedSpace ℝ (WkpChartL2 (n := n) (M := M) k) where
  norm_smul_le c u := by
    have hu_mem := wkpChartL2Fun_memWkpChart u
    change (wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun (c • u))).toReal ≤
      ‖c‖ * (wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun u)).toReal
    rw [wkpChartL2Fun_smul]
    rw [wkpNormChartL2_const_smul (n := n) (M := M) c hu_mem]
    rw [ENNReal.toReal_mul, toReal_eNorm]

def WkpChartL2Quot
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) : Type _ :=
  SeparationQuotient (WkpChartL2 (n := n) (M := M) k)

instance instAddCommGroupWkpChartL2Quot
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) :
    AddCommGroup (WkpChartL2Quot (n := n) (M := M) k) :=
  inferInstanceAs (AddCommGroup
    (SeparationQuotient (WkpChartL2 (n := n) (M := M) k)))

instance instNormedAddCommGroupWkpChartL2Quot
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) :
    NormedAddCommGroup (WkpChartL2Quot (n := n) (M := M) k) :=
  inferInstanceAs (NormedAddCommGroup
    (SeparationQuotient (WkpChartL2 (n := n) (M := M) k)))

instance instModuleWkpChartL2Quot
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) :
    Module ℝ (WkpChartL2Quot (n := n) (M := M) k) :=
  inferInstanceAs (Module ℝ
    (SeparationQuotient (WkpChartL2 (n := n) (M := M) k)))

instance instNormedSpaceRealWkpChartL2Quot
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) :
    NormedSpace ℝ (WkpChartL2Quot (n := n) (M := M) k) :=
  inferInstanceAs (NormedSpace ℝ
    (SeparationQuotient (WkpChartL2 (n := n) (M := M) k)))

instance instInnerWkpChartL2
    [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) :
    Inner ℝ (WkpChartL2 (n := n) (M := M) k) where
  inner u v :=
    wkpInnerChartL2 (n := n) (M := M) k (wkpChartL2Fun u) (wkpChartL2Fun v)

@[simp]
lemma inner_wkpChartL2_def
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ}
    (u v : WkpChartL2 (n := n) (M := M) k) :
    @inner ℝ _ _ u v =
      wkpInnerChartL2 (n := n) (M := M) k (wkpChartL2Fun u) (wkpChartL2Fun v) := rfl

private def activeChartSupport
    [T2Space M] [SigmaCompactSpace M] : Set M :=
  { α : M | (Function.support
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
        (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)).Nonempty }

private theorem activeChartSupport_finite
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] :
    (activeChartSupport (n := n) (M := M)).Finite :=
  ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
    (modelWithCornersEuclideanHalfSpace n) M).locallyFinite).finite_nonempty_of_compact

private theorem chartPushed_eq_zero_off_activeChartSupport
    [T2Space M] [SigmaCompactSpace M]
    (α : M) (hα : α ∉ activeChartSupport (n := n) (M := M)) (u : M → ℝ) :
    chartPushed (n := n) (M := M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
        (modelWithCornersEuclideanHalfSpace n) M) α u =
      (fun _ => (0 : ℝ)) := by
  unfold activeChartSupport at hα
  have hempty : (Function.support
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
        (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)) = ∅ := by
    have h_not_nonempty : ¬ (Function.support
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ)).Nonempty := by
      intro hne; exact hα hne
    exact Set.not_nonempty_iff_eq_empty.mp h_not_nonempty
  have hρ_empty : ∀ x : M, (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
      (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ) x = 0 := by
    intro x
    have : x ∉ Function.support
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M α : M → ℝ) := by
      rw [hempty]; exact Set.notMem_empty x
    simpa [Function.mem_support] using this
  funext y
  unfold chartPushed
  rw [hρ_empty]; ring

private theorem wkpInnerChartL2_eq_finsum
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (u v : M → ℝ) :
    wkpInnerChartL2 (n := n) (M := M) k u v =
      ∑ α ∈ (activeChartSupport_finite (n := n) (M := M)).toFinset,
        DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpInnerL2HalfSpace
          (d := n) k
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α v)
          (chartTargetEuclid (n := n) (M := M) α) := by
  unfold wkpInnerChartL2
  apply tsum_eq_sum
  intro α hα
  have hα_off : α ∉ activeChartSupport (n := n) (M := M) := fun hαS =>
    hα ((Set.Finite.mem_toFinset _).mpr hαS)
  rw [chartPushed_eq_zero_off_activeChartSupport (n := n) (M := M) α hα_off u]
  unfold DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpInnerL2HalfSpace
  unfold DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpInnerL2
  refine Finset.sum_eq_zero ?_
  intro j _
  refine Finset.sum_eq_zero ?_
  intro β _
  have hΩ_open : IsOpen
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace_isOpen
      (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
  have h_iter_zero :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial_ae_zero_of_input_ae_zero
      (d := n) (p := (2 : ℝ≥0∞)) (by norm_num) hΩ_open j β
      (Filter.Eventually.of_forall (fun _ => rfl))
  rw [show (∫ x in
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
        (d := n) (2 : ℝ≥0∞) j β
        (fun _ => (0 : ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α)) x *
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
        (d := n) (2 : ℝ≥0∞) j β
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α v)
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α)) x) =
      ∫ x in
        DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α), 0 by
    refine integral_congr_ae ?_
    filter_upwards [h_iter_zero] with x hx
    rw [hx]; ring]
  simp

private theorem wkpNormChartL2Sq_toReal_eq_finsum
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {u : M → ℝ} (hu : MemWkpChart (n := n) (M := M) k 2 u) :
    (wkpNormChartL2Sq (n := n) (M := M) k u).toReal =
      ∑ α ∈ (activeChartSupport_finite (n := n) (M := M)).toFinset,
        (DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace
          (d := n) k
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α)).toReal := by
  classical
  unfold wkpNormChartL2Sq
  have h_zero_outside : ∀ α : M,
      α ∉ (activeChartSupport_finite (n := n) (M := M)).toFinset →
      DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace
        (d := n) k
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α u)
        (chartTargetEuclid (n := n) (M := M) α) = 0 := by
    intro α hα
    have hα_off : α ∉ activeChartSupport (n := n) (M := M) := fun hαS =>
      hα ((Set.Finite.mem_toFinset _).mpr hαS)
    rw [chartPushed_eq_zero_off_activeChartSupport (n := n) (M := M) α hα_off u]
    exact DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace_zero_fun_zero
      (d := n) (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
  have h_finiteness : ∀ α ∈ (activeChartSupport_finite (n := n) (M := M)).toFinset,
      DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace
        (d := n) k
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α u)
        (chartTargetEuclid (n := n) (M := M) α) ≠ ⊤ := by
    intro α _
    exact
      (Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace_lt_top_of_memWkpHalfSpace
      (d := n) (hu α)).ne
  rw [tsum_eq_sum h_zero_outside]
  rw [ENNReal.toReal_sum h_finiteness]

private theorem wkpInnerChartL2_self_eq_finsum
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (u : M → ℝ) :
    wkpInnerChartL2 (n := n) (M := M) k u u =
      ∑ α ∈ (activeChartSupport_finite (n := n) (M := M)).toFinset,
        DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpInnerL2HalfSpace
          (d := n) k
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α) :=
  wkpInnerChartL2_eq_finsum (n := n) (M := M) k u u

private theorem wkpChartL2_norm_sq_eq_inner
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (u : WkpChartL2 (n := n) (M := M) k) :
    ‖u‖ ^ 2 = wkpInnerChartL2 (n := n) (M := M) k
      (wkpChartL2Fun u) (wkpChartL2Fun u) := by
  classical
  have hu_mem := wkpChartL2Fun_memWkpChart u
  have h_chartL2_sq :
      (wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun u)) ^ (2 : ℕ) =
        wkpNormChartL2Sq (n := n) (M := M) k (wkpChartL2Fun u) := by
    unfold wkpNormChartL2
    rw [show ((wkpNormChartL2Sq (n := n) (M := M) k (wkpChartL2Fun u)) ^
        ((1 : ℝ) / 2)) ^ (2 : ℕ) =
        (wkpNormChartL2Sq (n := n) (M := M) k (wkpChartL2Fun u)) ^
        (((1 : ℝ) / 2) * ((2 : ℕ) : ℝ)) by
      rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]]
    rw [show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num]
    rw [ENNReal.rpow_one]
  have h_norm_sq :
      ‖u‖ ^ 2 = (wkpNormChartL2Sq (n := n) (M := M) k (wkpChartL2Fun u)).toReal := by
    change (wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun u)).toReal ^ 2 = _
    rw [show ((wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun u)).toReal ^ 2 : ℝ) =
        ((wkpNormChartL2 (n := n) (M := M) k (wkpChartL2Fun u)) ^ (2 : ℕ)).toReal from by
      rw [ENNReal.toReal_pow]]
    rw [h_chartL2_sq]
  rw [h_norm_sq]
  rw [wkpNormChartL2Sq_toReal_eq_finsum (n := n) (M := M) hu_mem]
  rw [wkpInnerChartL2_self_eq_finsum (n := n) (M := M) k (wkpChartL2Fun u)]
  refine Finset.sum_congr rfl ?_
  intro α _
  exact
    Sobolev.WithBoundary.Chart.wkpNormL2SqHalfSpace_toReal_eq_wkpInnerL2HalfSpace_self
    (d := n) (hu_mem α)

private theorem wkpInnerChartL2_apply_comm
    [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (u v : WkpChartL2 (n := n) (M := M) k) :
    @inner ℝ _ _ v u = @inner ℝ _ _ u v := by
  change wkpInnerChartL2 (n := n) (M := M) k _ _ = _
  rw [wkpInnerChartL2_comm (n := n) (M := M) k (wkpChartL2Fun v) (wkpChartL2Fun u)]
  rfl

theorem wkpInnerChartL2_apply_add_left
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (u v w : WkpChartL2 (n := n) (M := M) k) :
    @inner ℝ _ _ (u + v) w = @inner ℝ _ _ u w + @inner ℝ _ _ v w := by
  classical
  have hu_mem := wkpChartL2Fun_memWkpChart u
  have hv_mem := wkpChartL2Fun_memWkpChart v
  have hw_mem := wkpChartL2Fun_memWkpChart w
  change wkpInnerChartL2 (n := n) (M := M) k _ _ = _
  rw [wkpChartL2Fun_add]
  rw [wkpInnerChartL2_eq_finsum (n := n) (M := M) k _ (wkpChartL2Fun w)]
  rw [show (@inner ℝ _ _ u w + @inner ℝ _ _ v w) =
      wkpInnerChartL2 (n := n) (M := M) k (wkpChartL2Fun u) (wkpChartL2Fun w) +
      wkpInnerChartL2 (n := n) (M := M) k (wkpChartL2Fun v) (wkpChartL2Fun w) from rfl]
  rw [wkpInnerChartL2_eq_finsum (n := n) (M := M) k (wkpChartL2Fun u) (wkpChartL2Fun w)]
  rw [wkpInnerChartL2_eq_finsum (n := n) (M := M) k (wkpChartL2Fun v) (wkpChartL2Fun w)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro α _
  rw [chartPushed_add]
  exact DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpInnerL2HalfSpace_add_left
    (d := n) (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
    (hu_mem α) (hv_mem α) (hw_mem α)

private theorem wkpInnerChartL2_apply_smul_left
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (u v : WkpChartL2 (n := n) (M := M) k) (r : ℝ) :
    @inner ℝ _ _ (r • u) v = r * @inner ℝ _ _ u v := by
  classical
  have hu_mem := wkpChartL2Fun_memWkpChart u
  change wkpInnerChartL2 (n := n) (M := M) k _ _ = _
  rw [wkpChartL2Fun_smul]
  rw [show (r * @inner ℝ _ _ u v) =
      r * wkpInnerChartL2 (n := n) (M := M) k (wkpChartL2Fun u) (wkpChartL2Fun v) from rfl]
  rw [wkpInnerChartL2_eq_finsum (n := n) (M := M) k _ (wkpChartL2Fun v)]
  rw [wkpInnerChartL2_eq_finsum (n := n) (M := M) k (wkpChartL2Fun u) (wkpChartL2Fun v)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro α _
  rw [chartPushed_const_smul]
  exact DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.wkpInnerL2HalfSpace_smul_left
    (d := n) (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
    _ (hu_mem α) r

instance instInnerProductSpaceRealWkpChartL2
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) :
    InnerProductSpace ℝ (WkpChartL2 (n := n) (M := M) k) where
  norm_sq_eq_re_inner u := by
    change ‖u‖ ^ 2 =
      wkpInnerChartL2 (n := n) (M := M) k (wkpChartL2Fun u) (wkpChartL2Fun u)
    exact wkpChartL2_norm_sq_eq_inner (n := n) (M := M) k u
  conj_inner_symm u v := by
    change (@inner ℝ _ _ v u) = (@inner ℝ _ _ u v)
    exact wkpInnerChartL2_apply_comm (n := n) (M := M) k u v
  add_left u v w := wkpInnerChartL2_apply_add_left (n := n) (M := M) k u v w
  smul_left u v r := by
    change @inner ℝ _ _ (r • u) v = r * @inner ℝ _ _ u v
    exact wkpInnerChartL2_apply_smul_left (n := n) (M := M) k u v r

instance instInnerProductSpaceRealWkpChartL2Quot
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) :
    InnerProductSpace ℝ (WkpChartL2Quot (n := n) (M := M) k) :=
  inferInstanceAs (InnerProductSpace ℝ
    (SeparationQuotient (WkpChartL2 (n := n) (M := M) k)))

end WithBoundary
end Sobolev
end Analysis
end DifferentialGeometry
