module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import DifferentialGeometry.Analysis.Integration.LpNorm
public import DifferentialGeometry.Analysis.Integration.Entropy.LogSobolev
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Estimate
public import DifferentialGeometry.Analysis.Sobolev.Energy
public import DifferentialGeometry.Analysis.Sobolev.L2Normalization
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open MeasureTheory Set Bundle Manifold Function
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry
namespace Geometry
namespace Flow
namespace RicciFlow
namespace Perelman

open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Integration
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_l2_normalized_cutoff_with_energy_bound
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (a : M)
    {r : ℝ} (hr : 0 < r) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ v ∧
      support v ⊆
        {x | riemannianEDistOf (I := I) g a x < ENNReal.ofReal r} ∧
      (∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1 ∧
      Integrable (fun x => g.inner x (gradFun (I := I) g v x)
        (gradFun (I := I) g v x)) (riemannianVolumeMeasure I M g) ∧
      (∫ x, g.inner x (gradFun (I := I) g v x)
          (gradFun (I := I) g v x)
          ∂(riemannianVolumeMeasure I M g)) ≤
        ((ENNReal.ofReal (5 / r) *
            (riemannianVolumeMeasure I M g
              {x | riemannianEDistOf (I := I) g a x < ENNReal.ofReal r}) ^
                (1 / 2 : ℝ)).toReal /
          (((riemannianVolumeMeasure I M g
              {x | riemannianEDistOf (I := I) g a x <
                ENNReal.ofReal (r / 2)}) ^ (1 / 2 : ℝ) / 2).toReal)) ^ 2 := by
  classical
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let A : Set M :=
    {x | riemannianEDistOf (I := I) g a x < ENNReal.ofReal (r / 2)}
  let U : Set M :=
    {x | riemannianEDistOf (I := I) g a x < ENNReal.ofReal r}
  have hAopen : IsOpen A := by
    dsimp only [A]
    exact isOpen_lt
      (by
        unfold riemannianEDistOf
        exact DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g a)
      continuous_const
  have hAne : A.Nonempty := by
    refine ⟨a, ?_⟩
    simp only [A, mem_ofPred_eq, riemannianEDistOf,
      Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  let : μ.IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  have hμA : 0 < μ A := hAopen.measure_pos μ hAne
  let massScale : ENNReal := (μ A) ^ (1 / 2 : ℝ) / 2
  let gradScale : ENNReal :=
    ENNReal.ofReal (5 / r) * (μ U) ^ (1 / 2 : ℝ)
  have hmass_pos : 0 < massScale := by
    have hrpow_pos : 0 < (μ A) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_pos_of_nonneg hμA (by norm_num)
    exact ENNReal.div_pos hrpow_pos.ne' (by norm_num)
  have hmass_top : massScale ≠ (⊤ : ENNReal) := by
    exact ENNReal.div_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ A))
      (by norm_num)
  have hgrad_top : gradScale ≠ (⊤ : ENNReal) := by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ U))
  obtain ⟨φ, hφ, hφsupport, hφlower, hφgrad⟩ :=
    exists_cutoff_energy (I := I) (M := M) g a hr
  have hφpos : 0 < eLpNorm φ 2 μ := by
    exact hmass_pos.trans_le hφlower
  let gp : M → ℝ := fun x => Real.sqrt (g.inner x
    (gradFun (I := I) g φ x) (gradFun (I := I) g φ x))
  have hgpmem : MemLp gp 2 μ := by
    exact hφgrad.trans_lt (lt_top_iff_ne_top.mpr hgrad_top)
  obtain ⟨v, hv, hvsupp, hvmass, hvgradi, hvenergy⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_l2_normalized_smul
      (I := I) (M := M) g hφ hφpos hgpmem
  have hφmem : MemLp φ 2 μ :=
    hφ.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨v, hv, ?_, hvmass, hvgradi, ?_⟩
  · intro x hx
    exact hφsupport (subset_tsupport φ (hvsupp hx))
  · have hgrad_real : (eLpNorm gp 2 μ).toReal ≤ gradScale.toReal :=
      ENNReal.toReal_mono hgrad_top hφgrad
    have hmass_real : massScale.toReal ≤ (eLpNorm φ 2 μ).toReal :=
      ENNReal.toReal_mono hφmem.eLpNorm_ne_top hφlower
    have hmass_real_pos : 0 < massScale.toReal :=
      ENNReal.toReal_pos hmass_pos.ne' hmass_top
    have hφnorm_pos : 0 < (eLpNorm φ 2 μ).toReal :=
      ENNReal.toReal_pos hφpos.ne' (by
        exact hφmem.eLpNorm_ne_top)
    have hratio :
        (eLpNorm gp 2 μ).toReal / (eLpNorm φ 2 μ).toReal ≤
          gradScale.toReal / massScale.toReal := by
      calc
        (eLpNorm gp 2 μ).toReal / (eLpNorm φ 2 μ).toReal ≤
            gradScale.toReal / (eLpNorm φ 2 μ).toReal :=
          div_le_div_of_nonneg_right hgrad_real hφnorm_pos.le
        _ ≤ gradScale.toReal / massScale.toReal :=
          div_le_div_of_nonneg_left ENNReal.toReal_nonneg
            hmass_real_pos hmass_real
    calc
      (∫ x, g.inner x (gradFun (I := I) g v x)
          (gradFun (I := I) g v x) ∂μ) =
          ((eLpNorm gp 2 μ).toReal / (eLpNorm φ 2 μ).toReal) ^ 2 := by
        rw [hvenergy, div_pow]
      _ ≤ (gradScale.toReal / massScale.toReal) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg ENNReal.toReal_nonneg hφnorm_pos.le) hratio 2

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_cutoff_wform
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (a : M)
    {r : ℝ} (hr : 0 < r) {R : M → ℝ} (hRcont : Continuous R)
    {tau K C : ℝ} (htau : 0 ≤ tau)
    (hR : ∀ x, riemannianEDistOf (I := I) g a x < ENNReal.ofReal r → R x ≤ K) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ v ∧
      support v ⊆
        {x | riemannianEDistOf (I := I) g a x < ENNReal.ofReal r} ∧
      (∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1 ∧
      Integrable (fun x => g.inner x (gradFun (I := I) g v x)
        (gradFun (I := I) g v x)) (riemannianVolumeMeasure I M g) ∧
      (∫ x, 4 * tau *
            g.inner x (gradFun (I := I) g v x) (gradFun (I := I) g v x) +
          tau * R x * v x ^ 2 - v x ^ 2 * Real.log (v x ^ 2) + C * v x ^ 2
          ∂(riemannianVolumeMeasure I M g)) ≤
        4 * tau *
            ((ENNReal.ofReal (5 / r) *
                (riemannianVolumeMeasure I M g
                  {x | riemannianEDistOf (I := I) g a x < ENNReal.ofReal r}) ^
                    (1 / 2 : ℝ)).toReal /
              (((riemannianVolumeMeasure I M g
                  {x | riemannianEDistOf (I := I) g a x <
                    ENNReal.ofReal (r / 2)}) ^ (1 / 2 : ℝ) / 2).toReal)) ^ 2 +
          tau * K +
          Real.log (riemannianVolumeMeasure I M g
            {x | riemannianEDistOf (I := I) g a x < ENNReal.ofReal r}).toReal + C := by
  classical
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let U : Set M :=
    {x | riemannianEDistOf (I := I) g a x < ENNReal.ofReal r}
  let energyBound : ℝ :=
    ((ENNReal.ofReal (5 / r) * (μ U) ^ (1 / 2 : ℝ)).toReal /
      (((μ {x | riemannianEDistOf (I := I) g a x <
        ENNReal.ofReal (r / 2)}) ^ (1 / 2 : ℝ) / 2).toReal)) ^ 2
  let : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  obtain ⟨v, hv, hvsupp, hvmass, hvgradi, hvenergy⟩ :=
    exists_l2_normalized_cutoff_with_energy_bound (I := I) (M := M) g a hr
  have hv2i : Integrable (fun x => v x ^ 2) μ :=
    (hv.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have henti : Integrable (fun x => v x ^ 2 * Real.log (v x ^ 2)) μ :=
    (Real.continuous_mul_log.comp (hv.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRi : Integrable (fun x => R x * v x ^ 2) μ :=
    (hRcont.mul (hv.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨v, hv, hvsupp, hvmass, hvgradi, ?_⟩
  exact DifferentialGeometry.Integral.Measure.weighted_log_entropy_integral_le
    (U := U) (v := v) (R := R)
    (gradSq := fun x => g.inner x (gradFun (I := I) g v x)
      (gradFun (I := I) g v x))
    (tau := tau) (K := K) (G := energyBound) (C := C) μ
    hv.continuous.measurable hv2i hvmass henti hvsupp hvgradi hvenergy hRi
    (fun x hx => hR x hx) htau

end Perelman
end RicciFlow
end Flow
end Geometry
end DifferentialGeometry
