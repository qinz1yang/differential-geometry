module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothFChartResidual.BilinearBound
public import DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.Iterated

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace IteratedBaseFChartRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1ComplResidual
open DifferentialGeometry.Analysis.Laplacian.GradInnerCLMChartFormula
open DifferentialGeometry.Analysis.Laplacian.SmoothFChartResidualBilinearBound
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma memWkp_chartPushedRaw_etaTimesV_succ
    (g : SmoothRiemannianMetric I M) (α : M) (m : ℕ) (v : SmoothScalar g) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (m + 1) 2
      (chartPushedRaw (I := I) (M := M) α
        (etaTimesV (I := I) (M := M) α v.toFun))
      (chartTargetEuclid (I := I) (M := M) α) := by
  have hηv_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (etaTimesV (I := I) (M := M) α v.toFun) :=
    etaTimesV_smooth (I := I) (M := M) α v.smooth
  have hηv_support : tsupport (etaTimesV (I := I) (M := M) α v.toFun) ⊆
      (chartAt H α).source :=
    tsupport_etaTimesV_subset (I := I) (M := M) α v.toFun
  have hCP_smooth : ContDiff ℝ ∞
      (chartPushedRaw (I := I) (M := M) α
        (etaTimesV (I := I) (M := M) α v.toFun)) :=
    chartPushedRaw_contDiff (I := I) (M := M) hηv_smooth hηv_support
  have hCP_compact : HasCompactSupport
      (chartPushedRaw (I := I) (M := M) α
        (etaTimesV (I := I) (M := M) α v.toFun)) :=
    DiffChartBilinearH1ComplResidualMemW1p.hasCompactSupport_chartPushedRaw_of_tsupport_subset_source (I := I) (M := M) hηv_support
  have hCP_tsupp : tsupport (chartPushedRaw (I := I) (M := M) α
        (etaTimesV (I := I) (M := M) α v.toFun)) ⊆
      chartTargetEuclid (I := I) (M := M) α :=
    tsupport_chartPushedRaw_subset_chartTargetEuclid (I := I) (M := M) hηv_support
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
    (d := Module.finrank ℝ E)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    hCP_smooth hCP_compact hCP_tsupp (by norm_num : (1 : ℝ≥0∞) ≤ 2) (m + 1)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma memWkp_chartPushedRaw_etaTimesV
    (g : SmoothRiemannianMetric I M) (α : M) (m : ℕ) (v : SmoothScalar g) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) m 2
      (chartPushedRaw (I := I) (M := M) α
        (etaTimesV (I := I) (M := M) α v.toFun))
      (chartTargetEuclid (I := I) (M := M) α) := by
  have hηv_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (etaTimesV (I := I) (M := M) α v.toFun) :=
    etaTimesV_smooth (I := I) (M := M) α v.smooth
  have hηv_support : tsupport (etaTimesV (I := I) (M := M) α v.toFun) ⊆
      (chartAt H α).source :=
    tsupport_etaTimesV_subset (I := I) (M := M) α v.toFun
  have hCP_smooth : ContDiff ℝ ∞
      (chartPushedRaw (I := I) (M := M) α
        (etaTimesV (I := I) (M := M) α v.toFun)) :=
    chartPushedRaw_contDiff (I := I) (M := M) hηv_smooth hηv_support
  have hCP_compact : HasCompactSupport
      (chartPushedRaw (I := I) (M := M) α
        (etaTimesV (I := I) (M := M) α v.toFun)) :=
    DiffChartBilinearH1ComplResidualMemW1p.hasCompactSupport_chartPushedRaw_of_tsupport_subset_source (I := I) (M := M) hηv_support
  have hCP_tsupp : tsupport (chartPushedRaw (I := I) (M := M) α
        (etaTimesV (I := I) (M := M) α v.toFun)) ⊆
      chartTargetEuclid (I := I) (M := M) α :=
    tsupport_chartPushedRaw_subset_chartTargetEuclid (I := I) (M := M) hηv_support
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
    (d := Module.finrank ℝ E)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    hCP_smooth hCP_compact hCP_tsupp (by norm_num : (1 : ℝ≥0∞) ≤ 2) m

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma memWkp_partialDerivOnEuclid_etaTimesV
    (g : SmoothRiemannianMetric I M) (α : M) (m : ℕ) (v : SmoothScalar g)
    (i : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) m 2
      (partialDerivOnEuclid (I := I) (M := M) α i
        (etaTimesV (I := I) (M := M) α v.toFun))
      (chartTargetEuclid (I := I) (M := M) α) := by
  have hηv_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (etaTimesV (I := I) (M := M) α v.toFun) :=
    etaTimesV_smooth (I := I) (M := M) α v.smooth
  have hηv_support : tsupport (etaTimesV (I := I) (M := M) α v.toFun) ⊆
      (chartAt H α).source :=
    tsupport_etaTimesV_subset (I := I) (M := M) α v.toFun
  have h_chartPushed_succ := memWkp_chartPushedRaw_etaTimesV_succ
    (I := I) (M := M) g α m v
  have h_chosen_mem :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) m 2
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 i
          (chartPushedRaw (I := I) (M := M) α
            (etaTimesV (I := I) (M := M) α v.toFun))
          (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.chosenWeakPartial_mem
      h_chartPushed_succ i
  have h_ae := partialDerivOnEuclid_ae_eq_chosenWeakPartial
    (I := I) (M := M) (α := α) (i := i) hηv_smooth hηv_support
    (p := (2 : ℝ≥0∞)) (by norm_num)
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
    (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (chartTargetEuclid_isOpen (I := I) (M := M) α) h_ae).mpr h_chosen_mem

private lemma wkpNorm_chartPushedRaw_etaTimesV_le_succ
    (g : SmoothRiemannianMetric I M) (α : M) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : SmoothScalar g,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) (m + 1) 2
        (chartPushedRaw (I := I) (M := M) α
          (etaTimesV (I := I) (M := M) α v.toFun))
        (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal C * wkpNormChart (I := I) (M := M) (m + 1) 2
        (fun x : M => v.toFun x) := by
  classical
  obtain ⟨C, hC_pos, hC_bound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.wkpNorm_chartPushedRaw_strictCutoff_mul_le
      (I := I) (M := M) g α (m + 1) (p := 2) (by norm_num) (by norm_num)
  refine ⟨C, hC_pos, ?_⟩
  intro v
  have h_v_MemWkpChart : MemWkpChart (I := I) (M := M) (m + 1) 2 v.toFun :=
    memWkpChart_of_contMDiff_k (I := I) (M := M) (by norm_num) (m + 1) v.smooth
  have h_funext : etaTimesV (I := I) (M := M) α v.toFun =
      fun x : M => chartStrictCutoff (I := I) (M := M) α x * v.toFun x := by
    funext x; rfl
  rw [h_funext]
  exact hC_bound h_v_MemWkpChart

private lemma wkpNorm_chartPushedRaw_etaTimesV_le_self
    (g : SmoothRiemannianMetric I M) (α : M) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : SmoothScalar g,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) m 2
        (chartPushedRaw (I := I) (M := M) α
          (etaTimesV (I := I) (M := M) α v.toFun))
        (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal C * wkpNormChart (I := I) (M := M) m 2
        (fun x : M => v.toFun x) := by
  classical
  obtain ⟨C, hC_pos, hC_bound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.wkpNorm_chartPushedRaw_strictCutoff_mul_le
      (I := I) (M := M) g α m (p := 2) (by norm_num) (by norm_num)
  refine ⟨C, hC_pos, ?_⟩
  intro v
  have h_v_MemWkpChart : MemWkpChart (I := I) (M := M) m 2 v.toFun :=
    memWkpChart_of_contMDiff_k (I := I) (M := M) (by norm_num) m v.smooth
  have h_funext : etaTimesV (I := I) (M := M) α v.toFun =
      fun x : M => chartStrictCutoff (I := I) (M := M) α x * v.toFun x := by
    funext x; rfl
  rw [h_funext]
  exact hC_bound h_v_MemWkpChart

private lemma wkpNorm_partialDerivOnEuclid_etaTimesV_le_m
    (g : SmoothRiemannianMetric I M) (α : M) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : SmoothScalar g,
      ∀ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) m 2
          (partialDerivOnEuclid (I := I) (M := M) α i
            (etaTimesV (I := I) (M := M) α v.toFun))
          (chartTargetEuclid (I := I) (M := M) α) ≤
        ENNReal.ofReal C * wkpNormChart (I := I) (M := M) (m + 1) 2
          (fun x : M => v.toFun x) := by
  classical
  have h_per_i_partial : ∀ i : Fin (Module.finrank ℝ E), ∃ C_p : ℝ, 0 < C_p ∧
      ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ u → tsupport u ⊆ (chartAt H α).source →
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) m 2
          (partialDerivOnEuclid (I := I) (M := M) α i u)
          (chartTargetEuclid (I := I) (M := M) α) ≤
        ENNReal.ofReal C_p *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) (m + 1) 2
            (chartPushedRaw (I := I) (M := M) α u)
            (chartTargetEuclid (I := I) (M := M) α) := fun i =>
    wkpNorm_partialDerivOnEuclid_le_wkpNorm_chartPushedRaw_succ
      (I := I) (M := M) α i m (p := 2) (by norm_num)
  let Cp : Fin (Module.finrank ℝ E) → ℝ := fun i => (h_per_i_partial i).choose
  have hCp_pos : ∀ i, 0 < Cp i := fun i => (h_per_i_partial i).choose_spec.1
  have hCp_bound : ∀ i : Fin (Module.finrank ℝ E),
      ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ u → tsupport u ⊆ (chartAt H α).source →
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) m 2
          (partialDerivOnEuclid (I := I) (M := M) α i u)
          (chartTargetEuclid (I := I) (M := M) α) ≤
        ENNReal.ofReal (Cp i) *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) (m + 1) 2
            (chartPushedRaw (I := I) (M := M) α u)
            (chartTargetEuclid (I := I) (M := M) α) := fun i =>
    (h_per_i_partial i).choose_spec.2
  obtain ⟨C_strict, hC_strict_pos, hC_strict_bound⟩ :=
    wkpNorm_chartPushedRaw_etaTimesV_le_succ (I := I) (M := M) g α m
  have h_fin_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_nonempty : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, h_fin_pos⟩⟩
  set Cmax : ℝ := Finset.univ.sup' (Finset.univ_nonempty (α := Fin _)) Cp
  have hCmax_ge : ∀ i, Cp i ≤ Cmax := fun i => Finset.le_sup' Cp (Finset.mem_univ i)
  have hCmax_pos : 0 < Cmax :=
    lt_of_lt_of_le (hCp_pos h_nonempty.some) (hCmax_ge h_nonempty.some)
  set C_total : ℝ := Cmax * C_strict with hC_total_def
  have hC_total_pos : 0 < C_total := mul_pos hCmax_pos hC_strict_pos
  refine ⟨C_total, hC_total_pos, ?_⟩
  intro v i
  have hηv_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (etaTimesV (I := I) (M := M) α v.toFun) :=
    etaTimesV_smooth (I := I) (M := M) α v.smooth
  have hηv_support : tsupport (etaTimesV (I := I) (M := M) α v.toFun) ⊆
      (chartAt H α).source :=
    tsupport_etaTimesV_subset (I := I) (M := M) α v.toFun
  have h_partial_bound := hCp_bound i hηv_smooth hηv_support
  have h_strict_bound := hC_strict_bound v
  calc DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) m 2
        (partialDerivOnEuclid (I := I) (M := M) α i
          (etaTimesV (I := I) (M := M) α v.toFun))
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal (Cp i) *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) (m + 1) 2
            (chartPushedRaw (I := I) (M := M) α
              (etaTimesV (I := I) (M := M) α v.toFun))
            (chartTargetEuclid (I := I) (M := M) α) := h_partial_bound
    _ ≤ ENNReal.ofReal (Cp i) *
            (ENNReal.ofReal C_strict * wkpNormChart (I := I) (M := M) (m + 1) 2 v.toFun) :=
            mul_le_mul_of_nonneg_left h_strict_bound (zero_le)
    _ = ENNReal.ofReal (Cp i * C_strict) *
            wkpNormChart (I := I) (M := M) (m + 1) 2 v.toFun := by
            rw [← mul_assoc, ENNReal.ofReal_mul (hCp_pos i).le]
    _ ≤ ENNReal.ofReal C_total *
            wkpNormChart (I := I) (M := M) (m + 1) 2 v.toFun := by
            refine mul_le_mul_of_nonneg_right ?_ (zero_le)
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hC_total_def]
            exact mul_le_mul_of_nonneg_right (hCmax_ge i) hC_strict_pos.le

private lemma wkpNorm_chartPushedRaw_gradInnerPiece_le
    (g : SmoothRiemannianMetric I M) (α : M) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : SmoothScalar g,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) m 2
        (chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun))
        (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal C * wkpNormChart (I := I) (M := M) (m + 1) 2
        (fun x : M => v.toFun x) := by
  classical
  have h_per_i : ∀ i : Fin (Module.finrank ℝ E), ∃ C_i : ℝ, 0 ≤ C_i ∧
      ∀ l ≤ m, ∀ x : EuclN,
        ‖iteratedFDeriv ℝ l (Λgrad (I := I) (M := M) g α i) x‖ ≤ C_i := by
    intro i
    exact DifferentialGeometry.Analysis.Sobolev.Chart.smoothExtensionScalar_iteratedFDeriv_bound
      (I := I) (M := M) α
      (gradInnerCoefI_M_smooth (I := I) (M := M) g α i)
      (tsupport_gradInnerCoefI_M_subset (I := I) (M := M) g α i) m
  choose CΛ hCΛ_nn hCΛ_bound using h_per_i
  obtain ⟨C, hC_pos, hC⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_smoothCoefficient_differentialOperator_le
      (d := Module.finrank ℝ E) (p := 2) (by norm_num) (by norm_num)
      (chartTargetEuclid_isOpen (I := I) (M := M) α) m 1
      (L := fun u x => ∑ i : Fin (Module.finrank ℝ E),
        Λgrad (I := I) (M := M) g α i x *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
            (d := Module.finrank ℝ E) 2 1 (fun _ : Fin 1 => i) u
            (chartTargetEuclid (I := I) (M := M) α) x)
      (fun _ : Fin (Module.finrank ℝ E) => 1) (fun _ => by omega)
      (fun i : Fin (Module.finrank ℝ E) => Λgrad (I := I) (M := M) g α i)
      (fun i => Λgrad_contDiff (I := I) (M := M) g α i)
      (A := CΛ) (fun i => hCΛ_nn i) (fun i l hl x _ => hCΛ_bound i l hl x)
      (fun i : Fin (Module.finrank ℝ E) => fun _ : Fin 1 => i)
      (fun _ _ _ => rfl)
  obtain ⟨C_strict, hC_strict_pos, hC_strict_bound⟩ :=
    wkpNorm_chartPushedRaw_etaTimesV_le_succ (I := I) (M := M) g α m
  refine ⟨(2 * C + 1) * C_strict, by positivity, ?_⟩
  intro v
  set U : EuclN → ℝ := chartPushedRaw (I := I) (M := M) α
    (etaTimesV (I := I) (M := M) α v.toFun) with hU_def
  have hU_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (m + 1) 2 U
      (chartTargetEuclid (I := I) (M := M) α) :=
    memWkp_chartPushedRaw_etaTimesV_succ (I := I) (M := M) g α m v
  obtain ⟨hS_mem, hS_bound⟩ := hC U hU_mem
  have hpartial_ae : ∀ i : Fin (Module.finrank ℝ E),
      partialDerivOnEuclid (I := I) (M := M) α i
        (etaTimesV (I := I) (M := M) α v.toFun) =ᵐ[
          volume.restrict (chartTargetEuclid (I := I) (M := M) α)]
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i U
          (chartTargetEuclid (I := I) (M := M) α) := by
    intro i
    exact partialDerivOnEuclid_ae_eq_chosenWeakPartial (I := I) (M := M) i
      (etaTimesV_smooth (I := I) (M := M) α v.smooth)
      (tsupport_etaTimesV_subset (I := I) (M := M) α v.toFun) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hsum_ae : (fun y : EuclN =>
        ∑ i : Fin (Module.finrank ℝ E),
          Λgrad (I := I) (M := M) g α i y *
            partialDerivOnEuclid (I := I) (M := M) α i
              (etaTimesV (I := I) (M := M) α v.toFun) y) =ᵐ[
        volume.restrict (chartTargetEuclid (I := I) (M := M) α)]
      (fun y : EuclN =>
        ∑ i : Fin (Module.finrank ℝ E),
          Λgrad (I := I) (M := M) g α i y *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i U
              (chartTargetEuclid (I := I) (M := M) α) y) := by
    filter_upwards [Filter.eventually_all.2 hpartial_ae] with y hy
    exact Finset.sum_congr rfl (fun i _ => by rw [hy i])
  have h_eq : chartPushedRaw (I := I) (M := M) α
        (gradInnerPiece (I := I) (M := M) g α v.toFun) =ᵐ[
        volume.restrict (chartTargetEuclid (I := I) (M := M) α)]
      (fun y : EuclN => (2 : ℝ) *
        ∑ i : Fin (Module.finrank ℝ E),
          Λgrad (I := I) (M := M) g α i y *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i U
              (chartTargetEuclid (I := I) (M := M) α) y) := by
    have hpoint : chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun) =ᵐ[
          volume.restrict (chartTargetEuclid (I := I) (M := M) α)]
        (fun y : EuclN => (2 : ℝ) *
          ∑ i : Fin (Module.finrank ℝ E),
            Λgrad (I := I) (M := M) g α i y *
              partialDerivOnEuclid (I := I) (M := M) α i
                (etaTimesV (I := I) (M := M) α v.toFun) y) := by
      refine (MeasureTheory.ae_restrict_iff'
        (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet).mpr ?_
      exact Filter.Eventually.of_forall (fun y hy =>
        chartPushedRaw_gradInnerPiece_eq_sum (I := I) (M := M) g α v hy)
    filter_upwards [hpoint, hsum_ae] with y h1 h2
    rw [h1, h2]
  have h_norm : DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) m 2
      (chartPushedRaw (I := I) (M := M) α
        (gradInnerPiece (I := I) (M := M) g α v.toFun))
      (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal (2 * C + 1) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) (m + 1) 2 U
          (chartTargetEuclid (I := I) (M := M) α) := by
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
      (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (chartTargetEuclid_isOpen (I := I) (M := M) α) h_eq]
    change DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) m 2
      (fun x : EuclN => (2 : ℝ) *
        ∑ i : Fin (Module.finrank ℝ E),
          Λgrad (I := I) (M := M) g α i x *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
              (d := Module.finrank ℝ E) 2 1 (fun _ : Fin 1 => i) U
              (chartTargetEuclid (I := I) (M := M) α) x)
      (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal (2 * C + 1) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) (m + 1) 2 U
          (chartTargetEuclid (I := I) (M := M) α)
    have hmul := DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_const_smul
      (d := Module.finrank ℝ E) (k := m) (p := 2) (by norm_num)
      (chartTargetEuclid_isOpen (I := I) (M := M) α) hS_mem 2
    rw [hmul]
    have hnorm_two : ‖(2 : ℝ)‖ₑ = ENNReal.ofReal 2 :=
      Real.enorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    rw [hnorm_two]
    calc
      ENNReal.ofReal 2 *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) m 2
            (fun x => ∑ i : Fin (Module.finrank ℝ E),
              Λgrad (I := I) (M := M) g α i x *
                DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i U
                  (chartTargetEuclid (I := I) (M := M) α) x)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal 2 *
              (ENNReal.ofReal C *
                DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
                  (d := Module.finrank ℝ E) (m + 1) 2 U
                  (chartTargetEuclid (I := I) (M := M) α)) :=
            mul_le_mul_of_nonneg_left hS_bound bot_le
      _ = ENNReal.ofReal (2 * C) *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) (m + 1) 2 U
              (chartTargetEuclid (I := I) (M := M) α) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ ENNReal.ofReal (2 * C + 1) *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) (m + 1) 2 U
              (chartTargetEuclid (I := I) (M := M) α) := by
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            exact ENNReal.ofReal_le_ofReal (by linarith)
  calc
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) m 2
        (chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun))
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal (2 * C + 1) *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) (m + 1) 2 U
            (chartTargetEuclid (I := I) (M := M) α) := h_norm
    _ ≤ ENNReal.ofReal (2 * C + 1) *
          (ENNReal.ofReal C_strict * wkpNormChart (I := I) (M := M) (m + 1) 2 v.toFun) :=
        mul_le_mul_of_nonneg_left (hC_strict_bound v) bot_le
    _ = ENNReal.ofReal ((2 * C + 1) * C_strict) *
          wkpNormChart (I := I) (M := M) (m + 1) 2 v.toFun := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma wkpNormChart_le_of_le
    (j k : ℕ) (hjk : j ≤ k)
    (p : ℝ≥0∞) (u : M → ℝ) :
    wkpNormChart (I := I) (M := M) j p u ≤
      wkpNormChart (I := I) (M := M) k p u := by
  classical
  unfold wkpNormChart
  refine ENNReal.tsum_le_tsum (fun α => ?_)
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_mono_order
    (d := Module.finrank ℝ E) (k := j) (k' := k) hjk (p := p)
    (u := chartPushed (I := I) (M := M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u)
    (Ω := chartTargetEuclid (I := I) (M := M) α)

private lemma wkpNorm_chartPushedRaw_lapPiece_le
    (g : SmoothRiemannianMetric I M) (α : M) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : SmoothScalar g,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) m 2
        (chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun))
        (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal C * wkpNormChart (I := I) (M := M) (m + 1) 2
        (fun x : M => v.toFun x) := by
  classical
  obtain ⟨b, hb_smooth, _, hb_one_on_tsupp, hb_support⟩ :=
    exists_chart_cutoff_M (I := I) (M := M) α
  set bΔρα : M → ℝ := fun x : M =>
    b x * (laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x with hbΔρα_def
  have hbΔρα_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ bΔρα :=
    hb_smooth.mul (laplacianOfChartPOU (I := I) (M := M) g α).contMDiff
  have hbΔρα_support : tsupport bΔρα ⊆ (chartAt H α).source := by
    have h_eq : bΔρα = (fun x : M => b x •
      (laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x) := by
      funext x; rfl
    rw [h_eq]
    exact (tsupport_smul_subset_left (f := b)
      (g := ((laplacianOfChartPOU (I := I) (M := M) g α : C^∞⟮I, M; ℝ⟯) : M → ℝ))).trans
      hb_support
  obtain ⟨CΛ, hCΛ_nn, hCΛ_bound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.smoothExtensionScalar_iteratedFDeriv_bound
      (I := I) (M := M) α hbΔρα_smooth hbΔρα_support m
  set Λ : EuclN → ℝ := smoothExtensionScalar (I := I) (M := M) α bΔρα with hΛ_def
  have hΛ_smooth : ContDiff ℝ (⊤ : ℕ∞) Λ :=
    contDiff_smoothExtensionScalar (I := I) (M := M) α hbΔρα_smooth hbΔρα_support
  obtain ⟨C, hC_pos, hC⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_smoothCoefficient_differentialOperator_le
      (d := Module.finrank ℝ E) (p := 2) (by norm_num) (by norm_num)
      (chartTargetEuclid_isOpen (I := I) (M := M) α) m 1
      (L := fun u x => ∑ _ : Unit,
        Λ x * DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
          (d := Module.finrank ℝ E) 2 0 (fun i : Fin 0 => i.elim0) u
          (chartTargetEuclid (I := I) (M := M) α) x)
      (fun _ : Unit => 0) (fun _ => Nat.zero_le 1)
      (fun _ : Unit => Λ) (fun _ => hΛ_smooth)
      (A := fun _ => CΛ) (fun _ => hCΛ_nn)
      (fun _ l hl x _ => hCΛ_bound l hl x)
      (fun _ : Unit => fun i : Fin 0 => i.elim0)
      (fun _ _ _ => rfl)
  obtain ⟨C_strict, hC_strict_pos, hC_strict_bound⟩ :=
    wkpNorm_chartPushedRaw_etaTimesV_le_succ (I := I) (M := M) g α m
  refine ⟨C * C_strict, mul_pos hC_pos hC_strict_pos, ?_⟩
  intro v
  set U : EuclN → ℝ := chartPushedRaw (I := I) (M := M) α
    (etaTimesV (I := I) (M := M) α v.toFun) with hU_def
  have hU_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (m + 1) 2 U
      (chartTargetEuclid (I := I) (M := M) α) :=
    memWkp_chartPushedRaw_etaTimesV_succ (I := I) (M := M) g α m v
  obtain ⟨hS_mem, hS_bound⟩ := hC U hU_mem
  have h_factor : chartPushedRaw (I := I) (M := M) α
        (lapPiece (I := I) (M := M) g α v.toFun) =ᵐ[
        volume.restrict (chartTargetEuclid (I := I) (M := M) α)]
      (fun y : EuclN => Λ y * U y) := by
    refine (MeasureTheory.ae_restrict_iff'
      (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet).mpr ?_
    exact Filter.Eventually.of_forall (fun y hy =>
      chartPushedRaw_lapPiece_factor (I := I) (M := M) g α v.toFun
        hb_one_on_tsupp hy)
  have h_norm : DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) m 2
      (chartPushedRaw (I := I) (M := M) α
        (lapPiece (I := I) (M := M) g α v.toFun))
      (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal C *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) (m + 1) 2 U
          (chartTargetEuclid (I := I) (M := M) α) := by
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
      (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (chartTargetEuclid_isOpen (I := I) (M := M) α) h_factor]
    simpa using hS_bound
  calc
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) m 2
        (chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun))
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal C *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) (m + 1) 2 U
            (chartTargetEuclid (I := I) (M := M) α) := h_norm
    _ ≤ ENNReal.ofReal C *
          (ENNReal.ofReal C_strict * wkpNormChart (I := I) (M := M) (m + 1) 2 v.toFun) :=
        mul_le_mul_of_nonneg_left (hC_strict_bound v) bot_le
    _ = ENNReal.ofReal (C * C_strict) *
          wkpNormChart (I := I) (M := M) (m + 1) 2 v.toFun := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC_pos.le]

theorem wkpNorm_smoothFChartResidual_le_wkpNormChart_wkpM
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (α : M) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : SmoothScalar g,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) m 2
        (smoothFChartResidual
          (I := I) (M := M) g α v)
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal C * wkpNormChart (I := I) (M := M) (m + 1) 2 v.toFun := by
  classical
  obtain ⟨C_grad, hC_grad_pos, hC_grad_bound⟩ :=
    wkpNorm_chartPushedRaw_gradInnerPiece_le (I := I) (M := M) g α m
  obtain ⟨C_lap, hC_lap_pos, hC_lap_bound⟩ :=
    wkpNorm_chartPushedRaw_lapPiece_le (I := I) (M := M) g α m
  refine ⟨C_grad + C_lap, by linarith, ?_⟩
  intro v
  have h_ae := smoothFChartResidual_ae_eq_chartPushedRaw_smoothRep
    (I := I) (M := M) g α v
  rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
        (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (chartTargetEuclid_isOpen (I := I) (M := M) α) h_ae]
  have h_ptwise : chartPushedRaw (I := I) (M := M) α
        (DiffChartBilinearH1ComplResidualMemW1p.fHLeibnizResidualSmoothRep (I := I) (M := M) g α v) =
      fun y => -chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun) y -
        chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun) y := by
    funext y
    exact chartPushedRaw_smoothRep_eq (I := I) (M := M) g α v y
  rw [h_ptwise]
  have hP_grad : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) m 2
      (chartPushedRaw (I := I) (M := M) α
        (gradInnerPiece (I := I) (M := M) g α v.toFun))
      (chartTargetEuclid (I := I) (M := M) α) := by
    have h_smooth := gradInnerPiece_smooth (I := I) (M := M) g α v
    have h_support := tsupport_gradInnerPiece_subset_source
      (I := I) (M := M) g α v.toFun
    have hCP_smooth : ContDiff ℝ ∞
        (chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun)) :=
      chartPushedRaw_contDiff (I := I) (M := M) h_smooth h_support
    have hCP_compact : HasCompactSupport
        (chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun)) :=
      DiffChartBilinearH1ComplResidualMemW1p.hasCompactSupport_chartPushedRaw_of_tsupport_subset_source (I := I) (M := M) h_support
    have hCP_tsupp : tsupport (chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun)) ⊆
        chartTargetEuclid (I := I) (M := M) α :=
      tsupport_chartPushedRaw_subset_chartTargetEuclid (I := I) (M := M) h_support
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
      (d := Module.finrank ℝ E)
      (chartTargetEuclid_isOpen (I := I) (M := M) α)
      hCP_smooth hCP_compact hCP_tsupp (by norm_num : (1 : ℝ≥0∞) ≤ 2) m
  have hP_lap : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) m 2
      (chartPushedRaw (I := I) (M := M) α
        (lapPiece (I := I) (M := M) g α v.toFun))
      (chartTargetEuclid (I := I) (M := M) α) := by
    have h_smooth := lapPiece_smooth (I := I) (M := M) g α v
    have h_support := tsupport_lapPiece_subset_source
      (I := I) (M := M) g α v.toFun
    have hCP_smooth : ContDiff ℝ ∞
        (chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun)) :=
      chartPushedRaw_contDiff (I := I) (M := M) h_smooth h_support
    have hCP_compact : HasCompactSupport
        (chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun)) :=
      DiffChartBilinearH1ComplResidualMemW1p.hasCompactSupport_chartPushedRaw_of_tsupport_subset_source (I := I) (M := M) h_support
    have hCP_tsupp : tsupport (chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun)) ⊆
        chartTargetEuclid (I := I) (M := M) α :=
      tsupport_chartPushedRaw_subset_chartTargetEuclid (I := I) (M := M) h_support
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
      (d := Module.finrank ℝ E)
      (chartTargetEuclid_isOpen (I := I) (M := M) α)
      hCP_smooth hCP_compact hCP_tsupp (by norm_num : (1 : ℝ≥0∞) ≤ 2) m
  have h_rewrite : (fun y : EuclN => -chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun) y -
        chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun) y) =
      (fun y => (-1 : ℝ) * chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun) y +
        ((-1 : ℝ) * chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun) y)) := by
    funext y; ring
  rw [h_rewrite]
  have hP_negA : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) m 2
      (fun y => (-1 : ℝ) * chartPushedRaw (I := I) (M := M) α
        (gradInnerPiece (I := I) (M := M) g α v.toFun) y)
      (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.const_smul
      (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (chartTargetEuclid_isOpen (I := I) (M := M) α) hP_grad (-1 : ℝ)
  have hP_negB : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) m 2
      (fun y => (-1 : ℝ) * chartPushedRaw (I := I) (M := M) α
        (lapPiece (I := I) (M := M) g α v.toFun) y)
      (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.const_smul
      (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (chartTargetEuclid_isOpen (I := I) (M := M) α) hP_lap (-1 : ℝ)
  have h_triangle :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_add_le
      (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (chartTargetEuclid_isOpen (I := I) (M := M) α) hP_negA hP_negB
  refine le_trans h_triangle ?_
  have h_neg_norm_grad :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) m 2
        (fun y => (-1 : ℝ) * chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun) y)
        (chartTargetEuclid (I := I) (M := M) α) =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) m 2
        (chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun))
        (chartTargetEuclid (I := I) (M := M) α) := by
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_const_smul
        (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (chartTargetEuclid_isOpen (I := I) (M := M) α) hP_grad (-1 : ℝ)]
    have : ‖(-1 : ℝ)‖ₑ = 1 := by
      rw [Real.enorm_eq_ofReal_abs]
      simp
    rw [this, one_mul]
  have h_neg_norm_lap :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) m 2
        (fun y => (-1 : ℝ) * chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun) y)
        (chartTargetEuclid (I := I) (M := M) α) =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) m 2
        (chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun))
        (chartTargetEuclid (I := I) (M := M) α) := by
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_const_smul
        (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (chartTargetEuclid_isOpen (I := I) (M := M) α) hP_lap (-1 : ℝ)]
    have : ‖(-1 : ℝ)‖ₑ = 1 := by
      rw [Real.enorm_eq_ofReal_abs]
      simp
    rw [this, one_mul]
  rw [h_neg_norm_grad, h_neg_norm_lap]
  calc DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) m 2
        (chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun))
        (chartTargetEuclid (I := I) (M := M) α) +
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) m 2
        (chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun))
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal C_grad * wkpNormChart (I := I) (M := M) (m + 1) 2 v.toFun +
        ENNReal.ofReal C_lap * wkpNormChart (I := I) (M := M) (m + 1) 2 v.toFun := by
            exact add_le_add (hC_grad_bound v) (hC_lap_bound v)
    _ = (ENNReal.ofReal C_grad + ENNReal.ofReal C_lap) *
        wkpNormChart (I := I) (M := M) (m + 1) 2 v.toFun := by
            rw [add_mul]
    _ = ENNReal.ofReal (C_grad + C_lap) *
        wkpNormChart (I := I) (M := M) (m + 1) 2 v.toFun := by
            rw [ENNReal.ofReal_add hC_grad_pos.le hC_lap_pos.le]

omit [NeZero (Module.finrank ℝ E)] in
lemma smoothFChartResidual_memWkp_m
    (g : SmoothRiemannianMetric I M) (α : M) (m : ℕ) (v : SmoothScalar g) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) m 2
      (smoothFChartResidual (I := I) (M := M) g α v)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_ae := smoothFChartResidual_ae_eq_chartPushedRaw_smoothRep
    (I := I) (M := M) g α v
  have h_ptwise : chartPushedRaw (I := I) (M := M) α
        (DiffChartBilinearH1ComplResidualMemW1p.fHLeibnizResidualSmoothRep (I := I) (M := M) g α v) =
      fun y => -chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun) y -
        chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun) y := by
    funext y
    exact chartPushedRaw_smoothRep_eq (I := I) (M := M) g α v y
  have hP_grad : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) m 2
      (chartPushedRaw (I := I) (M := M) α
        (gradInnerPiece (I := I) (M := M) g α v.toFun))
      (chartTargetEuclid (I := I) (M := M) α) := by
    have h_smooth := gradInnerPiece_smooth (I := I) (M := M) g α v
    have h_support := tsupport_gradInnerPiece_subset_source
      (I := I) (M := M) g α v.toFun
    have hCP_smooth : ContDiff ℝ ∞
        (chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun)) :=
      chartPushedRaw_contDiff (I := I) (M := M) h_smooth h_support
    have hCP_compact : HasCompactSupport
        (chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun)) :=
      DiffChartBilinearH1ComplResidualMemW1p.hasCompactSupport_chartPushedRaw_of_tsupport_subset_source (I := I) (M := M) h_support
    have hCP_tsupp : tsupport (chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun)) ⊆
        chartTargetEuclid (I := I) (M := M) α :=
      tsupport_chartPushedRaw_subset_chartTargetEuclid (I := I) (M := M) h_support
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
      (d := Module.finrank ℝ E)
      (chartTargetEuclid_isOpen (I := I) (M := M) α)
      hCP_smooth hCP_compact hCP_tsupp (by norm_num : (1 : ℝ≥0∞) ≤ 2) m
  have hP_lap : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) m 2
      (chartPushedRaw (I := I) (M := M) α
        (lapPiece (I := I) (M := M) g α v.toFun))
      (chartTargetEuclid (I := I) (M := M) α) := by
    have h_smooth := lapPiece_smooth (I := I) (M := M) g α v
    have h_support := tsupport_lapPiece_subset_source
      (I := I) (M := M) g α v.toFun
    have hCP_smooth : ContDiff ℝ ∞
        (chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun)) :=
      chartPushedRaw_contDiff (I := I) (M := M) h_smooth h_support
    have hCP_compact : HasCompactSupport
        (chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun)) :=
      DiffChartBilinearH1ComplResidualMemW1p.hasCompactSupport_chartPushedRaw_of_tsupport_subset_source (I := I) (M := M) h_support
    have hCP_tsupp : tsupport (chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun)) ⊆
        chartTargetEuclid (I := I) (M := M) α :=
      tsupport_chartPushedRaw_subset_chartTargetEuclid (I := I) (M := M) h_support
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
      (d := Module.finrank ℝ E)
      (chartTargetEuclid_isOpen (I := I) (M := M) α)
      hCP_smooth hCP_compact hCP_tsupp (by norm_num : (1 : ℝ≥0∞) ≤ 2) m
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hp_one : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hP_negA : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) m 2
      (fun y => (-1 : ℝ) * chartPushedRaw (I := I) (M := M) α
        (gradInnerPiece (I := I) (M := M) g α v.toFun) y)
      (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.const_smul
      (d := Module.finrank ℝ E) hp_one hΩ_open hP_grad (-1 : ℝ)
  have hP_negB : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) m 2
      (fun y => (-1 : ℝ) * chartPushedRaw (I := I) (M := M) α
        (lapPiece (I := I) (M := M) g α v.toFun) y)
      (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.const_smul
      (d := Module.finrank ℝ E) hp_one hΩ_open hP_lap (-1 : ℝ)
  have hP_sum : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) m 2
      (fun y => (-1 : ℝ) * chartPushedRaw (I := I) (M := M) α
        (gradInnerPiece (I := I) (M := M) g α v.toFun) y +
        (-1 : ℝ) * chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun) y)
      (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.add hp_one hΩ_open
      hP_negA hP_negB
  have h_eq_sum :
      (fun y : EuclN => (-1 : ℝ) * chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun) y +
        (-1 : ℝ) * chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun) y) =
      chartPushedRaw (I := I) (M := M) α
        (DiffChartBilinearH1ComplResidualMemW1p.fHLeibnizResidualSmoothRep (I := I) (M := M) g α v) := by
    funext y
    rw [h_ptwise]
    ring
  rw [h_eq_sum] at hP_sum
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
    hp_one hΩ_open h_ae.symm).mp hP_sum

omit [NeZero (Module.finrank ℝ E)] in
theorem memWkp_fChartResidual_of_wkpNorm_cauchy_identification_wkpM
    (g : SmoothRiemannianMetric I M) (α : M) (m : ℕ)
    (u_h : H1Compl (I := I) (M := M) g)
    (v : ℕ → SmoothScalar g)
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ a b, N ≤ a → N ≤ b →
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) m 2
        (fun y => smoothFChartResidual (I := I) (M := M) g α (v a) y -
          smoothFChartResidual (I := I) (M := M) g α (v b) y)
        (chartTargetEuclid (I := I) (M := M) α) ≤ ENNReal.ofReal ε)
    (h_identification : ∀ F_lim : EuclN → ℝ,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) m 2 F_lim
        (chartTargetEuclid (I := I) (M := M) α) →
      Tendsto (fun n =>
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) m 2
          (fun y => smoothFChartResidual (I := I) (M := M) g α (v n) y - F_lim y)
          (chartTargetEuclid (I := I) (M := M) α))
        atTop (𝓝 0) →
      F_lim =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
        DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fChartResidual
          (I := I) (M := M) g α u_h) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) m 2
      (DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fChartResidual
        (I := I) (M := M) g α u_h)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_smooth_Wmp : ∀ n,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) m 2
        (smoothFChartResidual (I := I) (M := M) g α (v n))
        (chartTargetEuclid (I := I) (M := M) α) := fun n =>
    smoothFChartResidual_memWkp_m (I := I) (M := M) g α m (v n)
  obtain ⟨F_lim, hF_lim_memWkp, hF_lim_tendsto⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.exists_limit_of_wkpNorm_cauchy
      (hΩ_open := chartTargetEuclid_isOpen (I := I) (M := M) α)
      (k := m) (p := 2) (hp_one := by norm_num)
      (u := fun n => smoothFChartResidual (I := I) (M := M) g α (v n))
      h_smooth_Wmp h_cauchy
  have hF_lim_aeEq := h_identification F_lim hF_lim_memWkp hF_lim_tendsto
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    hF_lim_aeEq).mp hF_lim_memWkp

omit [NeZero (Module.finrank ℝ E)] in
theorem base_f_chart_memWkp_m_of_hypotheses
    (g : SmoothRiemannianMetric I M) (α : M) (m : ℕ)
    (u_h : H1Compl (I := I) (M := M) g)
    (F_base f_piece1 : EuclN → ℝ)
    (h_piece1_memWkp :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) m 2 f_piece1
        (chartTargetEuclid (I := I) (M := M) α))
    (h_decomp_ae : F_base =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      fun y => f_piece1 y +
        DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fChartResidual
          (I := I) (M := M) g α u_h y)
    (v : ℕ → SmoothScalar g)
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ a b, N ≤ a → N ≤ b →
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) m 2
        (fun y => smoothFChartResidual (I := I) (M := M) g α (v a) y -
          smoothFChartResidual (I := I) (M := M) g α (v b) y)
        (chartTargetEuclid (I := I) (M := M) α) ≤ ENNReal.ofReal ε)
    (h_identification : ∀ F_lim : EuclN → ℝ,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) m 2 F_lim
        (chartTargetEuclid (I := I) (M := M) α) →
      Tendsto (fun n =>
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) m 2
          (fun y => smoothFChartResidual (I := I) (M := M) g α (v n) y - F_lim y)
          (chartTargetEuclid (I := I) (M := M) α))
        atTop (𝓝 0) →
      F_lim =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
        DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fChartResidual
          (I := I) (M := M) g α u_h) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) m 2 F_base
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_residual_memWkp :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) m 2
        (DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fChartResidual
          (I := I) (M := M) g α u_h)
        (chartTargetEuclid (I := I) (M := M) α) :=
    memWkp_fChartResidual_of_wkpNorm_cauchy_identification_wkpM
      (I := I) (M := M) g α m u_h v h_cauchy h_identification
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hp_one : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have h_sum_memWkp :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) m 2
        (fun y => f_piece1 y +
          DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl.fChartResidual
            (I := I) (M := M) g α u_h y)
        (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.add hp_one hΩ_open
      h_piece1_memWkp h_residual_memWkp
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
    hp_one hΩ_open h_decomp_ae.symm).mp h_sum_memWkp

end IteratedBaseFChartRegularity
end Laplacian
end Analysis
end DifferentialGeometry

end
