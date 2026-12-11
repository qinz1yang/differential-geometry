module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothApproxSeq.IdentificationSecondOrder

@[expose] public section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.BaseFChart




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity
open DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothFChartResidual
open DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothApproxSeq
open DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothApproxSeq

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
lemma smoothFChartResidual_memWkp_two_two
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (smoothFChartResidual (I := I) (M := M) g α v)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_ae := smoothFChartResidual_ae_eq_chartPushedRaw_smoothRep
    (I := I) (M := M) g α v
  have h_ptwise : Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep (I := I) (M := M) g α v) =
      fun y => -Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun) y -
        Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun) y := by
    funext y
    exact chartPushedRaw_smoothRep_eq (I := I) (M := M) g α v y
  have hP_grad : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (gradInnerPiece (I := I) (M := M) g α v.toFun))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    have h_smooth := gradInnerPiece_smooth (I := I) (M := M) g α v
    have h_support := tsupport_gradInnerPiece_subset_source
      (I := I) (M := M) g α v.toFun
    have hCP_smooth : ContDiff ℝ ∞
        (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun)) :=
      chartPushedRaw_contDiff (I := I) (M := M) h_smooth h_support
    have hCP_compact : HasCompactSupport
        (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun)) :=
      DiffChart.ResidualRegularity.hasCompactSupport_chartPushedRaw_of_tsupport_subset_source (I := I) (M := M) h_support
    have hCP_tsupp : tsupport (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun)) ⊆
        Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α :=
      tsupport_chartPushedRaw_subset_chartTargetEuclid (I := I) (M := M) h_support
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
      (d := Module.finrank ℝ E)
      (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α)
      hCP_smooth hCP_compact hCP_tsupp (by norm_num : (1 : ℝ≥0∞) ≤ 2) 2
  have hP_lap : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (lapPiece (I := I) (M := M) g α v.toFun))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    have h_smooth := lapPiece_smooth (I := I) (M := M) g α v
    have h_support := tsupport_lapPiece_subset_source
      (I := I) (M := M) g α v.toFun
    have hCP_smooth : ContDiff ℝ ∞
        (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun)) :=
      chartPushedRaw_contDiff (I := I) (M := M) h_smooth h_support
    have hCP_compact : HasCompactSupport
        (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun)) :=
      DiffChart.ResidualRegularity.hasCompactSupport_chartPushedRaw_of_tsupport_subset_source (I := I) (M := M) h_support
    have hCP_tsupp : tsupport (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun)) ⊆
        Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α :=
      tsupport_chartPushedRaw_subset_chartTargetEuclid (I := I) (M := M) h_support
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
      (d := Module.finrank ℝ E)
      (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α)
      hCP_smooth hCP_compact hCP_tsupp (by norm_num : (1 : ℝ≥0∞) ≤ 2) 2
  have hΩ_open : IsOpen (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  have hp_one : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hP_negA : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (fun y => (-1 : ℝ) * Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (gradInnerPiece (I := I) (M := M) g α v.toFun) y)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.const_smul
      (d := Module.finrank ℝ E) hp_one hΩ_open hP_grad (-1 : ℝ)
  have hP_negB : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (fun y => (-1 : ℝ) * Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (lapPiece (I := I) (M := M) g α v.toFun) y)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.const_smul
      (d := Module.finrank ℝ E) hp_one hΩ_open hP_lap (-1 : ℝ)
  have hP_sum : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (fun y => (-1 : ℝ) * Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (gradInnerPiece (I := I) (M := M) g α v.toFun) y +
        (-1 : ℝ) * Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun) y)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.add hp_one hΩ_open
      hP_negA hP_negB
  have h_eq_sum :
      (fun y : EuclN => (-1 : ℝ) * Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (gradInnerPiece (I := I) (M := M) g α v.toFun) y +
        (-1 : ℝ) * Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (lapPiece (I := I) (M := M) g α v.toFun) y) =
      Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (DiffChart.ResidualRegularity.fHLeibnizResidualSmoothRep (I := I) (M := M) g α v) := by
    funext y
    rw [h_ptwise]
    ring
  rw [h_eq_sum] at hP_sum
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
    hp_one hΩ_open h_ae.symm).mp hP_sum

omit [NeZero (Module.finrank ℝ E)] in
theorem memWkp_fChartResidual_of_wkpNorm_cauchy_identification_w22
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (v : ℕ → SmoothScalar g)
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 2 2
        (fun y => smoothFChartResidual (I := I) (M := M) g α (v m) y -
          smoothFChartResidual (I := I) (M := M) g α (v n) y)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ≤ ENNReal.ofReal ε)
    (h_identification : ∀ F_lim : EuclN → ℝ,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2 F_lim
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) →
      Tendsto (fun n =>
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 2 2
          (fun y => smoothFChartResidual (I := I) (M := M) g α (v n) y - F_lim y)
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
        atTop (𝓝 0) →
      F_lim =ᵐ[(volume : Measure EuclN).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
        DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fChartResidual
          (I := I) (M := M) g α u_h) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.fChartResidual
        (I := I) (M := M) g α u_h)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_smooth_W2p : ∀ n,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2
        (smoothFChartResidual (I := I) (M := M) g α (v n))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    intro n
    exact smoothFChartResidual_memWkp_two_two (I := I) (M := M) g α (v n)
  obtain ⟨F_lim, hF_lim_memWkp, hF_lim_tendsto⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.exists_limit_of_wkpNorm_cauchy
      (hΩ_open := Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α)
      (k := 2) (p := 2) (hp_one := by norm_num)
      (u := fun n => smoothFChartResidual (I := I) (M := M) g α (v n))
      h_smooth_W2p h_cauchy
  have hF_lim_aeEq := h_identification F_lim hF_lim_memWkp hF_lim_tendsto
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α)
    hF_lim_aeEq).mp hF_lim_memWkp

theorem fChartResidual_memWkp_two_two
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (fChartResidual (I := I) (M := M) g α u_h)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
  memWkp_fChartResidual_of_wkpNorm_cauchy_identification_w22
    (I := I) (M := M) g α
    (smoothApproxSeqWkpThree (I := I) (M := M) g hu_h)
    (smoothApproxSeq_smoothFChartResidual_wkpNorm_cauchy_w22
      (I := I) (M := M) g α hu_h)
    (fun F_lim _ h_tendsto =>
      smoothApproxSeqWkpThree_smoothFChartResidual_limit_eq_fChartResidual_w22
        (I := I) (M := M) g α hu_h F_lim h_tendsto)

theorem base_f_chart_memWkp_two_two
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
        (laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h)).fChart
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_decomp := base_f_chart_ae_eq_piecePreimage_add_residual_chartPulled_on_vol
    (I := I) (M := M) g α hu_h
  have h_piece1_memWkp := fChartPiecePreimage_memWkp_two_two
    (I := I) (M := M) g α hu_h
  have h_residual_memWkp := fChartResidual_memWkp_two_two
    (I := I) (M := M) g α hu_h
  have hΩ_open : IsOpen (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  have hp_one : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have h_sum_memWkp :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2
        (fun y => fChartPiecePreimage (I := I) (M := M) g α hu_h y +
          fChartResidual (I := I) (M := M) g α u_h y)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.add hp_one hΩ_open
      h_piece1_memWkp h_residual_memWkp
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
    hp_one hΩ_open h_decomp.symm).mp h_sum_memWkp




end DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.BaseFChart

end
