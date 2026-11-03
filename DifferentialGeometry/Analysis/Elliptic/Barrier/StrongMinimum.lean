module

public import DifferentialGeometry.Analysis.Elliptic.DistributionalSupersolution
public import DifferentialGeometry.Analysis.Elliptic.MetricEllipticCoeff
public import DifferentialGeometry.External.DeGiorgi.StrongMinimum
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ENNReal Manifold NNReal Topology

namespace DifferentialGeometry.Analysis.Laplacian

open DifferentialGeometry.Analysis.Laplacian.DistributionalSupersolution
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]
  [SigmaCompactSpace M] [PreconnectedSpace M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem eq_zero_of_isLaplacianLE_of_nonneg_of_eq_zero
    (g : SmoothRiemannianMetric I M) (hd : 2 < Module.finrank ℝ E)
    {u : M → ℝ} (hu : Continuous u) (hnonneg : ∀ x, 0 ≤ u x)
    (hloc : ∀ α : M, ∃ r : ℝ, 0 < r ∧
      DeGiorgi.MemW1p 2 (Chart.chartPushedRaw (I := I) (M := M) α u)
        (Metric.ball (toEuclidean (E := E) (extChartAt I α α)) r))
    (hlap : IsLaplacianLEDistributionalOn (I := I) g u (fun _ => 0) Set.univ)
    (x₀ : M) (hzero : u x₀ = 0) : ∀ x, u x = 0 := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let Z : Set M := {y | u y = 0}
  have hZ_closed : IsClosed Z := by
    dsimp only [Z]
    exact isClosed_eq hu continuous_const
  have hZ_nonempty : Z.Nonempty := ⟨x₀, hzero⟩
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro alpha halpha
    have hualpha : u alpha = 0 := halpha
    obtain ⟨rW, hrW, huW⟩ := hloc alpha
    let c : EuclN :=
      toEuclidean (E := E) (extChartAt I alpha alpha)
    let uE : EuclN → ℝ :=
      Chart.chartPushedRaw (I := I) (M := M) alpha u
    have hc_target :
        c ∈ Chart.chartTargetEuclid (I := I) (M := M) alpha := by
      refine ⟨extChartAt I alpha alpha,
        (extChartAt I alpha).map_source
          (mem_extChartAt_source (I := I) alpha), ?_⟩
      rfl
    obtain ⟨delta, hdelta, hdelta_sub⟩ := Metric.mem_nhds_iff.mp
      ((Chart.chartTargetEuclid_isOpen (I := I) (M := M) alpha).mem_nhds hc_target)
    let R : ℝ := min rW (delta / 2)
    have hR : 0 < R := by
      dsimp only [R]
      exact lt_min hrW (half_pos hdelta)
    have hR_le_rW : R ≤ rW := by
      dsimp only [R]
      exact min_le_left _ _
    have hR_lt_delta : R < delta := by
      calc
        R ≤ delta / 2 := by
          dsimp only [R]
          exact min_le_right _ _
        _ < delta := half_lt_self hdelta
    have hclosure : closure (Metric.ball c R) ⊆
        Chart.chartTargetEuclid (I := I) (M := M) alpha :=
      Metric.closure_ball_subset_closedBall.trans
        ((Metric.closedBall_subset_ball hR_lt_delta).trans hdelta_sub)
    have hball_target : Metric.ball c R ⊆
        Chart.chartTargetEuclid (I := I) (M := M) alpha :=
      subset_closure.trans hclosure
    have huW' : DeGiorgi.MemW1p 2 uE (Metric.ball c rW) := by
      simpa only [uE, c] using huW
    have huW_R : DeGiorgi.MemW1p 2 uE (Metric.ball c R) :=
      ((DeGiorgi.MemW1p.someWitness huW').restrict Metric.isOpen_ball
        (_root_.Metric.ball_subset_ball hR_le_rW)).memW1p
    obtain ⟨A, s, hs, hA⟩ :=
      exists_normalizedEllipticCoeff_eq_smul_weightedInvGramOnEuclid
        (I := I) g alpha hR hclosure
    have hsuper : DeGiorgi.IsSupersolution A.1 uE := by
      exact isSupersolution_chartPushedRaw_of_isLaplacianLEDistributionalOn
        (I := I) (M := M) g alpha hclosure hlap hu huW_R A.1 hs hA
    have huE_cont : ContinuousOn uE (Metric.ball c R) := by
      have hcomp : ContinuousOn
          (fun y : EuclN ↦
            u ((extChartAt I alpha).symm
              ((toEuclidean (E := E)).symm y)))
          (Metric.ball c R) :=
        hu.comp_continuousOn'
          ((Chart.continuousOn_symm_toEuclideanSymm
            (I := I) (M := M) alpha).mono hball_target)
      refine ContinuousOn.congr hcomp ?_
      intro y hy
      change Chart.chartPushedRaw (I := I) (M := M) alpha u y = _
      exact Chart.chartPushedRaw_apply_of_mem
        (I := I) (M := M) alpha u (hball_target hy)
    have huE_nonneg : ∀ y ∈ Metric.ball c R, 0 ≤ uE y := by
      intro y hy
      dsimp only [uE]
      rw [Chart.chartPushedRaw_apply_of_mem
        (I := I) (M := M) alpha u (hball_target hy)]
      exact hnonneg _
    have hc_zero : uE c = 0 := by
      dsimp only [uE]
      rw [Chart.chartPushedRaw_apply_of_mem
        (I := I) (M := M) alpha u hc_target]
      simpa only [c, (toEuclidean (E := E)).symm_apply_apply,
        (extChartAt I alpha).left_inv
          (mem_extChartAt_source (I := I) alpha)] using hualpha
    have hd_real : 2 < (Module.finrank ℝ E : ℝ) := by
      exact_mod_cast hd
    have hR_fourth : 0 < R / 4 := div_pos hR (by norm_num)
    have huE_zero : Set.EqOn uE (fun _ ↦ 0) (Metric.ball c (R / 4)) :=
      DeGiorgi.IsSupersolution.eq_zero_on_quarter_ball
        (d := Module.finrank ℝ E) hd_real hR A
        huE_cont huE_nonneg hsuper (x₀ := c)
        (Metric.mem_ball_self hR_fourth) hc_zero
    have hball_model :
        (toEuclidean (E := E)) ⁻¹' Metric.ball c (R / 4) ∈
          nhds (extChartAt I alpha alpha) := by
      apply (toEuclidean (E := E)).continuous.continuousAt.preimage_mem_nhds
      simpa only [c] using Metric.ball_mem_nhds c hR_fourth
    have hcoord_nhds :
        (extChartAt I alpha) ⁻¹'
            ((toEuclidean (E := E)) ⁻¹' Metric.ball c (R / 4)) ∈
          nhds alpha :=
      (continuousAt_extChartAt (I := I) alpha).preimage_mem_nhds hball_model
    have hnear :
        (extChartAt I alpha).source ∩
            (extChartAt I alpha) ⁻¹'
              ((toEuclidean (E := E)) ⁻¹' Metric.ball c (R / 4)) ∈
          nhds alpha :=
      inter_mem (extChartAt_source_mem_nhds (I := I) alpha) hcoord_nhds
    refine mem_of_superset hnear ?_
    intro y hy
    have hy_source : y ∈ (extChartAt I alpha).source := hy.1
    let z : EuclN := toEuclidean (E := E) (extChartAt I alpha y)
    have hz_ball : z ∈ Metric.ball c (R / 4) := hy.2
    have hz_target :
        z ∈ Chart.chartTargetEuclid (I := I) (M := M) alpha := by
      refine ⟨extChartAt I alpha y,
        (extChartAt I alpha).map_source hy_source, ?_⟩
      rfl
    have hinv :
        (extChartAt I alpha).symm
            ((toEuclidean (E := E)).symm z) = y := by
      dsimp only [z]
      rw [(toEuclidean (E := E)).symm_apply_apply,
        (extChartAt I alpha).left_inv hy_source]
    have hz_eval :
        uE z = u ((extChartAt I alpha).symm
          ((toEuclidean (E := E)).symm z)) := by
      exact Chart.chartPushedRaw_apply_of_mem
        (I := I) (M := M) alpha u hz_target
    have hz_zero : uE z = 0 := by
      simpa only using huE_zero hz_ball
    change u y = 0
    calc
      u y = u ((extChartAt I alpha).symm
          ((toEuclidean (E := E)).symm z)) := congrArg u hinv.symm
      _ = uE z := hz_eval.symm
      _ = 0 := hz_zero
  have hZ_univ : Z = univ :=
    IsClopen.eq_univ ⟨hZ_closed, hZ_open⟩ hZ_nonempty
  intro x
  have hxZ : x ∈ Z := by
    rw [hZ_univ]
    exact Set.mem_univ x
  simpa only [Z, Set.mem_ofPred_eq] using hxZ

end DifferentialGeometry.Analysis.Laplacian
