module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Energy.Ladder
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ZeroPerturbation

public section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.Energy

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Parabolic (zero_mem_lowerState)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet (cc_partial_le_norm)
open DifferentialGeometry.Analysis.Spectral (smoothCcTensorBilinForm_ccTensor02Symm_symm eigenIdxFinset galerkinEnergy galerkin_energy_uniform_bound_perScale smoothCcToTensorHs)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem galerkin_action_all_order_tame_bound_background (g₀ g_bg : SmoothRiemannianMetric I M)
    {κ R δ R5 : ℝ} (hhm : Energy.HasDeTurckRemainderAllOrderLadderBoundBackground (I := I) (M := M) g₀ g_bg κ)
    (hR : 0 ≤ R) (hδ : δ < 1) (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
    (m : ℕ) :
    ∃ Kmid : ℝ, 0 ≤ Kmid ∧
      ∀ (F : Finset (Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
        (c : Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ),
        Real.sqrt (∑ i ∈ F,
          Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i 5 * (c i) ^ 2) ≤ R5 →
        Real.sqrt (∑ i ∈ F,
          Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            ((Forcing.galerkinActionVectorBackground (I := I) (M := M) g₀ g_bg hR hδ hreal F c).coeff i) ^ 2) ≤
          κ * (δ / (1 - δ) ^ 2) *
              Real.sqrt (∑ i ∈ F,
                Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 2) *
                  (c i) ^ 2) +
            Kmid * Real.sqrt (∑ i ∈ F,
              Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 1) *
                (c i) ^ 2) := by
  classical
  obtain ⟨Clower, hClower, hladder⟩ := hhm.2 hδ0 hδ3
  refine ⟨Clower R5 m, hClower R5 m, ?_⟩
  intro F c hE5
  let T : SmoothCcTensor g₀ 0 2 :=
    Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
      (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c)
  have hsym : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g₀ T x u v =
        ccTensorBilin (I := I) g₀ T x v u := by
    dsimp only [T]
    exact smoothCcTensorBilinForm_ccTensor02Symm_symm
      (I := I) (M := M) g₀ _
  have hδg : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T) δ := by
    dsimp only [T]
    exact Galerkin.galerkinRepFib (I := I) (M := M) g₀ hR hreal F c
  have hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ :=
    Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀ hR hreal
  have hT5 :
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ 5 T‖ ≤ R5 := by
    dsimp only [T]
    exact (Galerkin.galerkinRepHs_le (I := I) (M := M) g₀ 5 hR F c).trans hE5
  have hb := hladder T hsym hδg hδZ hT5 m
  obtain ⟨_, _, hsplit⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowData_split (I := I) (M := M) g₀ g_bg
  rw [(hsplit T hsym hδ3 hδ0 hδg hδZ).1] at hb
  have htop := Galerkin.galerkinRepHs_le (I := I) (M := M) g₀ ((m : ℝ) + 2) hR F c
  have hmid := Galerkin.galerkinRepHs_le (I := I) (M := M) g₀ ((m : ℝ) + 1) hR F c
  have hrate : 0 ≤ δ / (1 - δ) ^ 2 := div_nonneg hδ0 (sq_nonneg _)
  have hα : 0 ≤ κ * (δ / (1 - δ) ^ 2) := mul_nonneg hhm.1 hrate
  have hb' := hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left htop hα)
    (mul_le_mul_of_nonneg_left hmid (hClower R5 m)))
  let W : SmoothCcTensor g₀ 0 2 :=
    (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g₀ g_bg T hδ hδg hδZ).secondOrderAction
        (I := I) (M := M) T +
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g₀ g_bg T hδ hδg hδZ).firstOrderAction
        (I := I) (M := M) T
  have hmass := cc_partial_le_norm (I := I) (M := M) g₀ 2 (m : ℝ) W F
  have hcc :
      _root_.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs
          (I := I) (M := M) g₀ 2 (m : ℝ) W =
        smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) W := by
    refine Analysis.Spectral.Tensor.SobolevScale.TensorHs.ext ?_
    funext i
    simp only [_root_.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs_coeff,
      _root_.DifferentialGeometry.Analysis.Spectral.smoothCcToTensorHs_coeff]
  rw [hcc] at hmass
  have hmassSmooth :
      ∑ i ∈ F, Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          ((smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) W).coeff i) ^ 2 ≤
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) W‖ ^ 2 := by
    simpa only [_root_.DifferentialGeometry.Analysis.Spectral.smoothCcToTensorHs_coeff]
      using hmass
  have hgal :
      Forcing.galerkinActionVectorBackground (I := I) (M := M) g₀ g_bg
          hR hδ hreal F c =
        smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) W := by
    unfold Forcing.galerkinActionVectorBackground
    dsimp only [T, W]
  have hcoeff : ∀ i,
      (Forcing.galerkinActionVectorBackground (I := I) (M := M) g₀ g_bg
          hR hδ hreal F c).coeff i =
        (smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) W).coeff i := by
    intro i
    rw [hgal]
    simp only [_root_.DifferentialGeometry.Analysis.Spectral.smoothCcToTensorHs_coeff]
  have hmass' :
      ∑ i ∈ F, Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          ((Forcing.galerkinActionVectorBackground (I := I) (M := M) g₀ g_bg
            hR hδ hreal F c).coeff i) ^ 2 ≤
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) W‖ ^ 2 := by
    simpa only [hcoeff] using hmassSmooth
  have hsqrtMass := Real.sqrt_le_sqrt hmass'
  have hsqrtNorm := Real.sqrt_sq (norm_nonneg
    (smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) W))
  have hbW :
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) W‖ ≤
        κ * (δ / (1 - δ) ^ 2) *
            Real.sqrt (∑ i ∈ F,
              Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 2) * (c i) ^ 2) +
          Clower R5 m * Real.sqrt (∑ i ∈ F,
            Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 1) * (c i) ^ 2) := by
    simpa only [W] using hb'
  exact (hsqrtMass.trans_eq hsqrtNorm).trans hbW

theorem exists_uniform_galerkin_energy_bound_all_orders_above_five_background
    (g₀ g_bg : SmoothRiemannianMetric I M)
    (K : LowRegularity.Uniform.Bounds.LowRegularityBoundParameters)
    {T κ ε : ℝ} {hT : 0 < T}
    (u : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
      ((1 : ℕ) : ℝ) T)
    (gforce : timeL2
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (Rcap : ℝ)
    (hsol : Background.Solution.IsBackgroundLowRegularitySolutionAt (I := I) (M := M) g₀ g_bg K hT
      u gforce Rcap)
    {fseq : ℕ → timeL2
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}
    (hpath : HasGalerkinApproximationEnergyFiveBoundBackground (I := I) (M := M) g₀ g_bg K
      u gforce hsol fseq)
    (hhm : Energy.HasDeTurckRemainderAllOrderLadderBoundBackground (I := I) (M := M) g₀ g_bg κ)
    (hε : 0 < ε)
    (habs : κ * (K.threshold / (1 - K.threshold) ^ 2) + ε < 1) :
    ∀ k : ℕ, ∃ Φ : ℝ, ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N)
        (6 + (k : ℝ)) t ≤ Φ := by
  classical
  let δ : ℝ := K.threshold
  let Ctop : ℝ := K.top
  let B1 : ℝ := K.slope
  let ρ : ℝ := K.outer
  let P : ℝ := K.realize
  change κ * (δ / (1 - δ) ^ 2) + ε < 1 at habs
  obtain ⟨Φ5, hE5⟩ := hpath.2.2.2.2
  let R5 : ℝ := Real.sqrt (max Φ5 0)
  have hE5cap : ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Real.sqrt (galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N) 5 t) ≤ R5 := by
    intro N t ht
    dsimp only [R5]
    exact Real.sqrt_le_sqrt ((hE5 N t ht).trans (le_max_left _ _))
  have hRpos : 0 < LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P :=
    LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos K.top_nonneg K.slope_nonneg K.outer_pos K.realize_pos
  let hmassPack : ∀ k : ℕ, ∃ Kmid : ℝ, 0 ≤ Kmid ∧
      ∀ (F : Finset (Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
        (c : Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ),
        Real.sqrt (∑ i ∈ F,
          Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i 5 * (c i) ^ 2) ≤ R5 →
        Real.sqrt (∑ i ∈ F,
          Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((5 + k : ℕ) : ℝ) *
            ((Forcing.galerkinActionVectorBackground (I := I) (M := M) g₀ g_bg hRpos.le K.threshold_lt
              (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
                (ρ := ρ) K.realize_pos.le hsol.metric_realization) F c).coeff i) ^ 2) ≤
          κ * (δ / (1 - δ) ^ 2) *
              Real.sqrt (∑ i ∈ F,
                Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i
                  (((5 + k : ℕ) : ℝ) + 2) * (c i) ^ 2) +
            Kmid * Real.sqrt (∑ i ∈ F,
              Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i
                (((5 + k : ℕ) : ℝ) + 1) * (c i) ^ 2) := fun k =>
    galerkin_action_all_order_tame_bound_background (I := I) (M := M) g₀ g_bg hhm hRpos.le K.threshold_lt hsol.threshold_nonneg hsol.threshold_le_third
      (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
        (ρ := ρ) K.realize_pos.le hsol.metric_realization) (5 + k)
  let Kmid : ℕ → ℝ := fun k => (hmassPack k).choose
  have hKmid : ∀ k, 0 ≤ Kmid k := fun k => (hmassPack k).choose_spec.1
  have hmass : ∀ k : ℕ,
      ∀ (F : Finset (Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
        (c : Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ),
        Real.sqrt (∑ i ∈ F,
          Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i 5 * (c i) ^ 2) ≤ R5 →
        Real.sqrt (∑ i ∈ F,
          Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((5 + k : ℕ) : ℝ) *
            ((Forcing.galerkinActionVectorBackground (I := I) (M := M) g₀ g_bg hRpos.le K.threshold_lt
              (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
                (ρ := ρ) K.realize_pos.le hsol.metric_realization) F c).coeff i) ^ 2) ≤
          κ * (δ / (1 - δ) ^ 2) *
              Real.sqrt (∑ i ∈ F,
                Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i
                  (((5 + k : ℕ) : ℝ) + 2) * (c i) ^ 2) +
            Kmid k * Real.sqrt (∑ i ∈ F,
              Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i
                (((5 + k : ℕ) : ℝ) + 1) * (c i) ^ 2) :=
    fun k => (hmassPack k).choose_spec.2
  obtain ⟨Cseed, hCseed, hseed⟩ := exists_zero_state_deTurck_remainder_spectral_bound (I := I) (M := M) g₀ g_bg
    hRpos K.threshold_lt
    (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
      (ρ := ρ) K.realize_pos.le hsol.metric_realization) hsol.smoothCore_continuous
  let α : ℝ := κ * (δ / (1 - δ) ^ 2)
  have hα : 0 ≤ α := by
    dsimp only [α]
    exact mul_nonneg hhm.1 (div_nonneg hsol.threshold_nonneg (sq_nonneg _))
  have hclosure : ∀ (N : ℕ) (k : ℕ), ∀ t ∈ Set.Ico (0 : ℝ) T,
      2 * ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
          Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (6 + (k : ℝ)) *
            (Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i *
              Analysis.Spectral.Intrinsic.HeatSemigroup.Galerkin.galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
                (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg K.threshold_lt K.top_nonneg K.slope_nonneg
                  K.outer_pos K.realize_pos hsol.metric_realization)
                (eigenIdxFinset (I := I) (M := M) g₀ N)
                (Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N t) i) ≤
        (2 * α + ε) * galerkinEnergy (I := I) (M := M)
            (eigenIdxFinset (I := I) (M := M) g₀ N)
            (Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N)
            (6 + (k : ℝ) + 1) t +
          (Kmid k ^ 2 / ε) * galerkinEnergy (I := I) (M := M)
            (eigenIdxFinset (I := I) (M := M) g₀ N)
            (Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N)
            (6 + (k : ℝ)) t +
          2 * Cseed (6 + k) *
            Real.sqrt (galerkinEnergy (I := I) (M := M)
              (eigenIdxFinset (I := I) (M := M) g₀ N)
              (Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N)
              (6 + (k : ℝ)) t) := by
    intro N k t ht
    have hsplit : ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
        Analysis.Spectral.Intrinsic.HeatSemigroup.Galerkin.galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
            (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg K.threshold_lt K.top_nonneg K.slope_nonneg
              K.outer_pos K.realize_pos hsol.metric_realization)
            (eigenIdxFinset (I := I) (M := M) g₀ N)
            (Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N t) i =
          (Forcing.galerkinActionVectorBackground (I := I) (M := M) g₀ g_bg hRpos.le K.threshold_lt
            (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
              (ρ := ρ) K.realize_pos.le hsol.metric_realization)
            (eigenIdxFinset (I := I) (M := M) g₀ N)
            (Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N t)).coeff i +
          (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg K.threshold_lt K.top_nonneg K.slope_nonneg
            K.outer_pos K.realize_pos hsol.metric_realization
            ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hRpos.le⟩).coeff i := by
      intro i hi
      rw [Forcing.galerkinForceTermBackground (I := I) (M := M) g₀ g_bg K.threshold_lt hsol.threshold_nonneg hsol.threshold_le_third
        K.top_nonneg K.slope_nonneg K.outer_pos K.realize_pos hsol.metric_realization hsol.smoothCore_continuous
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N t) i, ite_eq_left hi]
      simp only [Forcing.galerkinActionVectorBackground]
      module
    have hstatRaw := hseed (6 + k) (eigenIdxFinset (I := I) (M := M) g₀ N)
    have hstat : ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
        Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (6 + (k : ℝ)) *
          ((LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg K.threshold_lt K.top_nonneg K.slope_nonneg
            K.outer_pos K.realize_pos hsol.metric_realization
            ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hRpos.le⟩).coeff i) ^ 2 ≤
          Cseed (6 + k) ^ 2 := by
      simpa only [LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState, Nat.cast_add,
        Nat.cast_ofNat] using hstatRaw
    have hladder :
        Real.sqrt (∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
          Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((6 + (k : ℝ)) - 1) *
            ((Forcing.galerkinActionVectorBackground (I := I) (M := M) g₀ g_bg hRpos.le K.threshold_lt
              (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
                (ρ := ρ) K.realize_pos.le hsol.metric_realization)
              (eigenIdxFinset (I := I) (M := M) g₀ N)
              (Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N t)).coeff i) ^ 2) ≤
            α * Real.sqrt (∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
              Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((6 + (k : ℝ)) + 1) *
                (Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i) ^ 2) +
              Kmid k * Real.sqrt (∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
                Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (6 + (k : ℝ)) *
                  (Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i) ^ 2) := by
      have hm := hmass k (eigenIdxFinset (I := I) (M := M) g₀ N)
        (Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N t)
        (hE5cap N t (Set.Ico_subset_Icc_self ht))
      dsimp only [α]
      rw [show (6 + (k : ℝ)) - 1 = (((5 + k : ℕ) : ℝ)) by push_cast; ring,
        show (6 + (k : ℝ)) + 1 = (((5 + k : ℕ) : ℝ)) + 2 by push_cast; ring,
        show (6 + (k : ℝ)) = (((5 + k : ℕ) : ℝ)) + 1 by push_cast; ring]
      exact hm
    have hres := Analysis.Spectral.Tensor.SobolevScale.Pairing.CrossScaleCauchySchwarz.TensorHeatEquation.two_mul_sum_ladder_le (I := I) (M := M)
      (eigenIdxFinset (I := I) (M := M) g₀ N) (6 + (k : ℝ))
      (Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N t)
      (fun i => (Forcing.galerkinActionVectorBackground (I := I) (M := M) g₀ g_bg hRpos.le K.threshold_lt
        (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
          (ρ := ρ) K.realize_pos.le hsol.metric_realization)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N t)).coeff i)
      (fun i => (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg K.threshold_lt K.top_nonneg K.slope_nonneg
        K.outer_pos K.realize_pos hsol.metric_realization
        ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hRpos.le⟩).coeff i)
      (Analysis.Spectral.Intrinsic.HeatSemigroup.Galerkin.galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
        (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg K.threshold_lt K.top_nonneg K.slope_nonneg
          K.outer_pos K.realize_pos hsol.metric_realization)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N t))
      (hCseed (6 + k)) hε hsplit hladder hstat
    unfold galerkinEnergy
    exact hres
  refine galerkin_energy_uniform_bound_perScale (I := I) (M := M)
    (g := g₀) (r := 0) (s₀ := 2)
    (U := Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq)
    (Fseq := fun N t => Analysis.Spectral.Intrinsic.HeatSemigroup.Galerkin.galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
      (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg K.threshold_lt K.top_nonneg K.slope_nonneg
        K.outer_pos K.realize_pos hsol.metric_realization)
      (eigenIdxFinset (I := I) (M := M) g₀ N)
      (Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N t))
    (sseq := fun N => eigenIdxFinset (I := I) (M := M) g₀ N)
    (T := T) (σ₀ := 6) (Cδ := 2 * α + ε)
    (Cmid := fun k => Kmid k ^ 2 / ε)
    (seed := fun k => 2 * Cseed (6 + k)) (B0 := fun _ => 0)
    (by dsimp only [α] at habs ⊢; nlinarith)
    (fun k => div_nonneg (sq_nonneg _) hε.le)
    hpath.2.1 hpath.2.2.1 hclosure ?_
  intro N k
  unfold galerkinEnergy
  have hz : ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (6 + (k : ℝ)) *
        Galerkin.galerkinSolutionMode (I := I) (M := M) g₀ fseq N 0 i ^ 2 = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [hpath.2.2.2.1 N i]
    ring
  rw [hz]

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.Energy
