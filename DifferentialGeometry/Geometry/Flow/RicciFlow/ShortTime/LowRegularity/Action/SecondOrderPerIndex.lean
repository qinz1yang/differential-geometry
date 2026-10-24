import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.Parametric.ApplicationJetBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Energy.RemainderLadder
import DifferentialGeometry.Analysis.Estimates.ProductBounds
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.SecondOrderAction

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem operatorFieldApplicationPerIdxL2 (g₀ : SmoothRiemannianMetric I M) (b₀ s₀ q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g₀ b₀ s₀) (W : SmoothCcTensor g₀ 0 b₀) (Λ : ℕ → ℝ),
        (∀ (i : ℕ) (x : M),
          riemannianFiberNormSq (I := I) (M := M) g₀ b₀ (s₀ + i) x
            ((iteratedCovGrad (I := I) g₀ b₀ s₀ i Φ).toSection x) ≤ Λ i ^ 2) →
        ‖iteratedCovGrad (I := I) g₀ 0 s₀ q
            (operatorFieldApply (I := I) (M := M) g₀ b₀ s₀ Φ W)‖ ^ 2 ≤
          C * ∑ i ∈ Finset.range (q + 1), Λ i ^ 2 *
            ∑ l ∈ Finset.range (q + 1 - i),
              ‖iteratedCovGrad (I := I) g₀ 0 b₀ l W‖ ^ 2 := by
  refine ⟨operatorFieldApplicationGdiag (E := E) q, operatorFieldApplicationGdiag_nonneg (E := E) q, ?_⟩
  intro Φ W Λ hsup
  exact app_jet_sq_le (I := I) (M := M) g₀ b₀ s₀ q Φ W (fun i => Λ i ^ 2)
    (fun i _ => sq_nonneg (Λ i)) (fun i _ x => hsup i x)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem iteratedCovGradWinShift (g : SmoothRiemannianMetric I M) (r s m p : ℕ)
    (Ψ : SmoothCcTensor g r s) :
    (∑ l ∈ Finset.range (p + 1),
      ‖iteratedCovGrad (I := I) g r (s + m) l
        (iteratedCovGrad (I := I) g r s m Ψ)‖ ^ 2) ≤
      ∑ j ∈ Finset.range (p + m + 1),
        ‖iteratedCovGrad (I := I) g r s j Ψ‖ ^ 2 := by
  classical
  rw [show (∑ l ∈ Finset.range (p + 1),
        ‖iteratedCovGrad (I := I) g r (s + m) l
          (iteratedCovGrad (I := I) g r s m Ψ)‖ ^ 2) =
      ∑ l ∈ Finset.range (p + 1),
        ‖iteratedCovGrad (I := I) g r s (m + l) Ψ‖ ^ 2 from
    Finset.sum_congr rfl (fun l _ => by
      rw [DifferentialGeometry.Integral.Connection.iteratedCovGrad_norm_comp
        (I := I) (M := M) g r s m l Ψ])]
  set f : ℕ → ℝ := fun j => ‖iteratedCovGrad (I := I) g r s j Ψ‖ ^ 2 with hf_def
  have hinj : ∀ l₁ ∈ Finset.range (p + 1), ∀ l₂ ∈ Finset.range (p + 1),
      m + l₁ = m + l₂ → l₁ = l₂ := fun l₁ _ l₂ _ h => by omega
  have himg : (Finset.range (p + 1)).image (fun l => m + l) ⊆
      Finset.range (p + m + 1) := by
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨l, hl, rfl⟩ := hi
    rw [Finset.mem_range] at hl ⊢
    omega
  calc (∑ l ∈ Finset.range (p + 1), f (m + l))
      = ∑ j ∈ (Finset.range (p + 1)).image (fun l => m + l), f j :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ j ∈ Finset.range (p + m + 1), f j :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => sq_nonneg _)


theorem sqrtFinSum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine le_trans (DifferentialGeometry.Analysis.sqrt_add_le_add_sqrt _ _ (hf a)
        (Finset.sum_nonneg (fun i _ => hf i))) ?_
      exact add_le_add le_rfl ih

private theorem c2SupJet (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ Ks : ℕ → ℝ, (∀ i, 0 ≤ Ks i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g (2 + 2) (2 + i) x
            ((iteratedCovGrad (I := I) g (2 + 2) 2 i
              (lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
                (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderCoefficient).toSection x) ≤
          Ks i * (1 + ∑ j ∈ Finset.range (i + 3),
            ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
  classical
  obtain ⟨Kc, hKc_nn, htower⟩ := secondOrderCoefficient_jet_tower_sharp (I := I) (M := M) g g_bg
  choose Csh hCsh_nn hCsh using fun i : ℕ =>
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g (2 + 2) (2 + i)
  refine ⟨fun i => Csh i ^ 2 * ∑ j ∈ Finset.range 3, Kc (i + j),
    fun i => mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg (fun j _ => hKc_nn (i + j))), ?_⟩
  intro T hT δ hδ0 hδ_le hδg hδZ i x
  set C₂ := (lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
    (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderCoefficient with hC₂
  set J : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (n + 1),
    ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 with hJ
  have hJ_nn : ∀ n, 0 ≤ J n := fun n =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hJ_mono : ∀ {a b : ℕ}, a ≤ b → J a ≤ J b := by
    intro a b hab
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  have hwin : Module.finrank ℝ E / 2 + 2 = 3 := by rw [hDim]
  have hemb := hCsh i (iteratedCovGrad (I := I) g (2 + 2) 2 i C₂) x
  rw [hwin] at hemb
  refine hemb.trans ?_
  have hstep : ∀ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g (2 + 2) (2 + i) j
        (iteratedCovGrad (I := I) g (2 + 2) 2 i C₂)‖ ^ 2 ≤
        Kc (i + j) * (1 + J (i + 2)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [DifferentialGeometry.Integral.Connection.iteratedCovGrad_norm_comp
      (I := I) (M := M) g (2 + 2) 2 i j C₂]
    refine (htower T hT hδ0 hδ_le hδg hδZ (i + j)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (hKc_nn (i + j))
    have := hJ_mono (a := i + j) (b := i + 2) (by omega)
    linarith only [this]
  calc Csh i ^ 2 * ∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g (2 + 2) (2 + i) j
          (iteratedCovGrad (I := I) g (2 + 2) 2 i C₂)‖ ^ 2
      ≤ Csh i ^ 2 * ∑ j ∈ Finset.range 3, Kc (i + j) * (1 + J (i + 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (sq_nonneg _)
    _ = Csh i ^ 2 * (∑ j ∈ Finset.range 3, Kc (i + j)) * (1 + J (i + 2)) := by
        rw [← Finset.sum_mul]; ring

theorem secondOrderAction_perIndex_jet_bound (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ Cq K : ℕ → ℝ, (∀ q, 0 ≤ Cq q) ∧ (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        {Cδ : ℝ}
        (hfib : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g (2 + 2) 2 x
            ((lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderCoefficient.toSection x) ≤
            Cδ ^ 2)
        (q : ℕ),
        ‖iteratedCovGrad (I := I) g 0 2 q
            ((lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderAction
                (I := I) (M := M) T)‖ ^ 2 ≤
          Cq q * (Cδ ^ 2 * ∑ j ∈ Finset.range (q + 3),
              ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 +
            ∑ i ∈ Finset.Icc 1 q, K i *
              (1 + ∑ j ∈ Finset.range (i + 3),
                ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) *
              ∑ j ∈ Finset.range (q - i + 3),
                ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
  classical
  obtain ⟨Ks, hKs_nn, hsup⟩ := c2SupJet (I := I) (M := M) hDim g g_bg
  refine ⟨fun q => diagonalGridGrowthFactor (E := E) q, Ks,
    fun q => by unfold diagonalGridGrowthFactor; positivity, hKs_nn, ?_⟩
  intro T hT δ hδ0 hδ_le hδg hδZ Cδ hfib q
  have hjet : ∀ (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
        ((iteratedCovGrad (I := I) g 4 2 i
          (lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
            (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderCoefficient).toSection x) ≤
        Ks i * (1 + ∑ j ∈ Finset.range (i + 3),
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
    intro i x
    simpa only [show (2 + 2 : ℕ) = 4 from rfl] using
      hsup T hT hδ0 hδ_le hδg hδZ i x
  have h :=
    DifferentialGeometry.Analysis.Spectral.LowerScaleActionCoefficients.iteratedCovGrad_secondOrderAction_sq_bound_of_jet_bound
      (I := I) (M := M) hDim
      (C := (lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderCoefficient)
      hfib Ks hKs_nn q T hjet
  simpa only [LowerScaleActionCoefficients.secondOrderAction] using h

theorem secondOrderAction_perIndex_linear_bound (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ Cq K : ℕ → ℝ, (∀ q, 0 ≤ Cq q) ∧ (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hδg : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        {Cδ : ℝ} (hCδ : 0 ≤ Cδ)
        (hfib : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g (2 + 2) 2 x
            ((lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderCoefficient.toSection x) ≤
            Cδ ^ 2)
        (q : ℕ),
        ‖iteratedCovGrad (I := I) g 0 2 q
            ((lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderAction
                (I := I) (M := M) T)‖ ≤
          Cq q * (Cδ * Real.sqrt (∑ j ∈ Finset.range (q + 3),
              ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) +
            ∑ i ∈ Finset.Icc 1 q, K i *
              (1 + Real.sqrt (∑ j ∈ Finset.range (i + 3),
                ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) *
              Real.sqrt (∑ j ∈ Finset.range (q - i + 3),
                ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) := by
  classical
  obtain ⟨Ks, hKs_nn, hsup⟩ := c2SupJet (I := I) (M := M) hDim g g_bg
  refine ⟨fun q => Real.sqrt (diagonalGridGrowthFactor (E := E) q),
    fun i => Real.sqrt (Ks i),
    fun q => Real.sqrt_nonneg _, fun i => Real.sqrt_nonneg _, ?_⟩
  intro T hT δ hδ0 hδ_le hδg hδZ Cδ hCδ hfib q
  have hjet : ∀ (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
        ((iteratedCovGrad (I := I) g 4 2 i
          (lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
            (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderCoefficient).toSection x) ≤
        (Real.sqrt (Ks i)) ^ 2 * (1 + ∑ j ∈ Finset.range (i + 3),
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
    intro i x
    rw [Real.sq_sqrt (hKs_nn i)]
    simpa only [show (2 + 2 : ℕ) = 4 from rfl] using
      hsup T hT hδ0 hδ_le hδg hδZ i x
  have h :=
    DifferentialGeometry.Analysis.Spectral.LowerScaleActionCoefficients.iteratedCovGrad_secondOrderAction_bound_of_jet_bound
      (I := I) (M := M) hDim
      (C := (lowerScaleActionCoefficients (I := I) (M := M) g g_bg T
        (lt_of_le_of_lt hδ_le (by norm_num)) hδg hδZ).secondOrderCoefficient)
      hCδ hfib (fun i => Real.sqrt (Ks i)) (fun i => Real.sqrt_nonneg _) q T hjet
  simpa only [LowerScaleActionCoefficients.secondOrderAction] using h

end DifferentialGeometry.RicciFlow.IntrinsicSpectral

end
