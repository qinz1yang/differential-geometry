module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.LocallyLipschitz
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Defs

public section

section TensorSobolevScaleLipschitz

open scoped Manifold ContDiff NNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs

open DifferentialGeometry.Analysis.Integration.L2.Hilbert
open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {r s : ℕ} {σ : ℝ}
  {X : Type*} [PseudoMetricSpace X] {K : ℝ≥0}

theorem lipschitzWith_of_coeff_bound
    (f : X → TensorHs (I := I) (M := M) g r s σ)
    (hbound : ∀ x y, (∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
      ((f x).coeff i - (f y).coeff i) ^ 2) ≤ ((K : ℝ) * dist x y) ^ 2) :
    LipschitzWith K f := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hnorm : ‖f x - f y‖ ^ 2 ≤ ((K : ℝ) * dist x y) ^ 2 := by
    rw [TensorHs.norm_sq_eq_tsum]
    simpa only [sub_eq_add_neg, TensorHs.add_coeff, TensorHs.neg_coeff] using hbound x y
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg K.coe_nonneg dist_nonneg)]
  exact Real.sqrt_le_sqrt hnorm

theorem lipschitzWith_of_l2_coeff_bound
    (f : X → TensorHs (I := I) (M := M) g r s σ)
    (F : X → TensorL2 r s g)
    (hcompact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (hcoeff : ∀ x i, (f x).coeff i = tensorL2Coeff (I := I) (M := M) hcompact (F x) i)
    (hbound : ∀ x y, (∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
      (tensorL2Coeff (I := I) (M := M) hcompact (F x - F y) i) ^ 2) ≤
        ((K : ℝ) * dist x y) ^ 2) :
    LipschitzWith K f := by
  have hsub (x y : X) (i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
      tensorL2Coeff (I := I) (M := M) hcompact (F x - F y) i =
        (f x).coeff i - (f y).coeff i := by
    rw [hcoeff x i, hcoeff y i]
    unfold tensorL2Coeff
    rw [map_sub]
    rfl
  refine TensorHs.lipschitzWith_of_coeff_bound f fun x y => ?_
  simpa only [hsub] using hbound x y

end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs

end TensorSobolevScaleLipschitz


namespace DifferentialGeometry.Analysis.Parabolic

open Bundle
open scoped _root_.Manifold ContDiff NNReal ENNReal _root_.Topology BigOperators
open DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M]

omit [BoundarylessManifold I M] in
theorem exists_tensor_mild_solution_of_l2_coeff_bound
    (g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (u₀ : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 ((a : ℝ) + 2))
    (N_cont : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 ((a : ℝ) + 1) →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 (a : ℝ))
    (Nsec : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 ((a : ℝ) + 1) →
      DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor g_bg 0 2)
    (hN_coeff : ∀ (u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 ((a : ℝ) + 1))
        (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
          (I := I) (M := M) g_bg 0 2),
      (N_cont u).coeff i =
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g_bg 0 2)
          (DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.toL2 (Nsec u)) i)
    (hNsec_lip : ∃ K : ℝ≥0, ∀ u u' : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 ((a : ℝ) + 1),
      Summable (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
            (I := I) (M := M) g_bg 0 2 =>
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (a : ℝ) *
            (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g_bg 0 2)
                (DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.toL2 (Nsec u)
                  - DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.toL2 (Nsec u')) i) ^ 2)
        ∧ (∑' i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
              (I := I) (M := M) g_bg 0 2,
            Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (a : ℝ) *
              (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M) g_bg 0 2)
                  (DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.toL2 (Nsec u)
                    - DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.toL2 (Nsec u')) i) ^ 2)
            ≤ ((K : ℝ) * dist u u') ^ 2) :
    ∃ T : ℝ, ∃ (hT : 0 < T)
        (u : MaximalRegularitySolutionSpace (I := I) (M := M) (a : ℝ) T)
        (gforce : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 (a : ℝ)) T),
        ContinuousOn (timeH1.toFun u) (Set.Icc 0 T) ∧
          timeH1.trace0 _ T u =
            Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g_bg) (r := 0) (s := 2)
              (show (a : ℝ) ≤ (a : ℝ) + 2 by linarith) u₀ ∧
          u = maximalRegularityDuhamelMap (I := I) (M := M) (a : ℝ) hT u₀ gforce ∧
          gforce =ᵐ[timeMeasure T]
            (fun t => N_cont
              (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) (a : ℝ) hT u₀ gforce t)) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  obtain ⟨K, hK⟩ := hNsec_lip
  have hLip : LipschitzWith K N_cont :=
    Tensor.SobolevScale.TensorHs.lipschitzWith_of_l2_coeff_bound N_cont
      (fun u => DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.toL2 (Nsec u))
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g_bg 0 2)
      hN_coeff (fun u u' => (hK u u').2)
  obtain ⟨T₀, hT₀_pos, hsol⟩ :=
    quasilinear_strong_existence_of_lipschitz_on_closed_ball
      (I := I) (M := M) (g := g_bg) (r := 0) (s := 2)
      (a := (a : ℝ)) (N := N_cont) (L_R := K) (R := 1) zero_lt_one u₀ hLip.lipschitzOnWith
  refine ⟨min T₀ 1, lt_min hT₀_pos one_pos, ?_⟩
  obtain ⟨u, gforce, hduh, hforce, htrace, _hderiv⟩ :=
    hsol (lt_min hT₀_pos one_pos) (min_le_left _ _)
  exact ⟨u, gforce, timeH1.continuousOn_toFun u, htrace, hduh, hforce⟩

end DifferentialGeometry.Analysis.Parabolic
