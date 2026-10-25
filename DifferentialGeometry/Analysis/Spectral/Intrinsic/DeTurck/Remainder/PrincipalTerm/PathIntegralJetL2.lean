import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CoefficientFields
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.CovariantDerivativePathIntegral
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.PathIntegralFibreNorm
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JetIntegral
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JetBounds

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise)

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

section

open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] in
theorem termField_pathIntegral_jetL2_perOrder_le
    (g₀ : SmoothRiemannianMetric I M) (r : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r 2) {δ δ' : ℝ}
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization.metricPerturbationPathDomain
      (δ := δ) (δ' := δ'))
    (hSopen : IsOpen (DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization.metricPerturbationPathDomain (δ := δ)
      (δ' := δ')))
    (hjoint : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r Φ (δ := δ) (δ' := δ'))
    (i : ℕ) {B : ℝ}
    (hΦjet : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedCovGrad (I := I) g₀ r 2 i (Φ s)‖ ^ 2 ≤ B ^ 2) :
    ‖iteratedCovGrad (I := I) g₀ r 2 i
        (pathIntegralCoeffField (I := I) (M := M) g₀ r 2 Φ
          (DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization.metricPerturbationPathDomain (δ := δ) (δ' := δ'))
            hSopen hSI hjoint)‖ ^ 2 ≤ B ^ 2 := by
  classical
  set S : Set ℝ :=
    DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization.metricPerturbationPathDomain
      (δ := δ) (δ' := δ') with hS_def
  have hjointC : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r 2 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r 2 ℝ E)
        (E := fun z : M => TensorRSSpace r 2 I z) q.1 ((Φ q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ S) := hjoint
  have hji : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r (2 + i) ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (TensorRSModel r (2 + i) ℝ E)
        (E := fun z : M => TensorRSSpace r (2 + i) I z) q.1
        ((iteratedCovGrad (I := I) g₀ r 2 i (Φ q.2)).toSection q.1))
      ((Set.univ : Set M) ×ˢ S) :=
    covGrad_iter_joint (I := I) g₀ r 2 i Φ S hjointC
  have hcomm : iteratedCovGrad (I := I) g₀ r 2 i
      (pathIntegralCoeffField (I := I) (M := M) g₀ r 2 Φ S hSopen hSI hjoint) =
      pathIntegralCoeffField (I := I) (M := M) g₀ r (2 + i)
        (fun t => iteratedCovGrad (I := I) g₀ r 2 i (Φ t)) S hSopen hSI hji :=
    iteratedCovGrad_path_comm (I := I) g₀ r 2 i Φ S hSopen hSI hjointC hji
  rw [hcomm]
  have hci : ∀ x : M, ContinuousOn (fun t : ℝ =>
      TensorRSSpace.toModel ((iteratedCovGrad (I := I) g₀ r 2 i (Φ t)).toSection x))
      (Set.Icc (0 : ℝ) 1) := by
    intro x
    exact
      (DifferentialGeometry.jointContMDiff_toModel_continuous_slice
      (I := I) g₀ r (2 + i)
      (fun t => iteratedCovGrad (I := I) g₀ r 2 i (Φ t)) S hji x).mono
      (by rw [← Set.uIcc_of_le (zero_le_one (α := ℝ))]; exact hSI)
  have hri : ContinuousOn (fun p : ℝ × M =>
      riemannianFiberNormSq (I := I) (M := M) g₀ r (2 + i) p.2
        ((iteratedCovGrad (I := I) g₀ r 2 i (Φ p.1)).toSection p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) :=
    riemannianFiberNormSq_joint_cont (I := I) g₀ r (2 + i)
      (fun t => iteratedCovGrad (I := I) g₀ r 2 i (Φ t)) S
      (by rw [← Set.uIcc_of_le (zero_le_one (α := ℝ))]; exact hSI) hji
  have hL2 := tensorL2NormSq_pathIntegralCoeffField_le_intervalIntegral_normSq
    (I := I) (M := M) g₀ r (2 + i)
    (fun t => iteratedCovGrad (I := I) g₀ r 2 i (Φ t)) S hSopen hSI hji hci hri
  refine le_trans hL2 ?_
  have hmono : (∫ t in (0 : ℝ)..1, ‖iteratedCovGrad (I := I) g₀ r 2 i (Φ t)‖ ^ 2) ≤
      ∫ _t in (0 : ℝ)..1, B ^ 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ intervalIntegrable_const ?_
    · have hFcont : ContinuousOn (fun p : ℝ × M =>
          riemannianFiberNormSq (I := I) (M := M) g₀ r (2 + i) p.2
            ((iteratedCovGrad (I := I) g₀ r 2 i (Φ p.1)).toSection p.2))
          (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) := hri
      let : MeasurableSpace E := borel E
      have : BorelSpace E := ⟨rfl⟩
      let : MeasurableSpace M := borel M
      have : BorelSpace M := ⟨rfl⟩
      set μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g₀ with hμ
      have : IsFiniteMeasure μ :=
        riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
      have hnormsq : ∀ t : ℝ,
          ‖iteratedCovGrad (I := I) g₀ r 2 i (Φ t)‖ ^ 2 =
            ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ r (2 + i) x
              ((iteratedCovGrad (I := I) g₀ r 2 i (Φ t)).toSection x) ∂μ := by
        intro t
        rw [SmoothCcTensor.norm_def]
        have hsec : (fun x => TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I) (M := M)
              (r := r) (s := 2 + i) (x := x)
              ((iteratedCovGrad (I := I) g₀ r 2 i (Φ t)).toSection x)) =
            (iteratedCovGrad (I := I) g₀ r 2 i (Φ t)).toFun := by
          funext x
          rw [SmoothCcTensor.toFun_apply]
        rw [← hsec,
          tensorL2Norm_sq_eq_integral_riemannianFiberNormSq (I := I) (M := M) g₀ r (2 + i)
            (fun x => (iteratedCovGrad (I := I) g₀ r 2 i (Φ t)).toSection x)]
      have hcontInt : ContinuousOn (fun t : ℝ =>
          ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ r (2 + i) x
            ((iteratedCovGrad (I := I) g₀ r 2 i (Φ t)).toSection x) ∂μ)
          (Set.Icc (0 : ℝ) 1) :=
        continuousOn_integral_of_compact_support (μ := μ) isCompact_univ hFcont
          (fun _ x _ hx => absurd (Set.mem_univ x) hx)
      have heq : (fun t : ℝ => ‖iteratedCovGrad (I := I) g₀ r 2 i (Φ t)‖ ^ 2) =
          fun t : ℝ => ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ r (2 + i) x
            ((iteratedCovGrad (I := I) g₀ r 2 i (Φ t)).toSection x) ∂μ := funext hnormsq
      rw [heq]
      exact hcontInt.intervalIntegrable_of_Icc (by norm_num)
    · exact fun t ht => hΦjet t ht
  refine le_trans hmono ?_
  rw [intervalIntegral.integral_const]
  simp

end

end Spectral
end Analysis
end DifferentialGeometry

end
