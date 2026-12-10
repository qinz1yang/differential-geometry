module

public import DifferentialGeometry.Analysis.Integration.L2.CovariantDerivative
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.ChartRepresentation

public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Analysis.Integration.L2.Hilbert
open DifferentialGeometry.Analysis.Integration.L2.Tensor
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]


local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem covariantDerivative_chartComponent_ae_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : Analysis.Spectral.Tensor.Variational.H1Compl.TensorH1Compl (I := I) (M := M) g r s) (α : M)
    (Q' : Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1))
    (A : ℕ → Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 (I := I) (M := M) g r s)
    (hA : Filter.Tendsto
      (fun n => Analysis.Spectral.Tensor.Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s (A n))
      Filter.atTop (𝓝 w))
    (c : ℝ)
    (W C K : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α))
    (Wn Cn Kn : ℕ → Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α))
    (hW : Filter.Tendsto Wn Filter.atTop (𝓝 W))
    (hC : Filter.Tendsto Cn Filter.atTop (𝓝 C))
    (hK : Filter.Tendsto Kn Filter.atTop (𝓝 K))
    (hdecomp : ∀ n : ℕ,
      c • tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
        (((CovariantGradient.covGrad (I := I) (M := M) g r s (A n).toCcTensor :
          Analysis.Integration.L2.SmoothSections.SmoothCcTensor g r (s + 1)) : TensorL2 r (s + 1) g)) α Q' =
        Wn n - Cn n + Kn n) :
    ((c • tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
        (Analysis.Integration.L2.tensorCovGradL2Compl (I := I) (M := M) g r s w) α Q' :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      fun y => W y - C y + K y := by
  classical
  have hcont : Continuous fun u : TensorL2 r (s + 1) g =>
      c • tensorL2ChartComponent (I := I) (M := M) g r (s + 1) u α Q' :=
    (continuous_tensorL2ChartComponent (I := I) (M := M) g r (s + 1) α Q').const_smul c
  have hA_L2 : Filter.Tendsto
      (fun n => c • tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
        (Analysis.Integration.L2.tensorCovGradL2Compl (I := I) (M := M) g r s
          (Analysis.Spectral.Tensor.Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s (A n))) α Q')
      Filter.atTop
      (𝓝 (c • tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
        (Analysis.Integration.L2.tensorCovGradL2Compl (I := I) (M := M) g r s w) α Q')) :=
    (hcont.tendsto _).comp
      (((Analysis.Integration.L2.tensorCovGradL2Compl (I := I) (M := M) g r s).continuous.tendsto w).comp hA)
  have hseq :
      (fun n => c • tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
        (Analysis.Integration.L2.tensorCovGradL2Compl (I := I) (M := M) g r s
          (Analysis.Spectral.Tensor.Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s (A n))) α Q') =
      (fun n => c • tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
        (((CovariantGradient.covGrad (I := I) (M := M) g r s (A n).toCcTensor :
          Analysis.Integration.L2.SmoothSections.SmoothCcTensor g r (s + 1)) : TensorL2 r (s + 1) g)) α Q') := by
    funext n
    rw [Analysis.Integration.L2.tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe (I := I) (M := M)
      g r s (A n)]
  rw [hseq] at hA_L2
  have hlim : Filter.Tendsto (fun n => Wn n - Cn n + Kn n) Filter.atTop
      (𝓝 ((W - C) + K)) :=
    (hW.sub hC).add hK
  have h_eq :
      c • tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
        (Analysis.Integration.L2.tensorCovGradL2Compl (I := I) (M := M) g r s w) α Q' =
        (W - C) + K := by
    refine tendsto_nhds_unique hA_L2 ?_
    simpa only [hdecomp] using hlim
  rw [h_eq]
  filter_upwards [Lp.coeFn_add (W - C) K, Lp.coeFn_sub W C] with y hy_add hy_sub
  rw [hy_add, Pi.add_apply, hy_sub, Pi.sub_apply]

end Connection
end Geometry
end DifferentialGeometry

end
