module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
public import DifferentialGeometry.Geometry.Connection.Laplacian.ConnectionLaplacian
public import DifferentialGeometry.Geometry.Operator.Hessian.Realization
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set FiberBundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle

noncomputable def hessTensorAt
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    Tensor0SSpace (E := E) (H := H) (I := I) (M := M) 2 x := by
  let _ : T2Space (TangentSpace I x) := inferInstanceAs (T2Space E)
  exact
    (((continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).symm.toContinuousLinearMap).comp
      (hessFun (I := I) g f x).toContinuousBilinearMap).uncurryLeft

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] in
@[simp]
theorem hessTensorAt_apply
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M)
    (v w : TangentSpace I x) :
    hessTensorAt (I := I) g f x (vec2 (I := I) v w) =
      hessFun (I := I) g f x v w := by
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma hessianSec_leviCivita_eq_hessTensorAt
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    hessianSec (I := I) (leviCivitaConnection (I := I) g)
      (leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g)
      f hf x = hessTensorAt (I := I) g f x := by
  classical
  let hcov : (leviCivitaConnection (I := I) g).ContMDiffCovariantDerivativeLocally
      (∞ : WithTop ℕ∞) :=
    leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g
  change hessianSec (I := I) (leviCivitaConnection (I := I) g) hcov f hf x =
    hessTensorAt (I := I) g f x
  let basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    Module.finBasis ℝ (TangentSpace I x)
  apply ext0S_basis (I := I) basis
  intro slots
  have hslots : (fun a : Fin 2 => basis (slots a)) =
      vec2 (I := I) (basis (slots 0)) (basis (slots 1)) := by
    funext a
    fin_cases a <;> rfl
  simp only [component0S_apply, hslots, hessTensorAt_apply]
  rw [hessSec_inner_cov (I := I) (leviCivitaConnection (I := I) g) hcov
    g ((LeviCivita_eq_leviCivitaConnection (I := I) g) ▸
      (LeviCivita_isMetricCompatible (I := I) g)) f hf x
    (basis (slots 0)) (basis (slots 1))]
  exact (hessFun_eq_cov_grad (I := I) g hf x
    (basis (slots 0)) (basis (slots 1))).symm

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem lap_eq_hess_on [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {U : Set M} {x : M}
    (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hx : x ∈ U) :
    laplacian (I := I) (leviCivitaConnection (I := I) g) g f x =
      metricTracePair0SAt (I := I) g (hessTensorAt (I := I) g f x) := by
  obtain ⟨F, hF, hFf⟩ :=
    DifferentialGeometry.exists_smooth_germ (I := I) hU hx hf
  have hlap :
      laplacian (I := I) (leviCivitaConnection (I := I) g) g f x =
        laplacian (I := I) (leviCivitaConnection (I := I) g) g F x :=
    laplacian_congr_of_eventuallyEq (I := I) (leviCivitaConnection (I := I) g) g
      (hf.contMDiffAt (hU.mem_nhds hx)) hF.contMDiffAt hFf.symm
  rw [hlap, laplacian_eq_metricTrace_hessian (I := I)
    (leviCivitaConnection (I := I) g)
    (leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g) g
    ((LeviCivita_eq_leviCivitaConnection (I := I) g) ▸
      (LeviCivita_isMetricCompatible (I := I) g)) hF x]
  rw [hessianSec_leviCivita_eq_hessTensorAt (I := I) g hF x]
  have hH : hessTensorAt (I := I) g F x = hessTensorAt (I := I) g f x := by
    unfold hessTensorAt
    rw [hessFun_congr (I := I) g hFf]
  rw [hH]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem laplacian_eq_chart_hessian_trace [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {x : M} (hx : x ∈ (chartAt H α).source) :
    laplacian (I := I) (leviCivitaConnection (I := I) g) g f x =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g α x i j *
          chartHessianTensor (I := I) g α f i j x := by
  classical
  have hbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rwa [trivializationAt_baseSet_eq_chartAt_source]
  let basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    chartBasisFamily (I := I) α hbase
  let gInv : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => chartInvGramMatrix (I := I) g α x i j
  have hinv : MetricInverseInBasis (I := I) g x basis gInv := by
    intro i j
    constructor
    · have hmatrix := congrArg (fun A => A i j)
        (chartInvGramMatrix_mul_chartGramMatrix (I := I) g α hbase)
      simpa [Matrix.mul_apply, Matrix.one_apply, basis, gInv,
        chartBasisFamily_apply] using hmatrix
    · have hmatrix := congrArg (fun A => A i j)
        (chartGramMatrix_mul_chartInvGramMatrix (I := I) g α hbase)
      simpa [Matrix.mul_apply, Matrix.one_apply, basis, gInv,
        chartBasisFamily_apply] using hmatrix
  rw [lap_eq_hess_on (I := I) g isOpen_univ hf.contMDiffOn (Set.mem_univ x)]
  rw [metricTracePair0SAt_eq_sum_basis
    (I := I) g basis gInv hinv (hessTensorAt (I := I) g f x)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hessTensorAt_apply]
  rw [hessFun_eq_cov_local (I := I) g isOpen_univ hf.contMDiffOn
    (Set.mem_univ x)]
  rw [abstractHessian_eq_inner_cov_gradFun_extend (I := I) g hf]
  dsimp only [gInv, basis]
  rw [chartBasisFamily_apply, chartBasisFamily_apply]
  rw [chartAlphaMatrixIdentity_holds (I := I) g α hf hx i j]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem connLaplacian_function_eq_chartLaplacian [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    connLaplacianFunction (I := I) g hf x = ΔG (I := I) g ⟨_, hf⟩ x := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem traceFun_abstractHessian_eq_laplacian [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (h_orth : ∀ i j : Fin (Module.finrank ℝ E),
      chartInvGramMatrix (I := I) g x x i j = if i = j then (1 : ℝ) else 0) :
    traceFun (I := I) (M := M) (abstractHessianBilin (I := I) g f) x =
      ΔG (I := I) g ⟨_, hf⟩ x := by
  classical
  have hM : chartHessianMatrixIdentity (I := I) g f x :=
    chartHessianMatrixIdentity_holds (I := I) g hf x
  have h1 : traceFun (I := I) (M := M) (hessFun (I := I) g f) x =
      traceFun (I := I) (M := M) (abstractHessianBilin (I := I) g f) x :=
    traceFun_hessFun_eq_traceFun_abstractHessianBilin_of_matrix_identity
      (I := I) g f x hM
  have h2 : traceFun (I := I) (M := M) (hessFun (I := I) g f) x =
      chartHessTrace (I := I) g f x :=
    traceFun_hessFun_eq_chartHessTrace_of_orthonormal (I := I) g f x h_orth
  have h3 : chartHessTrace (I := I) g f x = ΔG (I := I) g ⟨_, hf⟩ x :=
    chartHessTrace_eq_laplacian_of_boundaryless (I := I) g hf x
  rw [← h1, h2, h3]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem traceFun_abstractHessian_eq_connLaplacian [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (h_orth : ∀ i j : Fin (Module.finrank ℝ E),
      chartInvGramMatrix (I := I) g x x i j = if i = j then (1 : ℝ) else 0) :
    traceFun (I := I) (M := M) (abstractHessianBilin (I := I) g f) x =
      connLaplacianFunction (I := I) g hf x := by
  rw [connLaplacian_function_eq_chartLaplacian (I := I) g hf x]
  exact traceFun_abstractHessian_eq_laplacian (I := I) g hf x h_orth

end Connection
end Geometry
end DifferentialGeometry
