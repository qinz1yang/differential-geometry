module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Jacobian.Monotonicity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ExpDensity
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.GradientFormula
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Hamilton.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Hamilton.TraceIntegral
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.MinimizerNonnegativity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.Trace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Jacobian.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.AdaptedFrame
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.LocalCostBranch
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MinNonconjugacy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MinPrefix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

public section
public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private theorem trace_invGram_metricTensor
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) {y : M}
    (basis : Module.Basis ι ℝ (TangentSpace I y))
    (B : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := M) 2 y) :
    Matrix.trace
      ((Matrix.of fun i j ↦ g.inner y (basis i) (basis j))⁻¹ *
        Matrix.of fun i j ↦
          B (vec2 (I := I) (basis i) (basis j))) =
      metricTracePair0SAt (I := I) g B := by
  classical
  let G : Matrix ι ι ℝ :=
    Matrix.of fun i j ↦ g.inner y (basis i) (basis j)
  let U : Matrix ι ι ℝ :=
    Matrix.of (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) g y basis)
  have hUG : U * G = 1 := by
    ext i j
    simpa only [Matrix.mul_apply, Matrix.one_apply,
      U, G, Matrix.of_apply] using
      (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_isInverse (I := I) g y basis i j).1
  have hGinv : G⁻¹ = U := Matrix.inv_eq_left_inv hUG
  change Matrix.trace
    (G⁻¹ * Matrix.of fun i j ↦
      B (vec2 (I := I) (basis i) (basis j))) =
    metricTracePair0SAt (I := I) g B
  rw [hGinv, metricTracePair0SAt_eq_sum_basis (I := I) g basis
    (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) g y basis)
    (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_isInverse (I := I) g y basis) B]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    U, Matrix.of_apply]
  calc
    (∑ i : ι, ∑ j : ι,
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) g y basis i j *
          B (vec2 (I := I) (basis j) (basis i))) =
      ∑ j : ι, ∑ i : ι,
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) g y basis i j *
          B (vec2 (I := I) (basis j) (basis i)) :=
      Finset.sum_comm
    _ = ∑ i : ι, ∑ j : ι,
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) g y basis i j *
          B (vec2 (I := I) (basis i) (basis j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_symm (I := I) g y basis j i]

end DifferentialGeometry.RicciFlow
end

set_option autoImplicit false
noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.RicciFlow
variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}
private theorem lActBranch_hess_lExpField
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (x : M) (Z : TangentSpace I x) (tau : ℝ)
    (hdom : (Z, tau) ∈ lExpPosDom S D T x)
    (hconj : ¬ IsLConjugate S D T x Z tau)
    (V W : TangentSpace I x) :
    hessFun (S.metric (T - tau))
      (lActBranch S hS T x Z tau hdom hconj) (lExp S D T x Z tau)
      (lExpField S D T x Z V tau) (lExpField S D T x Z W tau) =
      (2 * Real.sqrt tau) * (S.metric (T - tau)).inner
        (lExp S D T x Z tau) (lExpFieldVelocity S D T x Z V tau)
        (lExpField S D T x Z W tau) := by
  let z : E := Z
  let hloc : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞
      (fun W : E ↦ lExp S D T x W tau) z :=
    lExp_localDiffeo S hS T x Z tau hdom hconj
  let y : M := lExp S D T x Z tau
  let YV : TangentSpace I y := lExpField S D T x Z V tau
  let YW : TangentSpace I y := lExpField S D T x Z W tau
  have hInv : mfderiv I 𝓘(ℝ, E) hloc.localInverse y YV = V := by
    have hleft := (hloc.mfderivToContinuousLinearEquiv (by simp)).left_inv V
    exact hleft
  have hbranch : hessFun (S.metric (T - tau))
      (lActBranch S hS T x Z tau hdom hconj) y YV YW =
      (S.metric (T - tau)).inner y (lRegularizedFieldVelocity S D T x Z V tau) YW := by
    have hout : hessFun (S.metric (T - tau))
        (lActBranch S hS T x Z tau hdom hconj) y YV YW =
        (S.metric (T - tau)).inner y
          (lRegularizedFieldVelocity S D T x Z
            (mfderiv I 𝓘(ℝ, E) hloc.localInverse y YV) tau) YW := by
      exact lActBranch_hess S hS T x Z tau hdom hconj YV YW
    exact hout.trans (congrArg (fun U : E ↦
      (S.metric (T - tau)).inner y
        (lRegularizedFieldVelocity S D T x Z U tau) YW) hInv)
  exact hbranch.trans (lRegularizedJacobi_pair S hS T x Z V tau hdom YW)
end DifferentialGeometry.RicciFlow
end

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem lExpTrace_eq_branch
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M) (Z : TangentSpace I x) (tau : ℝ)
    (hdom : (Z, tau) ∈ lExpPosDom S D T x)
    (hnconj : ¬ IsLConjugate S D T x Z tau) :
    (1 / 2 : ℝ) * Matrix.trace
        ((lExpGram S D T x Z tau)⁻¹ * lExpGramDeriv S D T x Z tau) =
      (1 / (2 * Real.sqrt tau)) *
        metricTracePair0SAt (I := I) (S.metric (T - tau))
          (hessTensorAt (I := I) (S.metric (T - tau))
            (lActBranch S hS T x Z tau hdom hnconj)
            (lExp S D T x Z tau)) +
      S.scalar (T - tau) (lExp S D T x Z tau) := by
  classical
  have htau : 0 < tau :=
    ((mem_lExpPosDom S T x Z tau).1 hdom).1
  let y : M := lExp S D T x Z tau
  let g : SmoothRiemannianMetric I M := S.metric (T - tau)
  let F : M → ℝ := lActBranch S hS T x Z tau hdom hnconj
  let z : E := Z
  let L : E →ₗ[ℝ] TangentSpace I y :=
    { toFun := fun V ↦ lExpField S D T x Z V tau
      map_add' := by
        intro V W
        exact (mfderiv 𝓘(ℝ, E) I
          (fun U : E ↦ lExp S D T x U tau) z).map_add V W
      map_smul' := by
        intro c V
        exact (mfderiv 𝓘(ℝ, E) I
          (fun U : E ↦ lExp S D T x U tau) z).map_smul c V }
  have hbij : Function.Bijective L := by
    constructor
    · intro V W hVW
      exact lExpDeriv_inj (I := I) S T x Z tau hdom hnconj hVW
    · intro Y
      obtain ⟨V, hV⟩ :=
        lExpDeriv_surj (I := I) S T x Z tau hdom hnconj Y
      exact ⟨V, hV⟩
  let e : E ≃ₗ[ℝ] TangentSpace I y :=
    LinearEquiv.ofBijective L hbij
  let basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ
      (TangentSpace I y) :=
    (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).map e
  have hbasis (i : Fin (Module.finrank ℝ E)) :
      basis i = lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) tau := by
    change e ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) = _
    rfl
  let G := lExpGram S D T x Z tau
  let V := lExpVelocityGram S D T x Z tau
  let Hm : Matrix (Fin (Module.finrank ℝ E))
      (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of fun i j ↦
      hessTensorAt (I := I) g F y
        (vec2 (I := I) (basis i) (basis j))
  have hGram :
      (Matrix.of fun i j ↦ g.inner y (basis i) (basis j)) = G := by
    ext i j
    simp only [G, lExpGram, lGram, Matrix.of_apply, g, y, hbasis]
  have hH : Hm = (2 * Real.sqrt tau) • V := by
    ext i j
    change hessTensorAt (I := I) g F y
        (vec2 (I := I) (basis i) (basis j)) =
      (2 * Real.sqrt tau) * g.inner y
        (lExpFieldVelocity S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) tau)
        (lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) tau)
    rw [hessTensorAt_apply, hbasis, hbasis]
    exact lActBranch_hess_lExpField (I := I) S hS T x Z tau
      hdom hnconj ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)
  have hTraceH :
      Matrix.trace (G⁻¹ * Hm) =
        metricTracePair0SAt (I := I) g
          (hessTensorAt (I := I) g F y) := by
    have h := trace_invGram_metricTensor (I := I) g basis
      (hessTensorAt (I := I) g F y)
    rw [hGram] at h
    exact h
  have hTraceRic :
      Matrix.trace (G⁻¹ * lExpRicci S D T x Z tau) =
        S.scalar (T - tau) y := by
    have h := trace_invGram_metricTensor (I := I) g basis
      (S.ricciAt (T - tau) y)
    rw [hGram] at h
    have h' :
        Matrix.trace (G⁻¹ * lExpRicci S D T x Z tau) =
          metricTracePair0SAt (I := I) g
            (S.ricciAt (T - tau) y) := by
      simpa only [lExpRicci, Matrix.of_apply, hbasis, g, y] using h
    apply h'.trans
    simpa only [g, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using
      (S.scalar_apply (I := I) (T - tau) y).symm
  have hGT : G.transpose = G := by
    ext i j
    simp only [Matrix.transpose_apply, G, lExpGram, lGram, Matrix.of_apply]
    exact (S.metric (T - tau)).symm (lExp S D T x Z tau)
      (lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) tau)
      (lExpField S D T x Z ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) tau)
  have hGinvT : (G⁻¹).transpose = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hGT]
  have htrans :
      Matrix.trace (G⁻¹ * V.transpose) =
        Matrix.trace (G⁻¹ * V) := by
    simpa only [hGinvT] using Matrix.trace_transpose_mul G⁻¹ V
  have hscaled :
      (2 * Real.sqrt tau) * Matrix.trace (G⁻¹ * V) =
        metricTracePair0SAt (I := I) g
          (hessTensorAt (I := I) g F y) := by
    rw [hH] at hTraceH
    simpa only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] using hTraceH
  have hden : 2 * Real.sqrt tau ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.sqrt_pos.2 htau).ne'
  have hVel :
      Matrix.trace (G⁻¹ * V) =
        (1 / (2 * Real.sqrt tau)) *
          metricTracePair0SAt (I := I) g
            (hessTensorAt (I := I) g F y) := by
    calc
      Matrix.trace (G⁻¹ * V) =
          metricTracePair0SAt (I := I) g
            (hessTensorAt (I := I) g F y) / (2 * Real.sqrt tau) :=
        (eq_div_iff hden).2 ((mul_comm _ _).trans hscaled)
      _ = (1 / (2 * Real.sqrt tau)) *
          metricTracePair0SAt (I := I) g
            (hessTensorAt (I := I) g F y) := by ring
  rw [lExpGramDeriv_eq]
  change (1 / 2 : ℝ) * Matrix.trace
      (G⁻¹ * (V + V.transpose + 2 • lExpRicci S D T x Z tau)) =
    (1 / (2 * Real.sqrt tau)) *
      metricTracePair0SAt (I := I) g
        (hessTensorAt (I := I) g F y) +
      S.scalar (T - tau) y
  simp only [Matrix.mul_add, Matrix.trace_add,
    Matrix.mul_smul, Matrix.trace_smul]
  rw [htrans, hVel, hTraceRic]
  ring

end DifferentialGeometry.RicciFlow
end
end
public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

private theorem lMinVec_reg_min_of_bdd
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : ℝ) (x : M)
    {Z : TangentSpace I x} {tau : ℝ}
    (hmin : (Z, tau) ∈ lMinDomain S D T x)
    (hbdd : BddBelow {r : ℝ | ∃ alpha : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧
        alpha 0 = x ∧
        alpha (Real.sqrt tau) = lExp S D T x Z tau ∧
        lRegularizedAction S T alpha 0 (Real.sqrt tau) = r})
    (delta : ℝ → M)
    (hdelta : ContMDiff 𝓘(ℝ, ℝ) I 1 delta)
    (hd0 : delta 0 = lRegularizedCurve S D T x Z 0)
    (hdb : delta (Real.sqrt tau) = lRegularizedCurve S D T x Z (Real.sqrt tau)) :
    lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 (Real.sqrt tau) ≤
      lRegularizedAction S T delta 0 (Real.sqrt tau) := by
  have hvec := (mem_lMinDomain S T x Z tau).1 hmin
  have htau : 0 < tau := lMinDomain_pos S T x Z tau hmin
  have hcost :
      lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 (Real.sqrt tau) =
        lRegularizedCostC1 S T 0 (Real.sqrt tau) x (lExp S D T x Z tau) := by
    calc
      lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 (Real.sqrt tau) =
          lLength S T (squareRootReparametrization (lRegularizedCurve S D T x Z)) 0 tau :=
        (lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T (lRegularizedCurve S D T x Z) tau htau.le).symm
      _ = lCost S T x (lExp S D T x Z tau) tau := hvec.2
      _ = lRegularizedCostC1 S T 0 (Real.sqrt tau) x (lExp S D T x Z tau) :=
        lCost_eq_regularity (I := I) S T x (lExp S D T x Z tau) tau htau.le
  rw [hcost]
  exact lRegularizedCostC1_le_bdd (I := I) S T 0 (Real.sqrt tau) x
    (lExp S D T x Z tau) hbdd delta hdelta
    (hd0.trans (lRegularizedCurve_zero S T x Z)) hdb

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem lRayIndex_nonneg_on_of_min
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M) (Z : TangentSpace I x)
    {b : ℝ} (hb : 0 < b)
    (hbdom : b ∈ lRegularizedDomain S D T x Z)
    (hmin : ∀ delta : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
      delta 0 = lRegularizedCurve S D T x Z 0 →
      delta b = lRegularizedCurve S D T x Z b →
      lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 b ≤
        lRegularizedAction S T delta 0 b)
    (Q : ∀ s, TangentSpace I (lRegularizedCurve S D T x Z s))
    {Ω : Set ℝ} (hΩ : IsOpen Ω)
    (hseg : Icc (0 : ℝ) b ⊆ Ω)
    (hQ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
      (fun s : ℝ ↦
        (TotalSpace.mk' E
          (E := (TangentSpace I : M → Type _))
          (lRegularizedCurve S D T x Z s) (Q s) : TangentBundle I M)) Ω)
    (hQ0 : Q 0 = 0) (hQb : Q b = 0) :
    0 ≤ lRegularizedIndex S T (lRegularizedCurve S D T x Z) Q Q 0 b := by
  obtain ⟨rho, a, d, ha, hbd, hrho, hrhoEq,
      _hrhoDeriv, _hrhoDom, hrhoΩ⟩ :=
    exists_lRegularizedDomain_smoothGerm_in S T x Z hb hbdom Ω hΩ hseg
  let alpha : ℝ → M := lRegularizedCurve S D T x Z
  let gamma : ℝ → M := fun s ↦ alpha (rho s)
  let Qg : ∀ s, TangentSpace I (gamma s) := fun s ↦ Q (rho s)
  have hrhoM : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ rho :=
    contMDiff_iff_contDiff.mpr hrho
  have hQg : ContMDiff 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
      (fun s : ℝ ↦
        (TotalSpace.mk' E
          (E := (TangentSpace I : M → Type _))
          (gamma s) (Qg s) : TangentBundle I M)) := by
    rw [← contMDiffOn_univ]
    change ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
      ((fun s : ℝ ↦
        (TotalSpace.mk' E
          (E := (TangentSpace I : M → Type _))
          (lRegularizedCurve S D T x Z s) (Q s) : TangentBundle I M)) ∘ rho) univ
    exact hQ.comp
      ((hrhoM.of_le (by decide :
        (8 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))).contMDiffOn)
      (fun s _hs ↦ hrhoΩ s)
  have hrhoGerm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) :
      rho =ᶠ[𝓝 s] id := by
    filter_upwards [Ioo_mem_nhds
      (ha.trans_le hs.1) (hs.2.trans_lt hbd)] with r hr
    exact hrhoEq ⟨hr.1.le, hr.2.le⟩
  have hgammaGerm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) :
      gamma =ᶠ[𝓝 s] alpha := by
    filter_upwards [hrhoGerm s hs] with r hr
    simp only [gamma, id_eq, hr]
  have hQgGerm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) :
      ∀ᶠ r in 𝓝 s, (Qg r : E) = (Q r : E) := by
    filter_upwards [hrhoGerm s hs] with r hr
    change (Q (rho r) : E) = (Q r : E)
    exact congrArg (fun q : ℝ ↦ (Q q : E))
      (by simpa only [id_eq] using hr)
  have hzero : gamma 0 = alpha 0 :=
    (hgammaGerm 0 ⟨le_rfl, hb.le⟩).self_of_nhds
  have hend : gamma b = alpha b :=
    (hgammaGerm b ⟨hb.le, le_rfl⟩).self_of_nhds
  have haction :
      lRegularizedAction S T gamma 0 b = lRegularizedAction S T alpha 0 b := by
    apply lRegularizedAction_congr (I := I) S T
    intro s hs
    have hs' : s ∈ Ioo (0 : ℝ) b := by
      simpa only [uIoo_of_le hb.le] using hs
    exact (hgammaGerm s ⟨hs'.1.le, hs'.2.le⟩).self_of_nhds
  have hgeoRaw := lRegularizedCurve_isLRegularizedCurveOn (I := I) S hS T x Z hb hbdom
  have hgeo : IsLRegularizedCurveOn S D T gamma (uIcc (0 : ℝ) b) x Z := by
    refine ⟨hzero.trans hgeoRaw.1, ?_, ?_⟩
    · have hvel : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma 0 =
          DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha 0 := by
        unfold DifferentialGeometry.Geometry.Metric.Defs.lVelocity
        rw [(hgammaGerm 0 ⟨le_rfl, hb.le⟩).mfderiv_eq
          (I := 𝓘(ℝ, ℝ)) (I' := I)]
        rfl
      exact hvel.trans hgeoRaw.2.1
    · intro s hs
      have hs' : s ∈ Icc (0 : ℝ) b := by
        simpa only [uIcc_of_le hb.le] using hs
      exact lRegularizedData_congr S T s
        (hgammaGerm s hs') (hgeoRaw.2.2 s hs)
  have hminGamma : ∀ delta : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
      delta 0 = gamma 0 → delta b = gamma b →
      lRegularizedAction S T gamma 0 b ≤ lRegularizedAction S T delta 0 b := by
    intro delta hdelta hd0 hdb
    rw [haction]
    exact hmin delta hdelta (hd0.trans hzero) (hdb.trans hend)
  have hminVar : ∀ f : ℝ → ℝ → M,
      IsSmoothVariation (I := I) f →
      (∀ s, f 0 s = gamma s) →
      (∀ u, f u 0 = gamma 0) →
      (∀ u, f u b = gamma b) →
      IsLocalMin (fun u ↦ lRegularizedAction S T (f u) 0 b) 0 := by
    intro f hf hf0 hfa hfb
    change ∀ᶠ u in 𝓝 0,
      lRegularizedAction S T (f 0) 0 b ≤ lRegularizedAction S T (f u) 0 b
    filter_upwards [] with u
    rw [show f 0 = gamma from funext hf0]
    exact hminGamma (f u)
      (((hf : ContMDiff _ _ _ _).comp
        (contMDiff_const.prodMk contMDiff_id)).of_le (by norm_num))
      (hfa u) (hfb u)
  have hQg0 : Qg 0 = 0 := by
    rw [(hQgGerm 0 ⟨le_rfl, hb.le⟩).self_of_nhds]
    exact hQ0
  have hQgb : Qg b = 0 := by
    rw [(hQgGerm b ⟨hb.le, le_rfl⟩).self_of_nhds]
    exact hQb
  have hnonneg := lRegularizedIndex_nonneg (I := I) S hS T gamma 0 b x Z
    hgeo Qg hQg hQg0 hQgb hminVar
  have hindex :
      lRegularizedIndex S T gamma Qg Qg 0 b =
        lRegularizedIndex S T alpha Q Q 0 b := by
    apply lRegularizedIndex_congr_of_eventuallyEq (I := I) S T Qg Qg Q Q
    · intro s hs
      have hs' : s ∈ Ioo (0 : ℝ) b := by
        simpa only [uIoo_of_le hb.le] using hs
      exact hgammaGerm s ⟨hs'.1.le, hs'.2.le⟩
    · intro s hs
      have hs' : s ∈ Ioo (0 : ℝ) b := by
        simpa only [uIoo_of_le hb.le] using hs
      exact hQgGerm s ⟨hs'.1.le, hs'.2.le⟩
    · intro s hs
      have hs' : s ∈ Ioo (0 : ℝ) b := by
        simpa only [uIoo_of_le hb.le] using hs
      exact hQgGerm s ⟨hs'.1.le, hs'.2.le⟩
  rw [hindex] at hnonneg
  exact hnonneg

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem lActBranch_hess_le_of_min
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M) (Z : TangentSpace I x) (tau : ℝ)
    (hdom : (Z, tau) ∈ lExpPosDom S D T x)
    (hconj : ¬ IsLConjugate S D T x Z tau)
    (hmin : ∀ delta : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
      delta 0 = lRegularizedCurve S D T x Z 0 →
      delta (Real.sqrt tau) = lRegularizedCurve S D T x Z (Real.sqrt tau) →
      lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 (Real.sqrt tau) ≤
        lRegularizedAction S T delta 0 (Real.sqrt tau))
    (V : TangentSpace I (lExp S D T x Z tau))
    (W : ∀ s, TangentSpace I (lRegularizedCurve S D T x Z s))
    {Ω : Set ℝ} (hΩ : IsOpen Ω)
    (hseg : Icc (0 : ℝ) (Real.sqrt tau) ⊆ Ω)
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
      (fun s : ℝ ↦
        (TotalSpace.mk' E
          (E := (TangentSpace I : M → Type _))
          (lRegularizedCurve S D T x Z s) (W s) : TangentBundle I M)) Ω)
    (hW0 : W 0 = 0) (hWb : W (Real.sqrt tau) = V) :
    hessFun (I := I) (S.metric (T - tau))
        (lActBranch S hS T x Z tau hdom hconj)
        (lExp S D T x Z tau) V V ≤
      2 * lRegularizedIndex S T (lRegularizedCurve S D T x Z) W W
        0 (Real.sqrt tau) := by
  have htau : 0 < tau := ((mem_lExpPosDom S T x Z tau).1 hdom).1
  let b : ℝ := Real.sqrt tau
  let alpha : ℝ → M := lRegularizedCurve S D T x Z
  let y : M := lExp S D T x Z tau
  let g := S.metric (T - tau)
  let z : E := Z
  have hb : 0 < b := Real.sqrt_pos.2 htau
  have hbdom : b ∈ lRegularizedDomain S D T x Z :=
    ((mem_lExpPosDom S T x Z tau).1 hdom).2.2
  let hloc : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞
      (fun W : E ↦ lExp S D T x W tau) z :=
    lExp_localDiffeo S hS T x Z tau hdom hconj
  let U : TangentSpace I x := mfderiv I 𝓘(ℝ, E) hloc.localInverse y V
  let J : ∀ s, TangentSpace I (alpha s) := lRegularizedJacobiField S D T x Z U
  let Q : ∀ s, TangentSpace I (alpha s) := fun s ↦ W s - J s
  have hJ0 : J 0 = 0 := lRegularizedJacobi_zero S T x Z U
  have hJb : J b = V := by
    have hright :=
      (hloc.mfderivToContinuousLinearEquiv (by simp)).right_inv V
    change mfderiv 𝓘(ℝ, E) I
      (fun W : E ↦ lExp S D T x W tau) z
        (mfderiv I 𝓘(ℝ, E) hloc.localInverse y V) = V at hright
    change lRegularizedJacobiField S D T x Z U (Real.sqrt tau) = V
    have hJac := lExpJacobi_eq (I := I) (D := D) S T x Z U tau
    change mfderiv 𝓘(ℝ, E) I
      (fun W : E ↦ lExp S D T x W tau) z U =
        lRegularizedJacobiField S D T x Z U (Real.sqrt tau) at hJac
    exact hJac.symm.trans hright
  have hQ0 : Q 0 = 0 := by
    change W 0 - J 0 = 0
    rw [hW0, hJ0, sub_self]
  have hQb : Q b = 0 := by
    change (W b : E) - (J b : E) = (0 : E)
    have hWJ : (W b : E) = (J b : E) := hWb.trans hJb.symm
    exact sub_eq_zero.mpr hWJ
  let O : Set ℝ := Ω ∩ lRegularizedDomain S D T x Z
  have hOopen : IsOpen O := hΩ.inter (lRegularizedDomain_isOpen S T x Z)
  have hOseg : Icc (0 : ℝ) b ⊆ O := by
    intro s hs
    exact ⟨hseg hs, lRegularizedDomain_segment S T x Z hbdom hs.1 hs.2⟩
  have hOuseg : uIcc (0 : ℝ) b ⊆ O := by
    simpa only [uIcc_of_le hb.le] using hOseg
  have hJsm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun s : ℝ ↦
        (TotalSpace.mk' E
          (E := (TangentSpace I : M → Type _))
          (alpha s) (J s) : TangentBundle I M)) O := by
    change ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      ((fun p : E × ℝ ↦
        (TotalSpace.mk' E
          (E := (TangentSpace I : M → Type _))
          (lRegularizedCurve S D T x p.1 p.2)
          (lRegularizedJacobiField S D T x p.1 U p.2) : TangentBundle I M)) ∘
        fun s : ℝ ↦ (z, s)) O
    apply (lRegularizedJacobi_smooth (I := I) S hS T x U).comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    intro s hs
    change s ∈ lRegularizedDomain S D T x Z
    exact hs.2
  have hJ8 := hJsm.of_le (by decide :
    (8 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))
  have hW8 : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
      (fun s : ℝ ↦
        (TotalSpace.mk' E
          (E := (TangentSpace I : M → Type _))
          (alpha s) (W s) : TangentBundle I M)) O :=
    hW.mono inter_subset_left
  have hQ8 : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
      (fun s : ℝ ↦
        (TotalSpace.mk' E
          (E := (TangentSpace I : M → Type _))
          (alpha s) (Q s) : TangentBundle I M)) O := by
    intro s hs
    apply ContMDiffAt.contMDiffWithinAt
    have hWs := (hW8 s hs).contMDiffAt (hOopen.mem_nhds hs)
    have hJs := (hJ8 s hs).contMDiffAt (hOopen.mem_nhds hs)
    rw [Bundle.contMDiffAt_totalSpace_iff] at hWs hJs ⊢
    refine ⟨hWs.1, ?_⟩
    let e := trivializationAt E (TangentSpace I) (alpha s)
    apply (hWs.2.sub hJs.2).congr_of_eventuallyEq
    have he : ∀ᶠ r in 𝓝 s, alpha r ∈ e.baseSet := by
      apply hWs.1.continuousAt
      exact e.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I) (alpha s))
    filter_upwards [he] with r hr
    change (e ⟨alpha r, W r - J r⟩).2 =
      (e ⟨alpha r, W r⟩).2 - (e ⟨alpha r, J r⟩).2
    exact (e.linear ℝ hr).map_sub (W r) (J r)
  have hQQ : 0 ≤ lRegularizedIndex S T alpha Q Q 0 b :=
    lRayIndex_nonneg_on_of_min S hS T x Z hb hbdom
      hmin Q hOopen hOseg hQ8 hQ0 hQb
  have hJ2 := hJ8.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 8)
  have hQ2 := hQ8.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 8)
  have hgeo := lRegularizedCurve_isLRegularizedCurveOn (I := I) S hS T x Z hb hbdom
  have hreg : ∀ s ∈ uIcc (0 : ℝ) b, T - s ^ 2 ∈ D.regular :=
    fun s hs ↦ (hgeo.2.2 s hs).1
  have hJJint := intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiffOn (I := I) S hS T 0 b alpha J J
    hOopen hOuseg hJ2 hJ2 hreg
  have hJQint := intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiffOn (I := I) S hS T 0 b alpha J Q
    hOopen hOuseg hJ2 hQ2 hreg
  have hQQint := intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiffOn (I := I) S hS T 0 b alpha Q Q
    hOopen hOuseg hQ2 hQ2 hreg
  have hAlphaDiff : ∀ s ∈ uIcc (0 : ℝ) b,
      ∀ᶠ r in 𝓝 s, MDifferentiableAt 𝓘(ℝ, ℝ) I alpha r := by
    intro s hs
    filter_upwards [hOopen.mem_nhds (hOuseg hs)] with r hr
    have hsec := (hJ2 r hr).contMDiffAt (hOopen.mem_nhds hr)
    have hbase := (Bundle.contMDiffAt_totalSpace_iff.mp hsec).1
    exact hbase.mdifferentiableAt (by norm_num)
  have hA : ∀ s ∈ uIcc (0 : ℝ) b,
      DifferentiableAt ℝ
        (chartRepAt (I := I) alpha
          (fun r ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha r) s) s := by
    intro s hs
    simpa only [alpha] using (hgeo.2.2 s hs).2.2.1
  have hJac : IsLRegularizedJacobi S T alpha J (uIcc (0 : ℝ) b) := by
    simpa only [alpha, J] using
      lRegularizedCurve_jacobi S hS T x Z U (uIcc (0 : ℝ) b)
        (fun s hs ↦ (hOuseg hs).2)
  have hJdiff : ∀ s ∈ uIcc (0 : ℝ) b,
      DifferentiableAt ℝ (chartRepAt (I := I) alpha J s) s :=
    fun s hs ↦ (hJac s hs).2.1
  have hQdiff : ∀ s ∈ uIcc (0 : ℝ) b,
      DifferentiableAt ℝ (chartRepAt (I := I) alpha Q s) s := by
    intro s hs
    exact ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two (I := I)
      ((hQ2 s (hOuseg hs)).contMDiffAt
        (hOopen.mem_nhds (hOuseg hs)))
  have hJQzero : lRegularizedIndex S T alpha J Q 0 b = 0 := by
    rw [lRegularizedIndex_eq_half_boundary_of_isLRegularizedJacobi (I := I) S hS T alpha J Q 0 b
      hreg hAlphaDiff hA hJac hQdiff hJQint, hQ0, hQb]
    simp
  have hsquare := lRegularizedIndex_add_smul_self (I := I) S T 1 alpha J Q 0 b
    hJdiff hQdiff hJJint hJQint hQQint
  have hfield : (fun s ↦ J s + (1 : ℝ) • Q s) = W := by
    funext s
    dsimp only [Q]
    module
  rw [hfield, hJQzero] at hsquare
  have hJleW : lRegularizedIndex S T alpha J J 0 b ≤
      lRegularizedIndex S T alpha W W 0 b := by
    nlinarith
  have hgreenJJ := lRegularizedIndex_eq_half_boundary_of_isLRegularizedJacobi (I := I) S hS T alpha J J 0 b
    hreg hAlphaDiff hA hJac hJdiff hJJint
  have hJJend : 2 * lRegularizedIndex S T alpha J J 0 b =
      g.inner y (covDerivAlong (I := I) g alpha J b) V := by
    rw [hgreenJJ, hJ0, hJb]
    simp only [map_zero, sub_zero]
    rw [show T - b ^ 2 = T - tau by
      simp only [b, Real.sq_sqrt htau.le],
      show alpha b = y by rfl]
    ring
  have hbranch :
      hessFun (I := I) g
          (lActBranch S hS T x Z tau hdom hconj) y V V =
        g.inner y (covDerivAlong (I := I) g alpha J b) V := by
    simpa only [g, y, alpha, J, U, b, hloc] using
      lActBranch_hess S hS T x Z tau hdom hconj V V
  calc
    hessFun (I := I) (S.metric (T - tau))
        (lActBranch S hS T x Z tau hdom hconj)
        (lExp S D T x Z tau) V V =
      g.inner y (covDerivAlong (I := I) g alpha J b) V := hbranch
    _ = 2 * lRegularizedIndex S T alpha J J 0 b := hJJend.symm
    _ ≤ 2 * lRegularizedIndex S T alpha W W 0 b :=
      mul_le_mul_of_nonneg_left hJleW (by norm_num)
    _ = 2 * lRegularizedIndex S T (lRegularizedCurve S D T x Z) W W
        0 (Real.sqrt tau) := rfl

theorem lActBranch_hess_le_of_bdd
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma tau : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (htau : 0 < tau) (hlt : tau < sigma)
    (hbddTau : BddBelow {r : ℝ | ∃ alpha : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧
        alpha 0 = x ∧
        alpha (Real.sqrt tau) = lExp S D T x Z tau ∧
        lRegularizedAction S T alpha 0 (Real.sqrt tau) = r})
    (hbddSigma : BddBelow {r : ℝ | ∃ alpha : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧
        alpha 0 = x ∧
        alpha (Real.sqrt sigma) = lExp S D T x Z sigma ∧
        lRegularizedAction S T alpha 0 (Real.sqrt sigma) = r}) :
    ∃ hdom : (Z, tau) ∈ lExpPosDom S D T x,
      ∃ hconj : ¬ IsLConjugate S D T x Z tau,
        ∀ (V : TangentSpace I (lExp S D T x Z tau))
          (W : ∀ s, TangentSpace I (lRegularizedCurve S D T x Z s))
          {Ω : Set ℝ},
          IsOpen Ω →
          Icc (0 : ℝ) (Real.sqrt tau) ⊆ Ω →
          ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
            (fun s : ℝ ↦
              (TotalSpace.mk' E
                (E := (TangentSpace I : M → Type _))
                (lRegularizedCurve S D T x Z s) (W s) : TangentBundle I M)) Ω →
          W 0 = 0 → W (Real.sqrt tau) = V →
          hessFun (I := I) (S.metric (T - tau))
              (lActBranch S hS T x Z tau hdom hconj)
              (lExp S D T x Z tau) V V ≤
            2 * lRegularizedIndex S T (lRegularizedCurve S D T x Z) W W
              0 (Real.sqrt tau) := by
  have hminTau : (Z, tau) ∈ lMinDomain S D T x :=
    lMinDomain_down_of_bdd S hS T x Z hmin htau hlt.le hbddTau hbddSigma
  have hdom : (Z, tau) ∈ lExpPosDom S D T x :=
    ((mem_lMinDomain S T x Z tau).1 hminTau).1
  have hconj : ¬ IsLConjugate S D T x Z tau :=
    lMinVec_nconj_lt_of_bdd S hS T x hmin hlt hbddSigma
  refine ⟨hdom, hconj, ?_⟩
  intro V W Ω hΩ hseg hW hW0 hWb
  apply lActBranch_hess_le_of_min S hS T x Z tau hdom hconj
    (fun delta hdelta hd0 hdb ↦
      lMinVec_reg_min_of_bdd S T x hminTau hbddTau
        delta hdelta hd0 hdb)
    V W hΩ hseg hW hW0 hWb

theorem lActBranch_hess_le_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (K T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma tau : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (htau : 0 < tau) (hlt : tau < sigma)
    (hRm : ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric t) z 4
        (S.rm04 t z) ≤ K) :
    ∃ hdom : (Z, tau) ∈ lExpPosDom S D T x,
      ∃ hconj : ¬ IsLConjugate S D T x Z tau,
        ∀ (V : TangentSpace I (lExp S D T x Z tau))
          (W : ∀ s, TangentSpace I (lRegularizedCurve S D T x Z s))
          {Ω : Set ℝ},
          IsOpen Ω →
          Icc (0 : ℝ) (Real.sqrt tau) ⊆ Ω →
          ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
            (fun s : ℝ ↦
              (TotalSpace.mk' E
                (E := (TangentSpace I : M → Type _))
                (lRegularizedCurve S D T x Z s) (W s) : TangentBundle I M)) Ω →
          W 0 = 0 → W (Real.sqrt tau) = V →
          hessFun (I := I) (S.metric (T - tau))
              (lActBranch S hS T x Z tau hdom hconj)
              (lExp S D T x Z tau) V V ≤
            2 * lRegularizedIndex S T (lRegularizedCurve S D T x Z) W W
              0 (Real.sqrt tau) := by
  have hsigma : 0 < sigma := htau.trans hlt
  have hdomSigma : (Z, sigma) ∈ lExpPosDom S D T x :=
    ((mem_lMinDomain S T x Z sigma).1 hmin).1
  have hregSigma : Icc (T - sigma) T ⊆ D.regular := by
    intro t ht
    have hnonneg : 0 ≤ T - t := sub_nonneg.mpr ht.2
    have hback : T - t ≤ sigma := by
      linarith [ht.1]
    have hsqrt : Real.sqrt (T - t) ∈
        Icc (0 : ℝ) (Real.sqrt sigma) :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hback⟩
    have hclock := lExpPosDom_regularity S T x Z hdomSigma hsqrt
    have heq : T - (Real.sqrt (T - t)) ^ 2 = t := by
      rw [Real.sq_sqrt hnonneg]
      ring
    simpa only [heq] using hclock
  have hsub : Icc (T - tau) T ⊆ Icc (T - sigma) T := by
    intro t ht
    exact ⟨(sub_le_sub_left hlt.le T).trans ht.1, ht.2⟩
  have hregTau : Icc (T - tau) T ⊆ D.regular :=
    fun _ ht ↦ hregSigma (hsub ht)
  have hRmTau : ∀ t ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.metric t) z 4
        (S.rm04 t z) ≤ K :=
    fun t ht z ↦ hRm t (hsub ht) z
  apply lActBranch_hess_le_of_bdd S hS T x hmin htau hlt
  · exact lRegularizedCosts_bdd_rm (I := I) S hS K T 0 (Real.sqrt tau)
      le_rfl (Real.sqrt_nonneg tau)
      (by simpa only [Real.sq_sqrt htau.le] using hregTau)
      (by simpa only [Real.sq_sqrt htau.le] using hRmTau)
      x (lExp S D T x Z tau)
  · exact lRegularizedCosts_bdd_rm (I := I) S hS K T 0 (Real.sqrt sigma)
      le_rfl (Real.sqrt_nonneg sigma)
      (by simpa only [Real.sq_sqrt hsigma.le] using hregSigma)
      (by simpa only [Real.sq_sqrt hsigma.le] using hRm)
      x (lExp S D T x Z sigma)

end DifferentialGeometry.RicciFlow
end
end
public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.RicciFlow.Perelman

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

omit [I.Boundaryless] [T2Space M] in
private theorem branch_hess_trace_eq_sum
    (g : SmoothRiemannianMetric I M) (F : M → ℝ) (y : M)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I y)
    (hON : ∀ i j, g.inner y (e i) (e j) =
      if i = j then (1 : ℝ) else 0) :
    metricTracePair0SAt (I := I) g (hessTensorAt (I := I) g F y) =
      ∑ i : Fin (Module.finrank ℝ E), hessFun (I := I) g F y (e i) (e i) := by
  classical
  have hLI : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h := congrArg (fun v : TangentSpace I y ↦ g.inner y (e i) v) hc
    simpa [map_sum, map_smul, smul_eq_mul, hON] using h
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
      Module.finrank ℝ (TangentSpace I y) := by
    rw [Fintype.card_fin]
    rfl
  let B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y) :=
    basisOfLinearIndependentOfCardEqFinrank' e hLI hcard
  have hB (i : Fin (Module.finrank ℝ E)) : B i = e i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' e hLI hcard) i
  have hBON : ∀ i j, g.inner y (B i) (B j) =
      if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [hB i, hB j]
    exact hON i j
  rw [metricTracePair0SAt_eq_sum_basis (I := I) g B _
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g B hBON)
    (hessTensorAt (I := I) g F y)]
  simp [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hessTensorAt_apply, hB]

variable [NeZero (Module.finrank ℝ E)]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lActBranch_trace_le_of_bdd
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma tau : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (htau : 0 < tau) (hlt : tau < sigma)
    (hbddSigma : BddBelow {r : ℝ | ∃ alpha : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧
        alpha 0 = x ∧
        alpha (Real.sqrt sigma) = lExp S D T x Z sigma ∧
        lRegularizedAction S T alpha 0 (Real.sqrt sigma) = r}) :
    ∃ hdom : (Z, tau) ∈ lExpPosDom S D T x,
      ∃ hconj : ¬ IsLConjugate S D T x Z tau,
        metricTracePair0SAt (I := I) (S.metric (T - tau))
            (hessTensorAt (I := I) (S.metric (T - tau))
              (lActBranch S hS T x Z tau hdom hconj)
              (lExp S D T x Z tau)) / (2 * Real.sqrt tau) ≤
          (Module.finrank ℝ E : ℝ) / (2 * tau) -
            S.scalar (T - tau) (lExp S D T x Z tau) -
            lK S T (lRegularizedCurve S D T x Z) (Real.sqrt tau) /
              (2 * tau * Real.sqrt tau) := by
  classical
  obtain ⟨hdom, hconj, hHess⟩ :=
    lActBranch_hess_le_of_bdd S hS T x hmin htau hlt
      (lRegularizedCosts_prefix_bdd_of_min S hS T x Z hmin htau hlt.le hbddSigma)
      hbddSigma
  refine ⟨hdom, hconj, ?_⟩
  let b : ℝ := Real.sqrt tau
  let alpha : ℝ → M := lRegularizedCurve S D T x Z
  let y : M := lExp S D T x Z tau
  let g : SmoothRiemannianMetric I M := S.metric (T - tau)
  let F : M → ℝ := lActBranch S hS T x Z tau hdom hconj
  have hb : 0 < b := Real.sqrt_pos.2 htau
  have hb2 : b ^ 2 = tau := Real.sq_sqrt htau.le
  have hbdom : b ∈ lRegularizedDomain S D T x Z :=
    ((mem_lExpPosDom S T x Z tau).1 hdom).2.2
  obtain ⟨P, Ω, hΩ, hseg, hPsm, hDPΩ, hON⟩ :=
    exists_lRegularizedCurve_adaptedFrame (I := I) S hS T x hb hbdom
  let W : Fin (Module.finrank ℝ E) →
      ∀ s, TangentSpace I (alpha s) :=
    fun i s ↦ (s / b) • P i s
  have hPtwo (i : Fin (Module.finrank ℝ E)) :
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
        (fun s : ℝ ↦
          (TotalSpace.mk' E
            (E := (TangentSpace I : M → Type _))
            (alpha s) (P i s) : TangentBundle I M)) Ω :=
    (hPsm i).of_le (by decide :
      (2 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))
  have hWsm (i : Fin (Module.finrank ℝ E)) :
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
        (fun s : ℝ ↦
          (TotalSpace.mk' E
            (E := (TangentSpace I : M → Type _))
            (alpha s) (W i s) : TangentBundle I M)) Ω := by
    intro s hs
    apply ContMDiffAt.contMDiffWithinAt
    have hsec :=
      ((hPsm i s hs).contMDiffAt (hΩ.mem_nhds hs)).of_le
        (by decide :
          (8 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))
    have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 8
        (fun r : ℝ ↦ r / b) s :=
      (contMDiff_id.div_const b).contMDiffAt
    rw [Bundle.contMDiffAt_totalSpace_iff] at hsec ⊢
    refine ⟨hsec.1, ?_⟩
    let e := trivializationAt E (TangentSpace I) (alpha s)
    apply (hc.smul hsec.2).congr_of_eventuallyEq
    have he : ∀ᶠ r in 𝓝 s, alpha r ∈ e.baseSet := by
      apply hsec.1.continuousAt
      exact e.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I) (alpha s))
    filter_upwards [he] with r hr
    change (e ⟨alpha r, (r / b) • P i r⟩).2 =
      (r / b) • (e ⟨alpha r, P i r⟩).2
    exact (e.linear ℝ hr).map_smul (r / b) (P i r)
  have hPdiff (i : Fin (Module.finrank ℝ E)) (s : ℝ)
      (hs : s ∈ Icc (0 : ℝ) b) :
      DifferentiableAt ℝ (chartRepAt (I := I) alpha (P i) s) s :=
    ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two (I := I)
      ((hPtwo i s (hseg hs)).contMDiffAt
        (hΩ.mem_nhds (hseg hs)))
  have halpha (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) :
      MDifferentiableAt 𝓘(ℝ, ℝ) I alpha s := by
    have hsec := (hPtwo 0 s (hseg hs)).contMDiffAt
      (hΩ.mem_nhds (hseg hs))
    exact (Bundle.contMDiffAt_totalSpace_iff.mp hsec).1.mdifferentiableAt
      (by norm_num)
  have hreg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) :
      T - s ^ 2 ∈ D.regular :=
    lRegularizedDomain_regularity S T x Z
      (lRegularizedDomain_segment S T x Z hbdom hs.1 hs.2)
  have hDP (i : Fin (Module.finrank ℝ E)) (s : ℝ)
      (hs : s ∈ Icc (0 : ℝ) b) :
      covDerivAlong (I := I) (S.metric (T - s ^ 2))
          alpha (P i) s =
        (-2 * s) • ricciSharp (I := I) (S.metric (T - s ^ 2))
          (alpha s) (P i s) :=
    hDPΩ i s (hseg hs)
  have huseg : uIcc (0 : ℝ) b ⊆ Ω := by
    simpa only [uIcc_of_le hb.le] using hseg
  have hIint (i : Fin (Module.finrank ℝ E)) :
      IntervalIntegrable
        (fun s : ℝ ↦ (s / b) ^ 2 *
          lRegularizedIndexIntegrand S T alpha (P i) (P i) s)
        MeasureTheory.volume 0 b := by
    have hi := intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiffOn (I := I) S hS T 0 b alpha
      (P i) (P i) hΩ huseg (hPtwo i) (hPtwo i)
      (fun s hs ↦ hreg s (by
        simpa only [uIcc_of_le hb.le] using hs))
    exact hi.continuousOn_mul
      ((continuous_id.div_const b).pow 2).continuousOn
  have hRint (i : Fin (Module.finrank ℝ E)) :
      IntervalIntegrable
        (fun s : ℝ ↦ (2 * s ^ 2 / b ^ 2) *
          S.ricciAt (T - s ^ 2) (alpha s)
            (vec2 (P i s) (P i s)))
        MeasureTheory.volume 0 b := by
    let A : Set ℝ := Icc (0 : ℝ) b
    have hsec : Continuous (fun u : A ↦
        (TotalSpace.mk' E (alpha u) (P i u) : TangentBundle I M)) :=
      ((hPsm i).continuousOn.mono hseg).domRestrict
    have hbase : Continuous (fun u : A ↦ alpha u) :=
      (FiberBundle.continuous_proj E (TangentSpace I)).comp hsec
    have htime : Continuous (fun u : A ↦ T - (u : ℝ) ^ 2) :=
      continuous_const.sub (continuous_subtype_val.pow 2)
    have heval := hS.ricciCont.eval_continuous
      (P := A) htime
      (fun u ↦ D.regular_subset (hreg u u.2)) hbase
      (v := fun k u ↦ vec2 (P i u) (P i u) k) (by
        intro k
        fin_cases k <;> exact hsec)
    have hric : ContinuousOn
        (fun s : ℝ ↦ S.ricciAt (T - s ^ 2) (alpha s)
          (vec2 (P i s) (P i s))) A := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact heval
    have hc : Continuous (fun s : ℝ ↦ 2 * s ^ 2 / b ^ 2) :=
      (continuous_const.mul (continuous_id.pow 2)).div_const _
    exact (hc.continuousOn.mul hric).intervalIntegrable_of_Icc hb.le
  have hONtau : ∀ i j,
      g.inner y (P i b) (P j b) =
        if i = j then (1 : ℝ) else 0 := by
    intro i j
    have hout := hON i j
    rw [hb2] at hout
    change g.inner y (P i b) (P j b) =
      (if i = j then (1 : ℝ) else 0) at hout
    exact hout
  have hfield (i : Fin (Module.finrank ℝ E)) :
      hessFun (I := I) g F y (P i b) (P i b) ≤
        2 * lRegularizedIndex S T alpha (W i) (W i) 0 b := by
    have hW0 : W i 0 = 0 := by
      simp only [W, zero_div, zero_smul]
    have hWb : W i b = P i b := by
      simp only [W, div_self hb.ne', one_smul]
    exact hHess (P i b) (W i) hΩ hseg (hWsm i) hW0 hWb
  have hsum :
      metricTracePair0SAt (I := I) g (hessTensorAt (I := I) g F y) ≤
        2 * ∑ i : Fin (Module.finrank ℝ E),
          lRegularizedIndex S T alpha (W i) (W i) 0 b := by
    rw [branch_hess_trace_eq_sum g F y (fun i ↦ P i b) hONtau]
    calc
      (∑ i : Fin (Module.finrank ℝ E),
          hessFun (I := I) g F y (P i b) (P i b)) ≤
          ∑ i : Fin (Module.finrank ℝ E),
            2 * lRegularizedIndex S T alpha (W i) (W i) 0 b :=
        Finset.sum_le_sum fun i _hi ↦ hfield i
      _ = 2 * ∑ i : Fin (Module.finrank ℝ E),
          lRegularizedIndex S T alpha (W i) (W i) 0 b := by
        rw [Finset.mul_sum]
  have hindex := lRegularizedIndex_trace_linear_cutoff_zero (I := I) S hS T alpha P b hb
    hreg halpha hPdiff hDP hON hIint hRint
  have htrace := lTraceInt_eq (I := I) S hS T x Z hb hbdom P
    hPdiff hDP hON hIint
  change
    metricTracePair0SAt (I := I) g (hessTensorAt (I := I) g F y) /
        (2 * b) ≤
      (Module.finrank ℝ E : ℝ) / (2 * tau) -
        S.scalar (T - tau) y -
        lK S T alpha b / (2 * tau * b)
  calc
    metricTracePair0SAt (I := I) g (hessTensorAt (I := I) g F y) /
        (2 * b) ≤
        (2 * ∑ i : Fin (Module.finrank ℝ E),
          lRegularizedIndex S T alpha (W i) (W i) 0 b) / (2 * b) :=
      div_le_div_of_nonneg_right hsum (mul_pos (by norm_num) hb).le
    _ = (∑ i : Fin (Module.finrank ℝ E),
        lRegularizedIndex S T alpha (W i) (W i) 0 b) / b := by
      field_simp [hb.ne']
    _ = ((Module.finrank ℝ E : ℝ) / (2 * b) +
        (-b * S.scalar (T - b ^ 2) (alpha b) -
          lK S T alpha b / (2 * b ^ 2))) / b := by
      change
        (∑ i : Fin (Module.finrank ℝ E),
          lRegularizedIndex S T alpha
            (fun s ↦ (s / b) • P i s)
            (fun s ↦ (s / b) • P i s) 0 b) / b = _
      rw [hindex, htrace]
    _ = (Module.finrank ℝ E : ℝ) / (2 * tau) -
        S.scalar (T - tau) y -
        lK S T alpha b / (2 * tau * b) := by
      rw [show T - b ^ 2 = T - tau by rw [hb2],
        show alpha b = y by rfl]
      rw [← hb2]
      field_simp [hb.ne']
      ring

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lActBranch_trace_le_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (K T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma tau : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (htau : 0 < tau) (hlt : tau < sigma)
    (hRm : ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric t) z 4
        (S.rm04 t z) ≤ K) :
    ∃ hdom : (Z, tau) ∈ lExpPosDom S D T x,
      ∃ hconj : ¬ IsLConjugate S D T x Z tau,
        metricTracePair0SAt (I := I) (S.metric (T - tau))
            (hessTensorAt (I := I) (S.metric (T - tau))
              (lActBranch S hS T x Z tau hdom hconj)
              (lExp S D T x Z tau)) / (2 * Real.sqrt tau) ≤
          (Module.finrank ℝ E : ℝ) / (2 * tau) -
            S.scalar (T - tau) (lExp S D T x Z tau) -
            lK S T (lRegularizedCurve S D T x Z) (Real.sqrt tau) /
              (2 * tau * Real.sqrt tau) := by
  apply lActBranch_trace_le_of_bdd S hS T x hmin htau hlt
  have hsigma : 0 < sigma := lMinDomain_pos S T x Z sigma hmin
  have hdom : (Z, sigma) ∈ lExpPosDom S D T x :=
    ((mem_lMinDomain S T x Z sigma).1 hmin).1
  have hreg : Icc (T - sigma) T ⊆ D.regular := by
    intro t ht
    have hnonneg : 0 ≤ T - t := sub_nonneg.mpr ht.2
    have hback : T - t ≤ sigma := by linarith [ht.1]
    have hclock := lExpPosDom_regularity S T x Z hdom
      (show Real.sqrt (T - t) ∈ Icc (0 : ℝ) (Real.sqrt sigma) from
        ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hback⟩)
    rwa [Real.sq_sqrt hnonneg, sub_sub_cancel] at hclock
  exact lRegularizedCosts_bdd_rm (I := I) S hS K T 0 (Real.sqrt sigma)
    le_rfl (Real.sqrt_nonneg sigma)
    (by simpa only [Real.sq_sqrt hsigma.le] using hreg)
    (by simpa only [Real.sq_sqrt hsigma.le] using hRm)
    x (lExp S D T x Z sigma)

end DifferentialGeometry.RicciFlow
end
end
public section

set_option autoImplicit false

noncomputable section

open Filter Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem redLength_ray_K_of_bdd
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma tau : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (htau : 0 < tau) (hsigma : tau < sigma)
    (hbddSigma : BddBelow {r : ℝ | ∃ alpha : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧
        alpha 0 = x ∧
        alpha (Real.sqrt sigma) = lExp S D T x Z sigma ∧
        lRegularizedAction S T alpha 0 (Real.sqrt sigma) = r}) :
    HasDerivAt
      (fun r ↦ redLength S T x (lExp S D T x Z r) r)
      (-lK S T (lRegularizedCurve S D T x Z) (Real.sqrt tau) /
        (2 * tau * Real.sqrt tau)) tau := by
  have hdom : (Z, tau) ∈ lExpPosDom S D T x :=
    lExpPosDom_down S T x Z
      (((mem_lMinDomain S T x Z sigma).1 hmin).1)
      htau hsigma.le
  let z : E := Z
  let alpha : ℝ → M := lRegularizedCurve S D T x Z
  let b : ℝ := Real.sqrt tau
  let c : ℝ := lRegularizedLagrangian S T alpha b / (2 * b)
  have hact :
      HasDerivAt
        (fun r : ℝ ↦ lRegularizedAction S T alpha 0 (Real.sqrt r))
        c tau := by
    let Lz : E →L[ℝ] ℝ :=
      ((S.metric (T - tau)).inner (lExp S D T x Z tau)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha b)).comp
          (mfderiv 𝓘(ℝ, E) I (fun W : E ↦ lExp S D T x W tau) z)
    have hJoint : HasFDerivAt
        (fun p : E × ℝ ↦ lRegularizedAction S T (lRegularizedCurve S D T x p.1) 0 (Real.sqrt p.2))
        (Lz.comp (ContinuousLinearMap.fst ℝ E ℝ) +
          c • ContinuousLinearMap.snd ℝ E ℝ) (z, tau) := by
      exact hasFDerivAt_lRegularizedAction_lRegularizedCurve_sqrt (I := I) S hS T x Z hdom
    have htins : HasFDerivAt (fun r : ℝ ↦ (z, r))
        (ContinuousLinearMap.inr ℝ E ℝ) tau :=
      hasFDerivAt_prodMk_right z tau
    have hout := (hJoint.comp tau htins).hasDerivAt
    apply hout.congr_deriv
    simp
  have hEq :
      (fun r : ℝ ↦ lRegularizedAction S T alpha 0 (Real.sqrt r))
        =ᶠ[𝓝 tau]
      (fun r ↦ lCost S T x (lExp S D T x Z r) r) := by
    filter_upwards
      [eventually_gt_nhds htau, eventually_lt_nhds hsigma]
      with r hrpos hrlt
    have hminr : (Z, r) ∈ lMinDomain S D T x :=
      lMinDomain_down_of_bdd (I := I) S hS T x Z
        hmin hrpos hrlt.le (lRegularizedCosts_prefix_bdd_of_min S hS T x Z hmin hrpos hrlt.le hbddSigma)
        hbddSigma
    have hcost := ((mem_lMinDomain S T x Z r).1 hminr).2
    calc
      lRegularizedAction S T alpha 0 (Real.sqrt r) =
          lLength S T (fun q : ℝ ↦ lExp S D T x Z q) 0 r := by
        change lRegularizedAction S T alpha 0 (Real.sqrt r) =
          lLength S T (squareRootReparametrization alpha) 0 r
        exact (lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T alpha r hrpos.le).symm
      _ = lCost S T x (lExp S D T x Z r) r := hcost
  have hcost := hact.congr_of_eventuallyEq hEq.symm
  have hbpos : 0 < b := Real.sqrt_pos.2 htau
  have hb0 : b ≠ 0 := hbpos.ne'
  have hbsq : b ^ 2 = tau := Real.sq_sqrt htau.le
  have hbdom : b ∈ lRegularizedDomain S D T x Z :=
    ((mem_lExpPosDom S T x Z tau).1 hdom).2.2
  have hcostTau :
      lCost S T x (lExp S D T x Z tau) tau =
        lRegularizedAction S T alpha 0 b := by
    simpa only [b] using hEq.self_of_nhds.symm
  have henergy :
      lK S T alpha b =
        (lRegularizedAction S T alpha 0 b -
          b * lRegularizedLagrangian S T alpha b) / 2 := by
    simpa only [alpha] using
      lK_ray_energy (I := I) S hS T x Z hbpos hbdom
  have hden0 : 2 * b ≠ 0 := mul_ne_zero (by norm_num) hb0
  have hquot := hcost.div
    ((Real.hasDerivAt_sqrt htau.ne').const_mul 2) hden0
  have hderiv :
      (c * (2 * b) -
          lCost S T x (lExp S D T x Z tau) tau *
            (2 * (1 / (2 * b)))) / (2 * b) ^ 2 =
        -lK S T alpha b / (2 * tau * b) := by
    rw [hcostTau, henergy]
    dsimp only [c]
    field_simp [hb0, htau.ne']
    rw [hbsq]
    ring
  have hquot' :
      HasDerivAt
        (fun r : ℝ ↦
          lCost S T x (lExp S D T x Z r) r / (2 * Real.sqrt r))
        (-lK S T alpha b / (2 * tau * b)) tau := by
    apply hquot.congr_deriv
    simpa only [b] using hderiv
  simpa only [redLength, alpha, b] using hquot'

theorem redLength_ray_K_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (K T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma tau : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (htau : 0 < tau) (hsigma : tau < sigma)
    (hRmSigma : ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric t) z 4
        (S.rm04 t z) ≤ K) :
    HasDerivAt
      (fun r ↦ redLength S T x (lExp S D T x Z r) r)
      (-lK S T (lRegularizedCurve S D T x Z) (Real.sqrt tau) /
        (2 * tau * Real.sqrt tau)) tau := by
  apply redLength_ray_K_of_bdd S hS T x hmin htau hsigma
  have hsigma : 0 < sigma := lMinDomain_pos S T x Z sigma hmin
  have hdom : (Z, sigma) ∈ lExpPosDom S D T x :=
    ((mem_lMinDomain S T x Z sigma).1 hmin).1
  have hreg : Icc (T - sigma) T ⊆ D.regular := by
    intro t ht
    have hnonneg : 0 ≤ T - t := sub_nonneg.mpr ht.2
    have hback : T - t ≤ sigma := by linarith [ht.1]
    have hclock := lExpPosDom_regularity S T x Z hdom
      (show Real.sqrt (T - t) ∈ Icc (0 : ℝ) (Real.sqrt sigma) from
        ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hback⟩)
    rwa [Real.sq_sqrt hnonneg, sub_sub_cancel] at hclock
  exact lRegularizedCosts_bdd_rm (I := I) S hS K T 0 (Real.sqrt sigma)
    le_rfl (Real.sqrt_nonneg sigma)
    (by simpa only [Real.sq_sqrt hsigma.le] using hreg)
    (by simpa only [Real.sq_sqrt hsigma.le] using hRmSigma)
    x (lExp S D T x Z sigma)

end DifferentialGeometry.RicciFlow
end
end

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

private theorem regularized_costs_bdd_of_min_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (K T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (hRm : ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric t) z 4
        (S.rm04 t z) ≤ K) :
    BddBelow {r : ℝ | ∃ alpha : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧
        alpha 0 = x ∧
        alpha (Real.sqrt sigma) = lExp S D T x Z sigma ∧
        lRegularizedAction S T alpha 0 (Real.sqrt sigma) = r} := by
  have hsigma : 0 < sigma := lMinDomain_pos S T x Z sigma hmin
  have hdom : (Z, sigma) ∈ lExpPosDom S D T x :=
    ((mem_lMinDomain S T x Z sigma).1 hmin).1
  have hreg : Icc (T - sigma) T ⊆ D.regular := by
    intro t ht
    have hnonneg : 0 ≤ T - t := sub_nonneg.mpr ht.2
    have hback : T - t ≤ sigma := by linarith [ht.1]
    have hclock := lExpPosDom_regularity S T x Z hdom
      (show Real.sqrt (T - t) ∈ Icc (0 : ℝ) (Real.sqrt sigma) from
        ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hback⟩)
    rwa [Real.sq_sqrt hnonneg, sub_sub_cancel] at hclock
  exact lRegularizedCosts_bdd_rm (I := I) S hS K T 0 (Real.sqrt sigma)
    le_rfl (Real.sqrt_nonneg sigma)
    (by simpa only [Real.sq_sqrt hsigma.le] using hreg)
    (by simpa only [Real.sq_sqrt hsigma.le] using hRm)
    x (lExp S D T x Z sigma)

theorem lRedLog_hasDeriv_of_bdd
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma tau : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (htau : 0 < tau) (hlt : tau < sigma)
    (hbddSigma : BddBelow {r : ℝ | ∃ alpha : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧
        alpha 0 = x ∧
        alpha (Real.sqrt sigma) = lExp S D T x Z sigma ∧
        lRegularizedAction S T alpha 0 (Real.sqrt sigma) = r}) :
    HasDerivAt (lRedLog S D T x Z)
      ((1 / 2 : ℝ) * Matrix.trace
          ((lExpGram S D T x Z tau)⁻¹ * lExpGramDeriv S D T x Z tau) +
        lK S T (lRegularizedCurve S D T x Z) (Real.sqrt tau) /
          (2 * tau * Real.sqrt tau) -
        (Module.finrank ℝ E : ℝ) / (2 * tau)) tau := by
  have hdom : (Z, tau) ∈ lExpPosDom S D T x :=
    lExpPosDom_down S T x Z
      (((mem_lMinDomain S T x Z sigma).1 hmin).1)
      htau hlt.le
  have hnconj : ¬ IsLConjugate S D T x Z tau :=
    lMinVec_nconj_lt_of_bdd (I := I) S hS T x hmin hlt hbddSigma
  have hJ :=
    lExpJac_log_hasDeriv_of_nonconj
      (I := I) S hS T x Z tau hdom hnconj
  have hL :=
    redLength_ray_K_of_bdd (I := I) S hS T x hmin htau hlt hbddSigma
  let n2 : ℝ := (Module.finrank ℝ E : ℝ) / 2
  have htlog :
      HasDerivAt (fun r : ℝ ↦ n2 * Real.log r)
        (n2 * tau⁻¹) tau :=
    (Real.hasDerivAt_log htau.ne').const_mul n2
  have hout :=
    ((hJ.sub hL).sub htlog).sub_const
      (n2 * Real.log (4 * Real.pi))
  change HasDerivAt (lRedLog S D T x Z) _ tau at hout
  apply hout.congr_deriv
  dsimp only [n2]
  field_simp [htau.ne', (Real.sqrt_pos.2 htau).ne']
  ring

theorem lRedJac_hasDeriv_of_bdd
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma tau : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (htau : 0 < tau) (hlt : tau < sigma)
    (hbddSigma : BddBelow {r : ℝ | ∃ alpha : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧
        alpha 0 = x ∧
        alpha (Real.sqrt sigma) = lExp S D T x Z sigma ∧
        lRegularizedAction S T alpha 0 (Real.sqrt sigma) = r}) :
    HasDerivAt (lReducedJacobian S D T x Z)
      (lReducedJacobian S D T x Z tau *
        ((1 / 2 : ℝ) * Matrix.trace
            ((lExpGram S D T x Z tau)⁻¹ * lExpGramDeriv S D T x Z tau) +
          lK S T (lRegularizedCurve S D T x Z) (Real.sqrt tau) /
            (2 * tau * Real.sqrt tau) -
          (Module.finrank ℝ E : ℝ) / (2 * tau))) tau := by
  exact (lRedLog_hasDeriv_of_bdd
      (I := I) S hS T x hmin htau hlt hbddSigma).exp

theorem lRedLog_hasDeriv_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (K T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma tau : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (htau : 0 < tau) (hlt : tau < sigma)
    (hRm : ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric t) z 4
        (S.rm04 t z) ≤ K) :
    HasDerivAt (lRedLog S D T x Z)
      ((1 / 2 : ℝ) * Matrix.trace
          ((lExpGram S D T x Z tau)⁻¹ * lExpGramDeriv S D T x Z tau) +
        lK S T (lRegularizedCurve S D T x Z) (Real.sqrt tau) /
          (2 * tau * Real.sqrt tau) -
        (Module.finrank ℝ E : ℝ) / (2 * tau)) tau := by
  exact lRedLog_hasDeriv_of_bdd S hS T x hmin htau hlt
    (regularized_costs_bdd_of_min_rm S hS K T x hmin hRm)

theorem lRedJac_hasDeriv_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (K T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma tau : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (htau : 0 < tau) (hlt : tau < sigma)
    (hRm : ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric t) z 4
        (S.rm04 t z) ≤ K) :
    HasDerivAt (lReducedJacobian S D T x Z)
      (lReducedJacobian S D T x Z tau *
        ((1 / 2 : ℝ) * Matrix.trace
            ((lExpGram S D T x Z tau)⁻¹ * lExpGramDeriv S D T x Z tau) +
          lK S T (lRegularizedCurve S D T x Z) (Real.sqrt tau) /
            (2 * tau * Real.sqrt tau) -
          (Module.finrank ℝ E : ℝ) / (2 * tau))) tau := by
  exact lRedJac_hasDeriv_of_bdd S hS T x hmin htau hlt
    (regularized_costs_bdd_of_min_rm S hS K T x hmin hRm)

variable [NeZero (Module.finrank ℝ E)]

theorem lRedLog_deriv_nonpos_of_bdd
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma tau : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (htau : 0 < tau) (hlt : tau < sigma)
    (hbddSigma : BddBelow {r : ℝ | ∃ alpha : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧
        alpha 0 = x ∧
        alpha (Real.sqrt sigma) = lExp S D T x Z sigma ∧
        lRegularizedAction S T alpha 0 (Real.sqrt sigma) = r}) :
    deriv (lRedLog S D T x Z) tau ≤ 0 := by
  rw [(lRedLog_hasDeriv_of_bdd
    (I := I) S hS T x hmin htau hlt hbddSigma).deriv]
  obtain ⟨hdom, hnconj, hbound⟩ :=
    lActBranch_trace_le_of_bdd (I := I) S hS T x hmin htau hlt
      hbddSigma
  have htrace :=
    lExpTrace_eq_branch (I := I) S hS T x Z tau hdom hnconj
  rw [htrace]
  let A : ℝ :=
    metricTracePair0SAt (I := I) (S.metric (T - tau))
      (hessTensorAt (I := I) (S.metric (T - tau))
        (lActBranch S hS T x Z tau hdom hnconj)
        (lExp S D T x Z tau))
  change A / (2 * Real.sqrt tau) ≤
    (Module.finrank ℝ E : ℝ) / (2 * tau) -
      S.scalar (T - tau) (lExp S D T x Z tau) -
      lK S T (lRegularizedCurve S D T x Z) (Real.sqrt tau) /
        (2 * tau * Real.sqrt tau) at hbound
  change (1 / (2 * Real.sqrt tau)) * A +
      S.scalar (T - tau) (lExp S D T x Z tau) +
      lK S T (lRegularizedCurve S D T x Z) (Real.sqrt tau) /
        (2 * tau * Real.sqrt tau) -
      (Module.finrank ℝ E : ℝ) / (2 * tau) ≤ 0
  have hfrac :
      (1 / (2 * Real.sqrt tau)) * A =
        A / (2 * Real.sqrt tau) := by ring
  rw [hfrac]
  linarith only [hbound]

theorem lRedJac_deriv_nonpos_of_bdd
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma tau : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (htau : 0 < tau) (hlt : tau < sigma)
    (hbddSigma : BddBelow {r : ℝ | ∃ alpha : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧
        alpha 0 = x ∧
        alpha (Real.sqrt sigma) = lExp S D T x Z sigma ∧
        lRegularizedAction S T alpha 0 (Real.sqrt sigma) = r}) :
    deriv (lReducedJacobian S D T x Z) tau ≤ 0 := by
  have hlog :=
    lRedLog_deriv_nonpos_of_bdd
      (I := I) S hS T x hmin htau hlt hbddSigma
  rw [(lRedLog_hasDeriv_of_bdd
    (I := I) S hS T x hmin htau hlt hbddSigma).deriv] at hlog
  rw [(lRedJac_hasDeriv_of_bdd
    (I := I) S hS T x hmin htau hlt hbddSigma).deriv]
  have hpos : 0 ≤ lReducedJacobian S D T x Z tau := by
    exact (Real.exp_pos _).le
  exact mul_nonpos_of_nonneg_of_nonpos hpos hlog

theorem lRedJac_antitoneOn_of_bdd
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (hbddSigma : BddBelow {r : ℝ | ∃ alpha : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧
        alpha 0 = x ∧
        alpha (Real.sqrt sigma) = lExp S D T x Z sigma ∧
        lRegularizedAction S T alpha 0 (Real.sqrt sigma) = r}) :
    AntitoneOn (lReducedJacobian S D T x Z) (Ioo (0 : ℝ) sigma) := by
  have hdiff :
      DifferentiableOn ℝ (lReducedJacobian S D T x Z) (Ioo (0 : ℝ) sigma) := by
    intro tau htau
    exact (lRedJac_hasDeriv_of_bdd
      (I := I) S hS T x hmin htau.1 htau.2 hbddSigma).differentiableAt.differentiableWithinAt
  apply antitoneOn_of_deriv_nonpos
    (convex_Ioo (0 : ℝ) sigma) hdiff.continuousOn
  · exact hdiff.mono interior_subset
  · intro tau htau
    have htau' : tau ∈ Ioo (0 : ℝ) sigma := interior_subset htau
    exact lRedJac_deriv_nonpos_of_bdd
      (I := I) S hS T x hmin htau'.1 htau'.2 hbddSigma

theorem lRedLog_deriv_nonpos_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (K T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma tau : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (htau : 0 < tau) (hlt : tau < sigma)
    (hRm : ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric t) z 4
        (S.rm04 t z) ≤ K) :
    deriv (lRedLog S D T x Z) tau ≤ 0 := by
  exact lRedLog_deriv_nonpos_of_bdd S hS T x hmin htau hlt
    (regularized_costs_bdd_of_min_rm S hS K T x hmin hRm)

theorem lRedJac_deriv_nonpos_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (K T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma tau : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (htau : 0 < tau) (hlt : tau < sigma)
    (hRm : ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric t) z 4
        (S.rm04 t z) ≤ K) :
    deriv (lReducedJacobian S D T x Z) tau ≤ 0 := by
  exact lRedJac_deriv_nonpos_of_bdd S hS T x hmin htau hlt
    (regularized_costs_bdd_of_min_rm S hS K T x hmin hRm)

theorem lRedJac_antitoneOn_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (K T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (hRm : ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric t) z 4
        (S.rm04 t z) ≤ K) :
    AntitoneOn (lReducedJacobian S D T x Z) (Ioo (0 : ℝ) sigma) := by
  exact lRedJac_antitoneOn_of_bdd S hS T x hmin
    (regularized_costs_bdd_of_min_rm S hS K T x hmin hRm)

end DifferentialGeometry.RicciFlow
