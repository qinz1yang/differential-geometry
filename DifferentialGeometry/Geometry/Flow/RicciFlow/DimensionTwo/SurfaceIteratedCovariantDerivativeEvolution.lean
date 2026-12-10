module

public import DifferentialGeometry.Geometry.Operator.RoughLaplacian.Commutator
public import DifferentialGeometry.Geometry.Operator.RoughLaplacian.SurfaceCommutator
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceFlowCovariantTimeDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceFlowHessianTimeDerivative
public import DifferentialGeometry.Geometry.Connection.MetricTrace.IteratedCovariantControl

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Connection.MetricTrace
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {T : ℝ} {hT : 0 < T}

local notation "TF " k => Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
  (n := (∞ : WithTop ℕ∞)) k

def errField (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (A e₀ : ℝ → TF 2) : (q : ℕ) → ℝ → TF (2 + q)
  | 0 => e₀
  | q + 1 => fun t =>
    covStep (S.metric t) (2 + q) (errField S A e₀ q t) -
      gammaField (S.metric t) (scalarSmoothOfSolution S t) (2 + q)
        (iterCov (S.metric t) 2 (A t) q) -
      lapCommField (S.metric t) (2 + q) (iterCov (S.metric t) 2 (A t) q)

theorem surfaceFlow_slotVariation_eq_gammaField (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    {t : ℝ} (ht : t ∈ Ioo 0 T) {k : ℕ} (B : TF k) (x : M) (w : TangentSpace I x)
    (v : Fin k → TangentSpace I x) :
    ∑ i, B x (Function.update v i (leviCivitaVariation S.metric t x (v i) w)) =
      gammaField (S.metric t) (scalarSmoothOfSolution S t) k B x (Fin.cons w v) :=
  slotVariation_eq_gammaField (S.metric t) (scalarSmoothOfSolution S t) B x
    (fun a b => leviCivitaVariation S.metric t x a b) (fun a b z =>
      surfaceFlow_leviCivitaVariation_pair hdim S hS ht x b a z) w v

theorem flow_iterCov_hasDerivAt (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (A e₀ : ℝ → TF 2)
    (hreg : ∀ (q : ℕ) (V : Fin (2 + q) →
        ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => iterCov (S.metric p.1) 2 (A p.1) q p.2 (fun i => V i p.2))
        (Ioo 0 T ×ˢ univ))
    (h0 : ∀ t ∈ Ioo 0 T, ∀ x (v : Fin 2 → TangentSpace I x),
      HasDerivAt (fun s => A s x v) ((lapField (S.metric t) 2 (A t) + e₀ t) x v) t) :
    ∀ (q : ℕ), ∀ t ∈ Ioo 0 T, ∀ x (v : Fin (2 + q) → TangentSpace I x),
      HasDerivAt (fun s => iterCov (S.metric s) 2 (A s) q x v)
        ((lapField (S.metric t) (2 + q) (iterCov (S.metric t) 2 (A t) q) +
          errField S A e₀ q t) x v) t := by
  intro q
  induction q with
  | zero => exact h0
  | succ q ih =>
    intro t ht x v
    have h := flow_covStep_hasDerivAt S hS (fun s => iterCov (S.metric s) 2 (A s) q)
      (fun s => lapField (S.metric s) (2 + q) (iterCov (S.metric s) 2 (A s) q) +
        errField S A e₀ q s) (hreg q) ih ht x (v 0) (Fin.tail v)
    rw [Fin.cons_self_tail] at h
    refine h.congr_deriv ?_
    rw [covStep_add, ContMDiffSection.coe_add, Pi.add_apply, add_apply,
      surfaceFlow_slotVariation_eq_gammaField hdim S hS ht, Fin.cons_self_tail]
    have hlap := lapField_covStep (S.metric t) (iterCov (S.metric t) 2 (A t) q)
    have e1 : lapField (S.metric t) (2 + (q + 1)) (iterCov (S.metric t) 2 (A t)
        (q + 1)) = lapField (S.metric t) (2 + q + 1)
          (covStep (S.metric t) (2 + q) (iterCov (S.metric t) 2 (A t) q)) := rfl
    rw [e1, hlap]
    change _ = (covStep (S.metric t) (2 + q) (lapField (S.metric t) (2 + q)
        (iterCov (S.metric t) 2 (A t) q)) +
      lapCommField (S.metric t) (2 + q) (iterCov (S.metric t) 2 (A t) q) +
      (covStep (S.metric t) (2 + q) (errField S A e₀ q t) -
        gammaField (S.metric t) (scalarSmoothOfSolution S t) (2 + q)
          (iterCov (S.metric t) 2 (A t) q) -
        lapCommField (S.metric t) (2 + q) (iterCov (S.metric t) 2 (A t) q))) x v
    simp only [ContMDiffSection.coe_add, ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply,
      add_apply, TensorField.Tensor0SSpace.sub_apply]
    ring

namespace IterCovCtl

variable {g : ℝ → SmoothRiemannianMetric I M} {ρ : ℝ → ℝ} {J : Set ℝ} {U : ℕ → ℝ → M → ℝ}

theorem scalarField_ctl (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {J : Set ℝ}
    {Tst : ℝ} (hJ : ∀ t ∈ J, 0 < Tst - t)
    (hshi : ∀ p : ℕ, ∃ B : ℝ, ∀ t ∈ J, ∀ x,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric t) x (4 + p)
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (S.metric t) 4
            (metricRm04 (S.metric t)) p x) ≤
        B * (Tst - t) ^ (-(2 + p : ℝ))) :
    IterCovCtl (fun t => S.metric t) (fun t => 2 * (Tst - t)) J (fun _ _ _ => (1 : ℝ)) 2 0
      (fun t => Tensor0SField.fromScalarField (∞ : WithTop ℕ∞) (S.scalar t)
        (scalarSmoothOfSolution S t)) := by
  have hρ : ∀ t ∈ J, 0 ≤ 2 * (Tst - t) := fun t ht => by linarith [hJ t ht]
  have h := ((((ctl hJ hshi).domDomCongr
    (TensorNabla.Naturality.frontExtendEquiv (swapFirstTwo 1) : Fin 4 ≃ Fin 4)).trace hρ (s := 2)).trace hρ (s := 0)).smul (-1)
  refine h.congr fun t _ => ?_
  exact (fromScalarField_eq_neg_trace_rm04 hdim (S.metric t)
    (scalarSmoothOfSolution S t)).symm

theorem gradField_ctl (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {J : Set ℝ}
    {Tst : ℝ} (hJ : ∀ t ∈ J, 0 < Tst - t)
    (hshi : ∀ p : ℕ, ∃ B : ℝ, ∀ t ∈ J, ∀ x,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric t) x (4 + p)
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (S.metric t) 4
            (metricRm04 (S.metric t)) p x) ≤
        B * (Tst - t) ^ (-(2 + p : ℝ))) :
    IterCovCtl (fun t => S.metric t) (fun t => 2 * (Tst - t)) J (fun _ _ _ => (1 : ℝ)) 3 0
      (fun t => gradField (S.metric t) (scalarSmoothOfSolution S t)) :=
  (scalarField_ctl hdim S hJ hshi).cov.one_m.congr fun _ _ => rfl

section Flow

variable {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {J : Set ℝ}
  {Tst : ℝ} {U : ℕ → ℝ → M → ℝ}

theorem gammaField_ctl (hdim : Module.finrank ℝ E = 2) (hJ : ∀ t ∈ J, 0 < Tst - t)
    (hshi : ∀ p : ℕ, ∃ B : ℝ, ∀ t ∈ J, ∀ x,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric t) x (4 + p)
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (S.metric t) 4
            (metricRm04 (S.metric t)) p x) ≤
        B * (Tst - t) ^ (-(2 + p : ℝ)))
    (hU0 : ∀ n t x, 0 ≤ U n t x) (hUm : ∀ n t x, U n t x ≤ U (n + 1) t x)
    {w m k : ℕ} {B : ℝ → TF k}
    (hB : IterCovCtl (fun t => S.metric t) (fun t => 2 * (Tst - t)) J U w m B) :
    IterCovCtl (fun t => S.metric t) (fun t => 2 * (Tst - t)) J U (3 + w) m
      (fun t => gammaField (S.metric t) (scalarSmoothOfSolution S t) k (B t)) := by
  have hρ : ∀ t ∈ J, 0 ≤ 2 * (Tst - t) := fun t ht => by linarith [hJ t ht]
  have hd := gradField_ctl hdim S hJ hshi
  have hP := hd.product hρ hU0 hUm hB
  have hgd := (metricTensorField_ctl (g := fun t => S.metric t)
    (ρ := fun t => 2 * (Tst - t)) (J := J)).product hρ (fun _ _ _ => zero_le_one)
      (fun _ _ _ => le_rfl) hd
  have hQ := (hgd.product hρ hU0 hUm hB).congr_w (show 0 + 3 + w = 3 + w by omega)
  have hsum := IterCovCtl.sum hρ (Finset.univ : Finset (Fin k)) (A := fun i t =>
      Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (finCongr (Nat.add_comm 1 k))
          (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞)
            (gradField (S.metric t) (scalarSmoothOfSolution S t)) (B t)) +
        Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (gammaPermB i)
          (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞)
            (gradField (S.metric t) (scalarSmoothOfSolution S t)) (B t)) -
        metricTraceFirstTwoField (S.metric t)
          (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (gammaPermC i)
            (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞)
              (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (MetricCompatibility.Tensor.metricTensorField (S.metric t))
                (gradField (S.metric t) (scalarSmoothOfSolution S t))) (B t))))
    (fun i _ => ((hP.domDomCongr _).add hρ (hP.domDomCongr _)).sub hρ
      ((hQ.domDomCongr (gammaPermC i)).trace hρ (s := k + 1)))
  exact (hsum.smul (-(1 / 2 : ℝ))).congr fun _ _ => rfl

theorem ricciSwap_ctl (hdim : Module.finrank ℝ E = 2) (hJ : ∀ t ∈ J, 0 < Tst - t)
    (hshi : ∀ p : ℕ, ∃ B : ℝ, ∀ t ∈ J, ∀ x,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric t) x (4 + p)
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (S.metric t) 4
            (metricRm04 (S.metric t)) p x) ≤
        B * (Tst - t) ^ (-(2 + p : ℝ)))
    (hU0 : ∀ n t x, 0 ≤ U n t x) (hUm : ∀ n t x, U n t x ≤ U (n + 1) t x)
    {w m k : ℕ} {B : ℝ → TF k}
    (hB : IterCovCtl (fun t => S.metric t) (fun t => 2 * (Tst - t)) J U w m B) :
    IterCovCtl (fun t => S.metric t) (fun t => 2 * (Tst - t)) J U (2 + w) m
      (fun t => ricciSwapField (S.metric t) k (B t)) := by
  have hρ : ∀ t ∈ J, 0 ≤ 2 * (Tst - t) := fun t ht => by linarith [hJ t ht]
  have hP := ((metricTensorField_ctl (g := fun t => S.metric t)
    (ρ := fun t => 2 * (Tst - t)) (J := J)).product hρ hU0 hUm hB).congr_w
      (show 0 + w = w by omega)
  have hsum := IterCovCtl.sum hρ (Finset.univ : Finset (Fin k)) (A := fun q t =>
      Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (curvSwapPermX q)
          (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (MetricCompatibility.Tensor.metricTensorField (S.metric t)) (B t)) -
        Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (curvSwapPermY q)
          (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (MetricCompatibility.Tensor.metricTensorField (S.metric t)) (B t)))
    (fun q _ => (hP.domDomCongr _).sub hρ (hP.domDomCongr _))
  have hc := (scalarField_ctl hdim S hJ hshi).smulByFun hρ hU0 hUm
    (fun t => S.scalar t) (fun t => scalarSmoothOfSolution S t) (hsum.smul (-(1 / 2 : ℝ)))
  refine hc.congr fun t _ => ?_
  exact (ricciSwapField_eq_of_finrank_two hdim (S.metric t)
    (scalarSmoothOfSolution S t) (B t)).symm

theorem lapComm_ctl (hdim : Module.finrank ℝ E = 2) (hJ : ∀ t ∈ J, 0 < Tst - t)
    (hshi : ∀ p : ℕ, ∃ B : ℝ, ∀ t ∈ J, ∀ x,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric t) x (4 + p)
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (S.metric t) 4
            (metricRm04 (S.metric t)) p x) ≤
        B * (Tst - t) ^ (-(2 + p : ℝ)))
    (hU0 : ∀ n t x, 0 ≤ U n t x) (hUm : ∀ n t x, U n t x ≤ U (n + 1) t x)
    {w m k : ℕ} {B : ℝ → TF k}
    (hB : IterCovCtl (fun t => S.metric t) (fun t => 2 * (Tst - t)) J U w m B) :
    IterCovCtl (fun t => S.metric t) (fun t => 2 * (Tst - t)) J U (w + 3) (m + 1)
      (fun t => lapCommField (S.metric t) k (B t)) := by
  have hρ : ∀ t ∈ J, 0 ≤ 2 * (Tst - t) := fun t ht => by linarith [hJ t ht]
  have h1 := ((ricciSwap_ctl hdim hJ hshi hU0 hUm hB).cov.trace hρ (s := k + 1)).congr_w
    (show 2 + w + 1 = w + 3 by omega)
  have h2 := (((ricciSwap_ctl hdim hJ hshi hU0 hUm hB.cov).domDomCongr
    (TensorNabla.Naturality.frontExtendEquiv (swapFirstTwo k))).trace hρ (s := k + 1)).congr_w
      (show 2 + (w + 1) = w + 3 by omega)
  exact (h1.add hρ h2).congr fun _ _ => rfl

theorem errField_ctl (hdim : Module.finrank ℝ E = 2) (hJ : ∀ t ∈ J, 0 < Tst - t)
    (hshi : ∀ p : ℕ, ∃ B : ℝ, ∀ t ∈ J, ∀ x,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S.metric t) x (4 + p)
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (S.metric t) 4
            (metricRm04 (S.metric t)) p x) ≤
        B * (Tst - t) ^ (-(2 + p : ℝ)))
    (hU0 : ∀ n t x, 0 ≤ U n t x) (hUm : ∀ n t x, U n t x ≤ U (n + 1) t x)
    {A e₀ : ℝ → TF 2}
    (hA : IterCovCtl (fun t => S.metric t) (fun t => 2 * (Tst - t)) J U 2 0 A)
    (he : IterCovCtl (fun t => S.metric t) (fun t => 2 * (Tst - t)) J U 4 0 e₀) :
    ∀ q : ℕ, IterCovCtl (fun t => S.metric t) (fun t => 2 * (Tst - t)) J U (q + 4) q
      (errField S A e₀ q)
  | 0 => he
  | q + 1 => by
    have hρ : ∀ t ∈ J, 0 ≤ 2 * (Tst - t) := fun t ht => by linarith [hJ t ht]
    have hq := errField_ctl hdim hJ hshi hU0 hUm hA he q
    have hAq := hA.iter q
    have h1 := hq.cov.congr_w (show q + 4 + 1 = q + 1 + 4 by omega)
    have h2 := ((gammaField_ctl hdim hJ hshi hU0 hUm hAq).mono_m hU0 hUm
      (show 0 + q ≤ q + 1 by omega)).congr_w (show 3 + (2 + q) = q + 1 + 4 by omega)
    have h3 := ((lapComm_ctl hdim hJ hshi hU0 hUm hAq).mono_m hU0 hUm
      (show 0 + q + 1 ≤ q + 1 by omega)).congr_w (show 2 + q + 3 = q + 1 + 4 by omega)
    exact ((h1.sub hρ h2).sub hρ h3).congr fun _ _ => rfl

end Flow

end IterCovCtl

end DifferentialGeometry.Geometry
