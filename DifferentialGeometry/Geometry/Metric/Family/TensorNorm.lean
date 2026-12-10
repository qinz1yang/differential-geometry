module

public import Mathlib.Topology.Instances.Matrix
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
public import DifferentialGeometry.Geometry.Coordinates.Frame.Coordinate
public import DifferentialGeometry.Geometry.Metric.Family.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import DifferentialGeometry.Geometry.TensorField.Coordinates.BasisEvaluation

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open DifferentialGeometry.Geometry.Metric.Coordinates
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Geometry.Metric.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem continuous_normSq0S_family
    {s : Nat} {K : Set Real}
    (g : Real → SmoothRiemannianMetric I M)
    (A : (t : Real) → (x : M) → TensorField.Tensor0SSpace s I x)
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 K
      (fun t x => MetricCompatibility.Tensor.metricTensorField (I := I) (g t) x))
    (hA : tensor0SFamilyContinuousOnSet (I := I) (M := M) s K A) :
    Continuous
      (fun q : {t : Real // t ∈ K} × M ↦
        TensorInner.FiberMetric.normSq0S (I := I) (g q.1.1) q.2 s (A q.1.1 q.2)) := by
  classical
  unfold tensor0SFamilyContinuousOnSet at hA
  rw [continuous_iff_continuousAt] at hA ⊢
  intro q₀
  let e := trivializationAt E (TangentSpace I : M → Type _) q₀.2
  let b : Module.Basis (Fin (Module.finrank Real E)) Real E := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E
  have hx₀ : q₀.2 ∈ e.baseSet := by
    simpa only [e] using
      mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) q₀.2
  let Gm : ({t : Real // t ∈ K} × M) →
      Matrix (Fin (Module.finrank Real E)) (Fin (Module.finrank Real E)) Real :=
    fun q ↦ DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g q.1.1) q₀.2 q.2
  have hopen : {q : {t : Real // t ∈ K} × M | q.2 ∈ e.baseSet} ∈ nhds q₀ := by
    exact (e.open_baseSet.preimage continuous_snd).mem_nhds hx₀
  have hGmEnt : ∀ i j : Fin (Module.finrank Real E),
      ContinuousAt (fun q ↦ Gm q i j) q₀ := by
    intro i j
    have hcoord := (show Continuous _ from hg).continuousAt (x := q₀)
    rw [FiberBundle.continuousAt_totalSpace] at hcoord
    let idx : Fin 2 → Fin (Module.finrank ℝ E) := ![i, j]
    have hval := continuousAt_pi.1
      ((TensorField.Coordinates.eval0SContinuousLinearEquiv (E := E) 2).continuous.continuousAt.comp hcoord.2) idx
    convert hval using 1
    funext q
    dsimp only [Function.comp_apply]
    rw [TensorField.Coordinates.eval0SContinuousLinearEquiv_apply]
    change _ = MetricCompatibility.Tensor.metricTensorField (I := I) (g q.1.1) q.2
      (fun k : Fin 2 => e.symmL ℝ q.2 (b (idx k)))
    rw [MetricCompatibility.Tensor.metricTensorField_apply]
    rfl
  have hGmc : ContinuousAt Gm q₀ :=
    continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ hGmEnt i j
  have hdetne : (Gm q₀).det ≠ 0 := by
    exact ne_of_gt
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (I := I) (g q₀.1.1) q₀.2 hx₀)
  have hGinvc : ContinuousAt (fun q ↦ (Gm q)⁻¹) q₀ := by
    exact (continuousAt_matrix_inv (Gm q₀) (by
      have heq : (Ring.inverse : ℝ → ℝ) = Inv.inv := by
        funext a
        exact Ring.inverse_eq_inv a
      rw [heq]
      exact continuousAt_inv₀ hdetne)).comp hGmc
  have hGinvEnt : ∀ i j : Fin (Module.finrank Real E),
      ContinuousAt (fun q ↦ (Gm q)⁻¹ i j) q₀ := fun i j ↦
    continuousAt_pi.1 (continuousAt_pi.1 hGinvc i) j
  have hcoord := hA q₀
  rw [FiberBundle.continuousAt_totalSpace] at hcoord
  have hmodel : ContinuousAt
      (fun q : {t : Real // t ∈ K} × M ↦
        (trivializationAt (TensorField.Tensor0SModel s Real E)
          (fun x : M ↦ TensorField.Tensor0SSpace s I x) q₀.2
            ⟨q.2, A q.1.1 q.2⟩).2) q₀ := by
    exact hcoord.2
  have hslots : ∀ idx : Fin s → Fin (Module.finrank Real E),
      ContinuousAt
        (fun q : {t : Real // t ∈ K} × M ↦
          A q.1.1 q.2
            (fun k : Fin s ↦ e.symmL Real q.2 (b (idx k)))) q₀ := by
    intro idx
    have heval : ContinuousAt
        (fun q : {t : Real // t ∈ K} × M ↦
          TensorField.Coordinates.eval0SContinuousLinearEquiv (E := E) s
            ((trivializationAt (TensorField.Tensor0SModel s Real E)
              (fun x : M ↦ TensorField.Tensor0SSpace s I x) q₀.2
                ⟨q.2, A q.1.1 q.2⟩).2) idx) q₀ := by
      have hall := (TensorField.Coordinates.eval0SContinuousLinearEquiv (E := E) s).continuous.continuousAt.comp hmodel
      exact continuousAt_pi.1 hall idx
    have heq :
        (fun q : {t : Real // t ∈ K} × M ↦
          TensorField.Coordinates.eval0SContinuousLinearEquiv (E := E) s
            ((trivializationAt (TensorField.Tensor0SModel s Real E)
              (fun x : M ↦ TensorField.Tensor0SSpace s I x) q₀.2
                ⟨q.2, A q.1.1 q.2⟩).2) idx) =
          fun q ↦ A q.1.1 q.2
            (fun k : Fin s ↦ e.symmL Real q.2 (b (idx k))) := by
      funext q
      rw [TensorField.Coordinates.eval0SContinuousLinearEquiv_apply]
      change
        ((TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) s q.2
          (A q.1.1 q.2)).compContinuousLinearMap
          (fun _ : Fin s ↦ e.symmL Real q.2))
            (fun k : Fin s ↦ b (idx k)) = _
      rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      rw [TensorField.tensor0SSpaceFiberContinuousLinearEquiv_apply_apply]
    rw [heq] at heval
    exact heval
  have hF : ContinuousAt
      (fun q : {t : Real // t ∈ K} × M ↦
        ∑ I₀ : Fin s → Fin (Module.finrank Real E),
          ∑ J₀ : Fin s → Fin (Module.finrank Real E),
            (∏ a : Fin s, (Gm q)⁻¹ (I₀ a) (J₀ a)) *
              (A q.1.1 q.2 (fun a : Fin s ↦ e.symmL Real q.2 (b (I₀ a)))) *
              (A q.1.1 q.2 (fun a : Fin s ↦ e.symmL Real q.2 (b (J₀ a))))) q₀ := by
    refine tendsto_finsetSum _ fun I₀ _ ↦ tendsto_finsetSum _ fun J₀ _ ↦ ?_
    have hp : ContinuousAt
        (fun q ↦ ∏ a : Fin s, (Gm q)⁻¹ (I₀ a) (J₀ a)) q₀ :=
      tendsto_finsetProd _ fun a _ ↦ hGinvEnt (I₀ a) (J₀ a)
    exact (hp.mul (hslots I₀)).mul (hslots J₀)
  have hev :
      (fun q : {t : Real // t ∈ K} × M ↦
        TensorInner.FiberMetric.normSq0S (I := I) (g q.1.1) q.2 s (A q.1.1 q.2)) =ᶠ[nhds q₀]
      fun q ↦
        ∑ I₀ : Fin s → Fin (Module.finrank Real E),
          ∑ J₀ : Fin s → Fin (Module.finrank Real E),
            (∏ a : Fin s, (Gm q)⁻¹ (I₀ a) (J₀ a)) *
              (A q.1.1 q.2 (fun a : Fin s ↦ e.symmL Real q.2 (b (I₀ a)))) *
              (A q.1.1 q.2 (fun a : Fin s ↦ e.symmL Real q.2 (b (J₀ a)))) := by
    filter_upwards [hopen] with q hq
    have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) (g q.1.1) q.2
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) q₀.2 hq)
        (fun i j ↦ (Gm q)⁻¹ i j) := by
      simpa only [Gm, chartInvGramMatrix] using
        chartInvGram_inverse (I := I) (g q.1.1) q₀.2 hq
    rw [TensorInner.FiberMetric.normSq0S_eq_coord (I := I) (g q.1.1) q.2 s
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) q₀.2 hq)
      (fun i j ↦ (Gm q)⁻¹ i j) hinv (A q.1.1 q.2)]
    unfold TensorInner.FiberMetric.coordInner0S
    refine Finset.sum_congr rfl fun I₀ _ ↦ Finset.sum_congr rfl fun J₀ _ ↦ ?_
    rw [TensorInner.FiberMetric.tensor0SComponent_apply, TensorInner.FiberMetric.tensor0SComponent_apply]
    have hI :
        (fun a : Fin s => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) q₀.2 hq (I₀ a)) =
          fun a : Fin s => e.symmL Real q.2 (b (I₀ a)) := by
      funext a
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily_apply]
      rfl
    have hJ :
        (fun a : Fin s => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) q₀.2 hq (J₀ a)) =
          fun a : Fin s => e.symmL Real q.2 (b (J₀ a)) := by
      funext a
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily_apply]
      rfl
    rw [hI, hJ]
  exact hF.congr hev.symm

theorem exists_normSq0S_le_of_isCompact
    {s : ℕ} {K : Set ℝ} {L : Set M}
    (g : ℝ → SmoothRiemannianMetric I M)
    (A : (t : ℝ) → (x : M) → TensorField.Tensor0SSpace s I x)
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 K
      (fun t x => MetricCompatibility.Tensor.metricTensorField (I := I) (g t) x))
    (hA : tensor0SFamilyContinuousOnSet (I := I) (M := M) s K A)
    (hK : IsCompact K) (hL : IsCompact L) :
    ∃ C : ℝ, ∀ t ∈ K, ∀ x ∈ L, TensorInner.FiberMetric.normSq0S (g t) x s (A t x) ≤ C := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc := continuous_normSq0S_family g A hg hA
  obtain ⟨C, hC⟩ := bddAbove_def.mp
    ((isCompact_univ.prod hL).bddAbove_image hc.continuousOn)
  exact ⟨C, fun t ht x hx => hC _ ⟨(⟨t, ht⟩, x), ⟨mem_univ _, hx⟩, rfl⟩⟩

end DifferentialGeometry.Geometry.Metric.Family

end

noncomputable section

open Bundle Filter
open DifferentialGeometry.Geometry.Metric.Coordinates
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Geometry.Metric.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem tendsto_normSq0S_of_chart_components
    {T : Type*} {l : Filter T} {s : ℕ}
    (g : T → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M)
    (x : M) (A : T → TensorField.Tensor0SSpace s I x) (A₀ : TensorField.Tensor0SSpace s I x)
    (hg : ∀ i j : Coordinates.CoordinateIdx (𝕜 := ℝ) E,
      Tendsto (fun t => chartGramMatrix (I := I) (g t) x x i j) l
        (𝓝 (chartGramMatrix (I := I) g₀ x x i j)))
    (hA : ∀ slots : Fin s → Coordinates.CoordinateIdx (𝕜 := ℝ) E,
      Tendsto (fun t => A t (fun j => Coordinates.Frame.chartBasisVecFiber (I := I) x (slots j) x))
        l (𝓝 (A₀ (fun j => Coordinates.Frame.chartBasisVecFiber (I := I) x (slots j) x)))) :
    Tendsto (fun t => TensorInner.FiberMetric.normSq0S (I := I) (g t) x s (A t)) l
      (𝓝 (TensorInner.FiberMetric.normSq0S (I := I) g₀ x s A₀)) := by
  classical
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) x
  have hG : Tendsto (fun t => chartGramMatrix (I := I) (g t) x x) l
      (𝓝 (chartGramMatrix (I := I) g₀ x x)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hg i j
  have hdet : (chartGramMatrix (I := I) g₀ x x).det ≠ 0 :=
    ne_of_gt (chartGramMatrix_det_pos (I := I) g₀ x hx)
  have hInv : Tendsto (fun t => chartInvGramMatrix (I := I) (g t) x x) l
      (𝓝 (chartInvGramMatrix (I := I) g₀ x x)) := by
    exact (continuousAt_matrix_inv (chartGramMatrix (I := I) g₀ x x)
      (by
        have heq : (Ring.inverse : ℝ → ℝ) = Inv.inv := by
          funext a
          exact Ring.inverse_eq_inv a
        rw [heq]
        exact continuousAt_inv₀ hdet)).tendsto.comp hG
  have hInvEntry (i j : Coordinates.CoordinateIdx (𝕜 := ℝ) E) :
      Tendsto (fun t => chartInvGramMatrix (I := I) (g t) x x i j) l
        (𝓝 (chartInvGramMatrix (I := I) g₀ x x i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hInv i) j
  have heq (h : SmoothRiemannianMetric I M) (B : TensorField.Tensor0SSpace s I x) :
      TensorInner.FiberMetric.normSq0S (I := I) h x s B =
      ∑ a : Fin s → Coordinates.CoordinateIdx (𝕜 := ℝ) E,
        ∑ b : Fin s → Coordinates.CoordinateIdx (𝕜 := ℝ) E,
          (∏ j : Fin s, chartInvGramMatrix (I := I) h x x (a j) (b j)) *
            B (fun j => Coordinates.Frame.chartBasisVecFiber (I := I) x (a j) x) *
            B (fun j => Coordinates.Frame.chartBasisVecFiber (I := I) x (b j) x) := by
    rw [TensorInner.FiberMetric.normSq0S_eq_coord (I := I) h x s (Coordinates.Frame.chartBasisFamily (I := I) x hx)
      _ (chartInvGram_inverse (I := I) h x hx)]
    simp only [TensorInner.FiberMetric.coordInner0S, TensorInner.FiberMetric.tensor0SComponent, Coordinates.Frame.chartBasisFamily_apply]
  have hsum := tendsto_finsetSum Finset.univ fun a (_ : a ∈ Finset.univ) =>
    tendsto_finsetSum Finset.univ fun b (_ : b ∈ Finset.univ) =>
      ((tendsto_finsetProd Finset.univ fun j (_ : j ∈ Finset.univ) =>
        hInvEntry (a j) (b j)).mul (hA a)).mul (hA b)
  rw [heq g₀ A₀]
  exact hsum.congr' (Filter.Eventually.of_forall fun t => (heq (g t) (A t)).symm)

theorem tendsto_normSq0S_zero_of_chart_components
    {T : Type*} {l : Filter T} {s : ℕ}
    (g : T → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M)
    (x : M) (A : T → TensorField.Tensor0SSpace s I x)
    (hg : ∀ i j : Coordinates.CoordinateIdx (𝕜 := ℝ) E,
      Tendsto (fun t => chartGramMatrix (I := I) (g t) x x i j) l
        (𝓝 (chartGramMatrix (I := I) g₀ x x i j)))
    (hA : ∀ slots : Fin s → Coordinates.CoordinateIdx (𝕜 := ℝ) E,
      Tendsto (fun t => A t (fun j => Coordinates.Frame.chartBasisVecFiber (I := I) x (slots j) x))
        l (𝓝 0)) :
    Tendsto (fun t => TensorInner.FiberMetric.normSq0S (I := I) (g t) x s (A t)) l (𝓝 0) := by
  have h := tendsto_normSq0S_of_chart_components g g₀ x A 0 hg
    (fun slots => by simpa only [TensorField.Tensor0SSpace.zero_apply] using hA slots)
  simpa only [(TensorInner.FiberMetric.normSq0S_eq_zero_iff (I := I) g₀ x s 0).mpr rfl] using h

end DifferentialGeometry.Geometry.Metric.Family

end
