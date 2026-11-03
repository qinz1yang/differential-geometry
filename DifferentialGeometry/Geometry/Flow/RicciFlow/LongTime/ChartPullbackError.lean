module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ForwardWindowDef
public import DifferentialGeometry.Geometry.Metric.Pullback.ChartError
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Lowered
public import DifferentialGeometry.Geometry.Metric.Pullback.DerivativeNorm
public import DifferentialGeometry.Topology.Order.Interval
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.DedekindDomain.Basic
import all Mathlib.RingTheory.RegularLocalRing.Defs
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.TensorLieDeriv
open DifferentialGeometry.Geometry.Hyperbolic
open Bundle Set Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem errField_contMDiffOn (H : FiniteVolumeHyperbolicModel.{u})
    {F : H.Carrier → H.Carrier} {O : Set H.Carrier} (hO : IsOpen O)
    (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ F O) :
    ContMDiffOn (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, Tensor0SModel 2 ℝ (EuclideanSpace ℝ (Fin 3)))) ∞
      (fun p => (⟨p, ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
          ((1 : ℝ) • localPullInner H.metric F p - H.metric.inner p)).uncurryLeft⟩ :
        TotalSpace (Tensor0SModel 2 ℝ (EuclideanSpace ℝ (Fin 3)))
          (fun q => Tensor0SSpace 2 (𝓡 3) q))) O := by
  intro p hp
  have hFp : ContMDiffAt (𝓡 3) (𝓡 3) ∞ F p := hF.contMDiffAt (hO.mem_nhds hp)
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [contMDiffAt_infty]
  intro n
  have h := contMDiffAt_localPullMetricError_of_contMDiffAt H.metric H.metric (n := n)
    (hFp.of_le (by exact_mod_cast le_top))
  simp only [one_smul]
  exact h

theorem ckErr_le_chart (H : FiniteVolumeHyperbolicModel.{u}) (c : H.Carrier)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (j k : ℕ) (Cr Cm δ : ℝ) (hCr : 0 ≤ Cr) (hCm : 0 ≤ Cm)
    (hr : ∀ W : Set H.Carrier, IsOpen W → K ⊆ (extChartAt (𝓡 3) c).symm ⁻¹' W →
      ∀ T : (p : H.Carrier) → Tensor0SSpace 2 (𝓡 3) p,
      ContMDiffOn (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, Tensor0SModel 2 ℝ (EuclideanSpace ℝ (Fin 3)))) ∞
        (fun p => (⟨p, T p⟩ : TotalSpace (Tensor0SModel 2 ℝ (EuclideanSpace ℝ (Fin 3)))
          (fun q => Tensor0SSpace 2 (𝓡 3) q))) W →
      ∀ y ∈ K, tensor0SFiberNorm H.metric ((extChartAt (𝓡 3) c).symm y) (2 + j)
          (iteratedMetricCovariantDerivative H.metric 2 T j ((extChartAt (𝓡 3) c).symm y)) ≤
        Cr * ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i (tensor0SModelInChart 2 c T) y‖)
    (F : H.Carrier → H.Carrier) (O : Set H.Carrier) (hO : IsOpen O)
    (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ F O) (hKO : K ⊆ (extChartAt (𝓡 3) c).symm ⁻¹' O)
    (q : H.Carrier) (hqs : q ∈ (extChartAt (𝓡 3) c).source) (hxK : extChartAt (𝓡 3) c q ∈ K)
    (hmod : ∀ l ≤ k, ‖iteratedFDeriv ℝ l (tensor0SModelInChart (I := 𝓡 3) 2 c (fun q : H.Carrier =>
            ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) q) ℝ).symm.toContinuousLinearMap.comp
              ((1 : ℝ) • localPullInner H.metric F q - H.metric.inner q)).uncurryLeft))
              (extChartAt (𝓡 3) c q)‖ ≤
      Cm * ∑ l' ∈ Finset.range (k + 2),
        ‖iteratedFDeriv ℝ l' (chartDisplacement (I := 𝓡 3) c F) (extChartAt (𝓡 3) c q)‖)
    (hjet : ∀ l ≤ k + 1,
      ‖iteratedFDeriv ℝ l (chartDisplacement (I := 𝓡 3) c F) (extChartAt (𝓡 3) c q)‖ < δ)
    (hj : j ≤ k) :
    metricPullbackError H H.metric 1 F j q ≤ Cr * ((j + 1 : ℝ) * (Cm * ((k + 2 : ℝ) * δ))) := by
  have hxq : (extChartAt (𝓡 3) c).symm (extChartAt (𝓡 3) c q) = q :=
    (extChartAt (𝓡 3) c).left_inv hqs
  have hrev := hr O hO hKO _ (errField_contMDiffOn H hO hF) _ hxK
  have hck : metricPullbackError H H.metric 1 F j q =
      tensor0SFiberNorm H.metric ((extChartAt (𝓡 3) c).symm (extChartAt (𝓡 3) c q))
        (2 + j) (iteratedMetricCovariantDerivative H.metric 2 (fun q : H.Carrier =>
          ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) q) ℝ).symm.toContinuousLinearMap.comp
            ((1 : ℝ) • localPullInner H.metric F q - H.metric.inner q)).uncurryLeft) j
          ((extChartAt (𝓡 3) c).symm (extChartAt (𝓡 3) c q))) := by
    rw [hxq]
    rfl
  rw [hck]
  refine hrev.trans (mul_le_mul_of_nonneg_left ?_ hCr)
  have hsum : ∑ l' ∈ Finset.range (k + 2), ‖iteratedFDeriv ℝ l' (chartDisplacement (I := 𝓡 3) c F)
      (extChartAt (𝓡 3) c q)‖ ≤ (k + 2 : ℝ) * δ := by
    calc _ ≤ ∑ l' ∈ Finset.range (k + 2), δ :=
          Finset.sum_le_sum fun l hl => (hjet l (by rw [Finset.mem_range] at hl; omega)).le
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
  have hmodsum : ∑ l ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ l (tensor0SModelInChart (I := 𝓡 3) 2 c
      (fun q : H.Carrier =>
        ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) q) ℝ).symm.toContinuousLinearMap.comp
          ((1 : ℝ) • localPullInner H.metric F q - H.metric.inner q)).uncurryLeft))
      (extChartAt (𝓡 3) c q)‖ ≤ (j + 1 : ℝ) * (Cm * ((k + 2 : ℝ) * δ)) := by
    calc _ ≤ ∑ l ∈ Finset.range (j + 1), Cm * ((k + 2 : ℝ) * δ) :=
          Finset.sum_le_sum fun l hl =>
            (hmod l (by rw [Finset.mem_range] at hl; omega)).trans
              (mul_le_mul_of_nonneg_left hsum hCm)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact hmodsum

theorem hchart_of_model (H : FiniteVolumeHyperbolicModel.{u})
    (hmodel : ∀ (c : H.Carrier) (K : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ), IsCompact K →
      K ⊆ (extChartAt (𝓡 3) c).target → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
        ∀ (F : H.Carrier → H.Carrier) (O : Set H.Carrier), IsOpen O →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ F O → ∀ x ∈ K, (extChartAt (𝓡 3) c).symm x ∈ O →
          F ((extChartAt (𝓡 3) c).symm x) ∈ (extChartAt (𝓡 3) c).source →
          (∀ l ≤ k + 1, ‖iteratedFDeriv ℝ l (chartDisplacement (I := 𝓡 3) c F) x‖ < δ) →
          ∀ l ≤ k, ‖iteratedFDeriv ℝ l (tensor0SModelInChart (I := 𝓡 3) 2 c (fun q : H.Carrier =>
            ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) q) ℝ).symm.toContinuousLinearMap.comp
              ((1 : ℝ) • localPullInner H.metric F q - H.metric.inner q)).uncurryLeft)) x‖ ≤
            C * ∑ l' ∈ Finset.range (k + 2), ‖iteratedFDeriv ℝ l' (chartDisplacement (I := 𝓡 3) c F) x‖) :
    ∀ (A : CkAtlas (𝓡 3) H.Carrier) (D : Set H.Carrier) (k : ℕ) (ε : ℝ),
      IsCompact D → D ⊆ A.cover → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (F : H.Carrier → H.Carrier) (O : Set H.Carrier), IsOpen O → D ⊆ O →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ F O → CkCloseInAtlas A D (k + 1) δ F →
          ∀ j : ℕ, j ≤ k → ∀ q ∈ D, metricPullbackError H H.metric 1 F j q ≤ ε := by
  have _hmodel := hmodel
  intro A D k ε hD hDA hε
  obtain ⟨δ, hδ, h⟩ := DifferentialGeometry.Geometry.Riemannian.exists_ck_err_lt_of_ck_close
    H.metric A hD hDA k ε hε
  refine ⟨δ, hδ, ?_⟩
  intro F O hO hDO hF hclose j hj q hq
  have h' := h F O hO hDO hF hclose j hj q hq
  simpa only [metricPullbackError, DifferentialGeometry.Geometry.Riemannian.localPullMetricErrorSection, one_smul] using h'
end DifferentialGeometry.RicciFlow.LongTime
