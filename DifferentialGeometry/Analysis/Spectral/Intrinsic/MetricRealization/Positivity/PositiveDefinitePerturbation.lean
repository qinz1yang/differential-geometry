module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Bundle.ContinuousLinearMapSection.Basic
public import DifferentialGeometry.Geometry.Metric.Perturbation.Pointwise
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields

@[expose] public section


section

open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Positivity




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem perturbedInner_contMDiff
    [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hsmooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk'
        (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ)
        b (h b))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ)
        x (DifferentialGeometry.Geometry.Metric.Perturbation.perturbedInner g h x)) := by
  classical
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
    (φ := fun x : M => DifferentialGeometry.Geometry.Metric.Perturbation.perturbedInner g h x)
  intro Y
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun _ : M => ℝ)
    (φ := fun x : M => DifferentialGeometry.Geometry.Metric.Perturbation.perturbedInner g h x (Y x))
  intro W
  have hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := TangentSpace I) x (Y x)) := Y.contMDiff
  have hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := TangentSpace I) x (W x)) := W.contMDiff
  have hg_scalar : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => g.inner x (Y x) (W x)) := by
    have h_total : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun x : M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
          x (g.inner x (Y x) (W x))) :=
      ContMDiff.clm_bundle_apply₂
        (E₁ := fun x : M => TangentSpace I x)
        (E₂ := fun x : M => TangentSpace I x)
        (E₃ := fun _ : M => ℝ)
        (b := fun x : M => x)
        (ψ := fun x : M => g.inner x)
        (v := fun x : M => Y x)
        (w := fun x : M => W x)
        g.contMDiff hY hW
    intro x
    have h_at := h_total x
    rw [contMDiffAt_totalSpace_iff] at h_at
    exact h_at.2
  have hh_scalar : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => h x (Y x) (W x)) := by
    have h_total : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun x : M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
          x (h x (Y x) (W x))) :=
      ContMDiff.clm_bundle_apply₂
        (E₁ := fun x : M => TangentSpace I x)
        (E₂ := fun x : M => TangentSpace I x)
        (E₃ := fun _ : M => ℝ)
        (b := fun x : M => x)
        (ψ := fun x : M => h x)
        (v := fun x : M => Y x)
        (w := fun x : M => W x)
        hsmooth hY hW
    intro x
    have h_at := h_total x
    rw [contMDiffAt_totalSpace_iff] at h_at
    exact h_at.2
  have h_sum_scalar : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => DifferentialGeometry.Geometry.Metric.Perturbation.perturbedInner g h x (Y x) (W x)) := by
    have h_eq : (fun x : M => DifferentialGeometry.Geometry.Metric.Perturbation.perturbedInner g h x (Y x) (W x))
        = fun x : M => g.inner x (Y x) (W x) + h x (Y x) (W x) := by
      funext x; rw [DifferentialGeometry.Geometry.Metric.Perturbation.perturbedInner_apply]
    rw [h_eq]; exact hg_scalar.add hh_scalar
  intro x
  rw [contMDiffAt_section_iff]
  refine (h_sum_scalar.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards with y
  change DifferentialGeometry.Geometry.Metric.Perturbation.perturbedInner g h y (Y y) (W y) =
    (trivializationAt ℝ (Bundle.Trivial M ℝ) x
      ⟨y, DifferentialGeometry.Geometry.Metric.Perturbation.perturbedInner g h y (Y y) (W y)⟩).2
  rfl

noncomputable def perturbedMetric
    [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hsymm : ∀ (x : M) (v w : TangentSpace I x), h x v w = h x w v)
    (hsmooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk'
        (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ)
        b (h b)))
    {δ : ℝ} (hδ_lt : δ < 1) (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound g h δ) :
    SmoothRiemannianMetric I M where
  inner x := DifferentialGeometry.Geometry.Metric.Perturbation.perturbedInner g h x
  symm x v w := DifferentialGeometry.Geometry.Metric.Perturbation.perturbedInner_symm (I := I) (M := M) g h hsymm x v w
  pos x v hv := DifferentialGeometry.Geometry.Metric.Perturbation.perturbedInner_pos_of_metricCauchySchwarzBound (I := I) (M := M) g h hδ_lt hδ x v hv
  isVonNBounded x := DifferentialGeometry.Geometry.Metric.Perturbation.perturbedInner_isVonNBounded (I := I) (M := M) g h hδ_lt hδ x
  contMDiff := perturbedInner_contMDiff (I := I) (M := M) g h hsmooth

@[simp] lemma perturbedMetric_inner
    [T2Space M] (g : SmoothRiemannianMetric I M)
    (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hsymm : ∀ (x : M) (v w : TangentSpace I x), h x v w = h x w v)
    (hsmooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk'
        (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ)
        b (h b)))
    {δ : ℝ} (hδ_lt : δ < 1) (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound g h δ) (x : M) :
    (perturbedMetric g h hsymm hsmooth hδ_lt hδ).inner x = DifferentialGeometry.Geometry.Metric.Perturbation.perturbedInner g h x :=
  rfl

theorem exists_posDef_perturbation_radius
    [T2Space M] (g : SmoothRiemannianMetric I M) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
        (∀ (x : M) (v w : TangentSpace I x), h x v w = h x w v) →
        (ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
          (fun b : M => TotalSpace.mk'
            (E →L[ℝ] E →L[ℝ] ℝ)
            (E := fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ)
            b (h b))) →
        ∀ δ' : ℝ, δ' < δ → DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound g h δ' →
          ∃ g' : SmoothRiemannianMetric I M,
            ∀ (x : M) (v w : TangentSpace I x),
              g'.inner x v w = g.inner x v w + h x v w := by
  refine ⟨1, one_pos, ?_⟩
  intro h hsymm hsmooth δ' hδ'_lt hδ'
  refine ⟨perturbedMetric g h hsymm hsmooth hδ'_lt hδ', ?_⟩
  intro x v w
  rw [perturbedMetric_inner, DifferentialGeometry.Geometry.Metric.Perturbation.perturbedInner_apply]




end DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Positivity

end
