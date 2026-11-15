module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedWindowMetricFields
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PartialTensorPullback
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

private local instance _root_.DifferentialGeometry.Geometry.Neck.pullbackTimeSourceC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

omit [T2Space M] in
theorem _root_.DifferentialGeometry.Geometry.Neck.exists_partial_pullback_time_tower
    (Phi : PartialDiffeomorph I I N M ∞)
    (A : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (chi : N → ℝ) (hchi : ContMDiff I 𝓘(ℝ) ∞ chi)
    (hsupp : tsupport chi ⊆ Phi.source) (J : Set ℝ)
    (hA : ∀ q t, t ∈ J → ∀ x : M,
      HasDerivWithinAt (fun s => A q s x) (A (q + 1) t x) J t) :
    ∃ B : ℕ → ℝ → Tensor0SField (I := I) (M := N) (n := ∞) 2,
      (∀ q t, ∀ y ∈ Phi.source, ∀ v : Fin 2 → TangentSpace I y,
        B q t y v = chi y * A q t (Phi y) (fun j => mfderiv I I Phi y (v j))) ∧
      (∀ q t, ∀ y : N, y ∉ Phi.source → B q t y = 0) ∧
      ∀ q t, t ∈ J → ∀ y : N,
        HasDerivWithinAt (fun s => B q s y) (B (q + 1) t y) J t := by
  exact DifferentialGeometry.exists_partial_pullback_tensor_time_tower Phi
    ⟨Phi.source, Phi.open_source⟩ Subset.rfl A chi hchi hsupp J
    (fun q t ht x _hx => hA q t ht x)

theorem exists_closedWindow_pullback_metric_time_tower
    [I.Boundaryless] [SigmaCompactSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (Phi : PartialDiffeomorph I I N M ∞)
    (chi : N → ℝ) (hchi : ContMDiff I 𝓘(ℝ) ∞ chi)
    (hsupp : tsupport chi ⊆ Phi.source) :
    ∃ B : ℕ → ℝ → Tensor0SField (I := I) (M := N) (n := ∞) 2,
      (∀ t, ∀ y ∈ Phi.source, ∀ v : Fin 2 → TangentSpace I y,
        B 0 t y v = chi y * (S.base.metric t).inner (Phi y)
          (mfderiv I I Phi y (v 0)) (mfderiv I I Phi y (v 1))) ∧
      (∀ q t, ∀ y : N, y ∉ Phi.source → B q t y = 0) ∧
      ∀ q t, t ∈ Icc c b → ∀ y : N,
        HasDerivWithinAt (fun s => B q s y) (B (q + 1) t y) (Icc c b) t := by
  obtain ⟨A, hzero, hA⟩ := exists_closedWindow_metric_time_fields S hS hac hcb hslab hreg
  obtain ⟨B, hvalue, hout, hderiv⟩ := Geometry.Neck.exists_partial_pullback_time_tower Phi A chi hchi hsupp
    (Icc c b) (fun q t ht x => (hA q t ht x).2)
  refine ⟨B, ?_, hout, hderiv⟩
  intro t y hy v
  rw [hvalue 0 t y hy v, hzero t, metricTensorField_apply]

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
