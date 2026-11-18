module

public import DifferentialGeometry.Geometry.Metric.Splitting.SplittingRegularity
public import DifferentialGeometry.Analysis.Order.ENatWithTop
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter WithLp Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.ExactSplitting

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

section Reindex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

def finiteOrderMetricReindex (K : ℕ) (hK : 4 ≤ K)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ((K - 1 : ℕ) : ℕ∞ω) E
      (TangentSpace 𝓘(ℝ, E) : N → Type _)) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 1) E
      (TangentSpace 𝓘(ℝ, E) : N → Type _) :=
  { G with
    contMDiff := by
      have h : ((K - 1 : ℕ) : ℕ∞ω) = (((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 1 := by
        have hk : K - 1 = (K - 2) + 1 := by omega
        rw [hk]
        push_cast
        rfl
      exact h ▸ G.contMDiff }

omit [FiniteDimensional ℝ E] in
theorem finiteOrderMetricReindex_inner (K : ℕ) (hK : 4 ≤ K)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ((K - 1 : ℕ) : ℕ∞ω) E
      (TangentSpace 𝓘(ℝ, E) : N → Type _)) (x : N) :
    (finiteOrderMetricReindex K hK G).inner x = G.inner x := rfl

omit [FiniteDimensional ℝ E] in
theorem finiteOrderMetricReindex_enorm (K : ℕ) (hK : 4 ≤ K)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ((K - 1 : ℕ) : ℕ∞ω) E
      (TangentSpace 𝓘(ℝ, E) : N → Type _)) :
    letI : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E) x) := ⟨G.toRiemannianMetric⟩
    ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E) x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((finiteOrderMetricReindex K hK G).inner x v v)) := by
  let _ : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E) x) := ⟨G.toRiemannianMetric⟩
  intro x v
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

end Reindex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {N W : Type*} [MetricSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [CompleteSpace N]
  [MetricSpace W]

local notation "P" => Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ
local notation "IZ" => 𝓘(ℝ, P)
local notation "IP" => ModelWithCorners.prod (𝓘(ℝ, F)) IZ

theorem exactSplitting_of_finite_limit (K : ℕ) (hK : 4 ≤ K)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ((K - 1 : ℕ) : ℕ∞ω) E
      (TangentSpace 𝓘(ℝ, E) : N → Type _))
    (hRiem : letI : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E) x) :=
        ⟨G.toRiemannianMetric⟩
      IsRiemannianManifold 𝓘(ℝ, E) N)
    (e : N ≃ᵢ WithLp 2 (F × W)) :
    letI : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E) x) := ⟨G.toRiemannianMetric⟩
    letI := splittingFactorChartedSpace (finiteOrderMetricReindex K hK G)
      (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e
    letI := splittingFactor_isManifold_one (finiteOrderMetricReindex K hK G)
      (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2) (fun x => (e x).fst) ∧
    IsManifold IZ ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2) {x : N // (e x).fst = 0} ∧
    (letI : RiemannianBundle (TangentSpace IZ : {x : N // (e x).fst = 0} → Type _) :=
      ⟨(inducedMetric (finiteOrderMetricReindex K hK G) (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK)
        (finiteOrderMetricReindex_enorm K hK G) e).toRiemannianMetric⟩
     IsRiemannianManifold IZ {x : N // (e x).fst = 0}) ∧
    CompleteSpace {x : N // (e x).fst = 0} ∧
    ((∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E) x), 0 ≤ G.sectionalCurvature x v w) →
      ∀ (z : {x : N // (e x).fst = 0}) (v w : TangentSpace IZ z),
        0 ≤ (inducedMetric (finiteOrderMetricReindex K hK G) (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK)
          (finiteOrderMetricReindex_enorm K hK G) e).sectionalCurvature z v w) ∧
    ContMDiff IP 𝓘(ℝ, E) ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2)
      (splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
        (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e) ∧
    ContMDiff 𝓘(ℝ, E) IP ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2)
      (splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
        (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e).symm ∧
    (∀ p : F × {x : N // (e x).fst = 0},
      splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
        (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e p =
        e.symm (toLp 2 (p.1, (e p.2.val).snd))) ∧
    (∀ (p : F × {x : N // (e x).fst = 0}) (v w : TangentSpace IP p),
      G.inner (splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
          (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e p)
        (mfderiv IP 𝓘(ℝ, E) (splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
          (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e) p v)
        (mfderiv IP 𝓘(ℝ, E) (splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
          (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e) p w) =
      inner ℝ v.1 w.1 + (inducedMetric (finiteOrderMetricReindex K hK G)
        (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e).inner
          p.2 v.2 w.2) := by
  let _ : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E) x) := ⟨G.toRiemannianMetric⟩
  let _ : IsRiemannianManifold 𝓘(ℝ, E) N := hRiem
  let G' := finiteOrderMetricReindex K hK G
  let hK' := DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK
  let hG' := finiteOrderMetricReindex_enorm K hK G
  let _ := splittingFactorChartedSpace G' hK' hG' e
  let _ := splittingFactor_isManifold_one G' hK' hG' e
  have h := exactSplitting_regularity G' hK' hG' e
  have hRZ := h.2.2.2.2.2.2
  have hΨ := hRZ.2.2.2.2
  exact ⟨h.1, h.2.1, hRZ.1, hRZ.2.1, fun hsec => hΨ.2.2.2.2.2 hsec,
    hΨ.1, hΨ.2.1, hΨ.2.2.1, hΨ.2.2.2.1⟩

end DifferentialGeometry.Geometry.ExactSplitting
