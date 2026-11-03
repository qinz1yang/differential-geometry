module

public import DifferentialGeometry.Geometry.Collapse.SplittingCompatibility.RiemannianOverlapAlignment
public import DifferentialGeometry.Geometry.Metric.Approximation.TwoStratumKernelModels
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Bundle Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.MetricGeometry

theorem unitPlaneSplitting_coisometry_alignment :
    ∃ Λ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), ∃ c,
      Λ.comp (ContinuousLinearMap.adjoint Λ) = ContinuousLinearMap.id ℝ _ ∧
      ∀ x ∈ ball (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), ())) (1 / 10)⁻¹,
        ‖(unitPlaneSplitting.toFun x).fst‖ ≤ 4 →
          ‖(unitPlaneSplitting.toFun x).fst - Λ (unitPlaneSplitting.toFun x).fst - c‖ ≤
            (1 + 24 * ((2 : ℕ) : ℝ)) * (1 / 10) :=
  exists_coisometry_alignment_of_splittingCompatible unitPlaneSplitting unitPlaneSplitting
    unitPlaneSplitting_compatible (by norm_num) (by norm_num) (by norm_num)

def planeSplitting (ε : ℝ) (hε : 0 < ε) (hεone : ε < 1) :
    KleinerLottApprox (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), ()))
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), ())) ε :=
  (IsometryEquiv.refl _).toKleinerLottApprox rfl hε hεone

theorem planeSplitting_compatible (ε : ℝ) (hε : 0 < ε) (hεone : ε < 1) :
    SplittingCompatible (planeSplitting ε hε hεone) (planeSplitting ε hε hεone) ε := by
  let unique_AC7679 : Unique (EuclideanSpace ℝ (Fin (2 - 2))) :=
    { default := 0
      uniq := fun v => by ext i; exact absurd i.isLt (by simp) }
  apply splittingCompatible_of_exact_factorization (planeSplitting ε hε hεone)
    (planeSplitting ε hε hεone) le_rfl hε hεone
    (LinearIsometryEquiv.withLpProdUnique 2 ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin (2 - 2)))).symm
    ((IsometryEquiv.withLpUniqueProd 2 (EuclideanSpace ℝ (Fin (2 - 2))) Unit))
    rfl
  intro x _
  rfl

theorem planeSplitting_recentered_alignment {ε : ℝ} (hε : 0 < ε)
    (hεtol : ε ≤ recenterTolerance (1 / 100) (1 + 1))
    (c : WithLp 2 (EuclideanSpace ℝ (Fin 2) × Unit))
    (hc : dist (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), ())) c ≤ 1) :
    ∃ Λ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), ∃ b,
      Λ.comp (ContinuousLinearMap.adjoint Λ) = ContinuousLinearMap.id ℝ _ ∧
      ∀ x ∈ ball c (1 / 100)⁻¹, ‖x.fst - c.fst‖ ≤ 1 →
        ‖x.fst - Λ x.fst - b‖ ≤ (1 + 24 * ((2 : ℕ) : ℝ)) * (1 / 100) := by
  have hεone : ε < 1 := by
    have h := hεtol.trans (min_le_left _ _)
    linarith
  exact exists_recentered_coisometry_alignment (planeSplitting ε hε hεone)
    (planeSplitting ε hε hεone) (planeSplitting_compatible ε hε hεone) c (by norm_num)
    (by norm_num) zero_le_one hεtol hc one_pos (by norm_num) (by norm_num)

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_two_stratum_overlap_coisometry_parameter_riemannian
    (hn : 2 ≤ Module.finrank ℝ E) {ν : ℝ} (hν : 0 < ν) (hνone : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [SigmaCompactSpace M] [CompleteSpace M] (g : SmoothRiemannianMetric I M),
      (∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) → ∀ p : M,
      (∀ y ∈ ball p σ⁻¹, SectionalBoundedBelowAt g y (-σ)) →
      (¬ ∃ (W : Type u) (m : MetricSpace W), letI := m
        ∃ w : W, Nonempty (KleinerLottApprox p
          (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (2 + 1))), w)) ν)) →
      ∀ (A B : Type u) [MetricSpace A] [MetricSpace B] (a₀ : A) (b₀ : B) (p' : M)
        {C ε₁ ε₂ : ℝ}, 0 ≤ C → dist p' p ≤ C →
      ∀ (φ : KleinerLottApprox p' (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), a₀)) ε₁)
        (ψ : KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), b₀)) ε₂),
        ε₁ ≤ recenterTolerance σ C → 3 * ε₂ ≤ σ →
        ∃ Λ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), ∃ c,
          Λ.comp (ContinuousLinearMap.adjoint Λ) = ContinuousLinearMap.id ℝ _ ∧
          ∀ x ∈ ball p (1 / 100)⁻¹, ‖(ψ.toFun x).fst‖ ≤ 40 →
            ‖(φ.toFun x).fst - Λ (ψ.toFun x).fst - c‖ ≤ (1 + 24 * ((2 : ℕ) : ℝ)) * (1 / 100) :=
  exists_overlap_coisometry_parameter_riemannian.{u} (I := I) one_le_two le_rfl hn
    (by norm_num) (by norm_num) hν hνone (by norm_num) (by norm_num) (by norm_num)

end DifferentialGeometry.MetricGeometry
