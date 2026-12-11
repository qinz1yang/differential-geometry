module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalFromJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.JetPolynomialBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.MixedCurvatureTerminal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.MixedJetPolynomialsTimeDerivative
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.MonoidAlgebra.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Data.Fintype.Sigma
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Estimates.Shi.Derivatives

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

universe u uE uH

theorem exists_mixedCurvatureNorm_bound_on_curvature_cylinder
    (n p q : ℕ) (hn : 2 ≤ n) {K R tau : ℝ}
    (hK : 0 < K) (hR : 0 < R) (htau : 0 < tau) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E]
        {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        [I.Boundaryless] {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
        [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
        {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)),
        IsSolutionOn S D → Module.finrank ℝ E = n →
        ∀ a : ℝ, Set.Icc a (a + tau) ⊆ D.regular → ∀ x : M,
        IsCompact {y : M | riemannianEDistOf (I := I) (S.metric a) x y ≤
          ENNReal.ofReal (R / Real.sqrt K)} →
        (∀ t ∈ Set.Icc a (a + tau), ∀ y : M,
          riemannianEDistOf (I := I) (S.metric a) x y ≤
            ENNReal.ofReal (R / Real.sqrt K) →
          curvDerivNormSq (I := I) 0 (S.metric t) y ≤ K ^ 2) →
        ∀ y : M, riemannianEDistOf (I := I) (S.metric a) x y ≤
          ENNReal.ofReal (R / (2 * Real.sqrt K)) →
        Evolution.Curvature.mixedCurvatureNorm S D p q (a + tau) y ≤ C := by
  classical
  obtain ⟨P, hP⟩ := Evolution.Curvature.exists_mixed_curvature_jet_polynomials.{u, uE, uH} n p q
  let B : ℕ → ℝ := fun j => shiLocalUniformBound n j (K * tau) R * K /
    Real.sqrt tau ^ j
  refine ⟨1 + Evolution.Curvature.curvatureJetPolynomialNormBound P B,
    add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _), ?_⟩
  intro E _ _ _ H _ I _ M _ _ _ _ _ D S hS hdim a hregular x hball hcurv y hy
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  have hab : a < a + tau := lt_add_of_pos_right a htau
  have hcarrier : Set.Icc a (a + tau) ⊆ D.carrier :=
    hregular.trans D.regular_subset
  have hb : a + tau ∈ D.regular := hregular ⟨hab.le, le_rfl⟩
  have hdim_y : Module.finrank ℝ (TangentSpace I y) = n := hdim
  have hbasis := exists_orthonormal_basis (I := I) (S.metric (a + tau)) y
  rw [hdim_y] at hbasis
  obtain ⟨basis, horth⟩ := hbasis
  have hpoly := (hP S hS (a + tau) hb y basis).2
  have hspatial : ∀ j ≤ p + 2 * q,
      curvDerivNorm (I := I) j (S.metric (a + tau)) y ≤ B j := by
    intro j _
    have h := shi_local_curvDerivNorm_terminal_of_solution_jets S hS
      (by simpa only [hdim] using hn) hab hK hR hcarrier
      (fun t ht => hregular ⟨ht.1, ht.2.le⟩) x hball hcurv
      j (a + tau) ⟨hab, le_rfl⟩ y hy
    simpa only [hdim, add_sub_cancel_left, B] using h
  have hbound := Evolution.Curvature.norm_le_curvatureJetPolynomialNormBound S (a + tau) basis horth P
    (Evolution.Curvature.mixedCurvatureTensor S D p q (a + tau) y) hpoly B hspatial
  exact hbound.trans (le_add_of_nonneg_left zero_le_one)

end DifferentialGeometry.RicciFlow.Estimates.Shi.Derivatives

end
