module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.CurvatureDerivativeNormIdentity
public import DifferentialGeometry.Geometry.Curvature.Bounds.Tower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi

open Set
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem movingShiBoundOn_of_curvDerivNorm_on_closed_interval
    (X : Foundations.PointedFlowSeq (I := I)) {a b : ℝ} (N : ℕ) (C : ℕ → ℝ)
    (hcurv : ∀ k m : ℕ, m ≤ N → ∀ t ∈ Icc a b,
      letI : TopologicalSpace (X.term k).M := (X.term k).topology
      letI : ChartedSpace H (X.term k).M := (X.term k).charted
      letI : T2Space (X.term k).M := (X.term k).t2
      letI : IsManifold I ∞ (X.term k).M := (X.term k).smooth
      ∀ x : (X.term k).M, CurvatureOperator.Derivatives.curvDerivNorm m ((X.term k).S.metric t) x ≤ C m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ,
      letI : TopologicalSpace (X.term k).M := (X.term k).topology
      letI : ChartedSpace H (X.term k).M := (X.term k).charted
      letI : T2Space (X.term k).M := (X.term k).t2
      letI : IsManifold I ∞ (X.term k).M := (X.term k).smooth
      Bounds.Ricci.MovingShiBoundOn univ a b (fun _ t => (X.term k).S.metric t) N K := by
  classical
  let coeff : ℕ → ℝ := fun m =>
    max (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ ((2 + m) + 2)) * C m) 0
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
  let K : ℝ := (Finset.range (N + 1)).sup' hne coeff
  have hK : 0 ≤ K := (le_max_right _ _).trans
    (Finset.le_sup' coeff (show 0 ∈ Finset.range (N + 1) by simp))
  refine ⟨K, hK, fun k => ?_⟩
  let : TopologicalSpace (X.term k).M := (X.term k).topology
  let : ChartedSpace H (X.term k).M := (X.term k).charted
  let : IsManifold I ∞ (X.term k).M := (X.term k).smooth
  let : T2Space (X.term k).M := (X.term k).t2
  intro m hm _ t ht x _
  calc
    _ ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) ^ ((2 + m) + 2)) *
        CurvatureOperator.Derivatives.curvDerivNorm m ((X.term k).S.metric t) x :=
      Bounds.sqrt_normSq0S_ricCovTower_le_curvDerivNorm ((X.term k).S.metric t) m x
    _ ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) ^ ((2 + m) + 2)) * C m :=
      mul_le_mul_of_nonneg_left (hcurv k m hm t ht x) (Real.sqrt_nonneg _)
    _ ≤ coeff m := le_max_left _ _
    _ ≤ K := Finset.le_sup' coeff (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hm))

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi
