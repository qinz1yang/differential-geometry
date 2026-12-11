/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.LiminfLimsup
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.LocalEquality

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents

noncomputable section

def euclideanCovectorNorm {P n : ℕ}
    (alpha : Covector (EuclideanSpace ℝ (Fin P)) n) : ℝ :=
  Real.sqrt (∑ I : Fin n → Fin P,
    if StrictMono I then
      (alpha (fun i ↦ EuclideanSpace.basisFun (Fin P) ℝ (I i))) ^ 2
    else 0)

@[simp] theorem euclideanCovectorNorm_zero (P n : ℕ) :
    euclideanCovectorNorm (0 : Covector (EuclideanSpace ℝ (Fin P)) n) = 0 := by
  classical
  simp [euclideanCovectorNorm]

theorem euclideanCovectorNorm_nonneg {P n : ℕ}
    (alpha : Covector (EuclideanSpace ℝ (Fin P)) n) :
    0 ≤ euclideanCovectorNorm alpha :=
  Real.sqrt_nonneg _

@[simp] theorem euclideanCovectorNorm_neg {P n : ℕ}
    (alpha : Covector (EuclideanSpace ℝ (Fin P)) n) :
    euclideanCovectorNorm (-alpha) = euclideanCovectorNorm alpha := by
  classical
  simp [euclideanCovectorNorm]

def massAdmissibleOn {P : ℕ} (U : Set (EuclideanSpace ℝ (Fin P)))
    (n : ℕ) (W : Set (EuclideanSpace ℝ (Fin P))) :
    Set (TestFormOn U n) :=
  {omega | tsupport (omega : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆ W ∧
    ∀ x, euclideanCovectorNorm
      ((omega : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ≤ 1}

def CurrentOn.massOn {P n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin P))}
    (T : CurrentOn U n) (W : Set (EuclideanSpace ℝ (Fin P))) : ℝ≥0∞ :=
  sSup ((fun omega ↦ ENNReal.ofReal (T omega)) '' massAdmissibleOn U n W)

def CurrentOn.mass {P n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin P))}
    (T : CurrentOn U n) : ℝ≥0∞ :=
  T.massOn U

theorem CurrentOn.massOn_mono {P n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin P))}
    (T : CurrentOn U n) {W₁ W₂ : Set (EuclideanSpace ℝ (Fin P))}
    (hW : W₁ ⊆ W₂) : T.massOn W₁ ≤ T.massOn W₂ := by
  apply sSup_le_sSup
  rintro r ⟨omega, homega, rfl⟩
  exact ⟨omega, ⟨homega.1.trans hW, homega.2⟩, rfl⟩

theorem CurrentOn.le_massOn {P n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin P))}
    (T : CurrentOn U n) {W : Set (EuclideanSpace ℝ (Fin P))}
    {omega : TestFormOn U n} (homega : omega ∈ massAdmissibleOn U n W) :
    ENNReal.ofReal (T omega) ≤ T.massOn W :=
  le_sSup ⟨omega, homega, rfl⟩

theorem WeaklyConvergesOn.massOn_le_liminf {P n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin P))}
    {Tseq : ℕ → CurrentOn U n} {T : CurrentOn U n}
    (h : WeaklyConvergesOn Tseq T) (W : Set (EuclideanSpace ℝ (Fin P))) :
    T.massOn W ≤ liminf (fun j ↦ (Tseq j).massOn W) atTop := by
  apply sSup_le
  rintro r ⟨omega, homega, rfl⟩
  calc
    ENNReal.ofReal (T omega) =
        liminf (fun j ↦ ENNReal.ofReal (Tseq j omega)) atTop :=
      (ENNReal.tendsto_ofReal (h omega)).liminf_eq.symm
    _ ≤ liminf (fun j ↦ (Tseq j).massOn W) atTop :=
      liminf_le_liminf (Eventually.of_forall fun j ↦ (Tseq j).le_massOn homega)

def CurrentOn.IsMassMeasure {P n : ℕ} {U : Set (EuclideanSpace ℝ (Fin P))}
    (T : CurrentOn U n) (μ : Measure (EuclideanSpace ℝ (Fin P))) : Prop :=
  μ Uᶜ = 0 ∧ ∀ W, IsCompactlyContainedOpen W U → μ W = T.massOn W

def CurrentOn.flatDistance {P n : ℕ} {U : Set (EuclideanSpace ℝ (Fin P))}
    (W : Set (EuclideanSpace ℝ (Fin P))) (T₁ T₂ : CurrentOn U n) : ℝ≥0∞ :=
  ⨅ (R : CurrentOn U (n + 1)) (S : CurrentOn U n)
    (_ : R.IsIntegerMultiplicity ∧ S.IsIntegerMultiplicity ∧
      ∀ ω : TestFormOn U n, T₁ ω - T₂ ω = R.boundary ω + S ω),
    S.massOn W + R.massOn W

end

end DifferentialGeometry.Analysis.GeometricMeasure.Currents
