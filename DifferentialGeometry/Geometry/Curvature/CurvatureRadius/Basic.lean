module

public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBound
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open Filter Set
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

def curvatureRadius (g : SmoothRiemannianMetric I M) (p : M) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r)
    (_ : ∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹)),
    ENNReal.ofReal r

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private theorem nonneg_of_large_radius (G Rm : ℝ)
    (h : ∀ R : ℝ, ∃ r : ℝ, R < r ∧ 0 < r ∧ -(r ^ 2)⁻¹ * G ≤ Rm) : 0 ≤ Rm := by
  by_contra hneg
  rw [not_le] at hneg
  have hε : 0 < -Rm := by linarith
  obtain ⟨r, hRr, hrpos, hsec⟩ := h (max 1 (|G| / (-Rm) + 1))
  have hR1 : 1 ≤ max 1 (|G| / (-Rm) + 1) := le_max_left _ _
  have hRG : |G| / (-Rm) + 1 ≤ max 1 (|G| / (-Rm) + 1) := le_max_right _ _
  have hr2 : 0 < r ^ 2 := by positivity
  have h1 : (-Rm) * r ^ 2 ≤ G := by
    have h2 : -(G / r ^ 2) ≤ Rm := by rwa [neg_mul, inv_mul_eq_div] at hsec
    have h3 : -Rm ≤ G / r ^ 2 := by linarith
    exact (le_div_iff₀ hr2).mp h3
  have hGabs : G ≤ |G| := le_abs_self G
  have h4 : |G| ≤ (max 1 (|G| / (-Rm) + 1) - 1) * (-Rm) := by
    exact (div_le_iff₀ hε).mp (show |G| / (-Rm) ≤ max 1 (|G| / (-Rm) + 1) - 1 by linarith)
  have hr1 : 1 < r := by linarith
  have hrr : r ≤ r ^ 2 := by nlinarith
  have h5 : (-Rm) * (max 1 (|G| / (-Rm) + 1)) < (-Rm) * r :=
    mul_lt_mul_of_pos_left hRr hε
  have h6 : (-Rm) * r ≤ (-Rm) * r ^ 2 := mul_le_mul_of_nonneg_left hrr hε.le
  nlinarith

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem curvatureRadius_eq_top_iff [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} (p : M) :
    curvatureRadius g p = ⊤ ↔ SectionalBoundedBelow g 0 := by
  constructor
  · intro htop x v w
    rw [zero_mul]
    apply nonneg_of_large_radius
      (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2)
    intro R
    have hfin : riemannianEDistOf (I := I) g p x ≠ ⊤ := riemannianEDistOf_ne_top g p x
    have hlt : ENNReal.ofReal (max R ((riemannianEDistOf (I := I) g p x).toReal + 1)) <
        curvatureRadius g p := by
      rw [htop]
      exact ENNReal.ofReal_lt_top
    unfold curvatureRadius at hlt
    obtain ⟨r, hr⟩ := lt_iSup_iff.mp hlt
    obtain ⟨hrpos, hr⟩ := lt_iSup_iff.mp hr
    obtain ⟨hP, hr⟩ := lt_iSup_iff.mp hr
    have hRr : max R ((riemannianEDistOf (I := I) g p x).toReal + 1) < r :=
      (ENNReal.ofReal_lt_ofReal_iff hrpos).mp hr
    refine ⟨r, (le_max_left _ _).trans_lt hRr, hrpos, ?_⟩
    have hx : x ∈ riemannianBallOf g p r := by
      change riemannianEDistOf (I := I) g p x < ENNReal.ofReal r
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mpr
        (by linarith [le_max_right R ((riemannianEDistOf (I := I) g p x).toReal + 1)])
    exact hP x hx v w
  · intro hsec
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro n
    unfold curvatureRadius
    have hs : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine le_iSup_of_le ((n : ℝ) + 1) (le_iSup_of_le hs (le_iSup_of_le ?_ ?_))
    · intro q _
      exact (hsec q).mono
        (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg _)))
    · rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by linarith)

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem curvatureRadius_ne_top_of_not_sectionalBoundedBelow [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} (hneg : ¬ SectionalBoundedBelow g 0) (p : M) :
    curvatureRadius g p ≠ ⊤ :=
  fun htop => hneg ((curvatureRadius_eq_top_iff p).mp htop)

end DifferentialGeometry.Geometry.Riemannian
