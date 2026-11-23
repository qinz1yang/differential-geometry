module

public import Mathlib.Analysis.Real.Pi.Bounds
public import DifferentialGeometry.Geometry.Comparison.ArbitraryQualityPairedAngles
public import DifferentialGeometry.Geometry.Comparison.CurvatureWeakening
public import DifferentialGeometry.Geometry.Comparison.LinearDimensionIdentity
public import DifferentialGeometry.Geometry.Comparison.PairedAngleAnchors
public import DifferentialGeometry.Geometry.Metric.ConeIsometryDilation

@[expose] public section

set_option autoImplicit false

open Set Metric
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_rank_three_pairedAngleComparison_near_of_dimH_gt_two
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    (hcomp : fourPointComparison 0 (univ : Set X))
    (hdimlo : 2 < dimH (univ : Set X)) (hdimhi : dimH (univ : Set X) ≤ 3)
    (x : X) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ q ∈ ball x r, ∃ a b : Fin 3 → X, PairedAngleComparison ε {q} a b := by
  classical
  have : Nontrivial X := by
    by_contra h
    have : Subsingleton X := not_nontrivial_iff_subsingleton.mp h
    have hz : dimH (univ : Set X) = 0 := (Set.subsingleton_univ).dimH_zero
    rw [hz] at hdimlo
    exact (not_lt_of_ge (by norm_num)) hdimlo
  have hlocal : ∀ p : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ p ∈ Ω :=
    fun _ => ⟨univ, isOpen_univ, hcomp.of_zero (by norm_num), mem_univ _⟩
  obtain ⟨m, hm, hd, _, hp⟩ :=
    exists_global_rank_paired_angle_comparison_of_local_comparison_and_dimH
      hcurves (n := 3) (by simpa using hdimhi) hlocal
  have hmlo : 2 < m := by
    rw [hd] at hdimlo
    exact_mod_cast hdimlo
  have hmeq : m = 3 := by omega
  subst m
  obtain ⟨q, hq, Ω, _, _, _, a, b, _, hab⟩ :=
    hp ε hε (ball x r) isOpen_ball ⟨x, mem_ball_self hr⟩
  exact ⟨q, hq, a, b, hab⟩

theorem exists_local_paired_angle_anchors
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + η))
    (hcomp : fourPointComparison 0 (univ : Set X))
    (hdimlo : 2 < dimH (univ : Set X)) (hdimhi : dimH (univ : Set X) ≤ 3) (x : X) :
    ∃ q ∈ ball x (1 / 4), ∃ a b : Fin 3 → X,
      PairedAngleComparison (1 / 320000) {q} a b ∧
      Function.Injective (Sum.elim a b) ∧ q ∉ range a ∪ range b := by
  obtain ⟨q, hq, a, b, hp⟩ := exists_rank_three_pairedAngleComparison_near_of_dimH_gt_two
    hcurves hcomp hdimlo hdimhi x (r := 1 / 4) (ε := 1 / 320000) (by norm_num) (by norm_num)
  have hquality : (1 / 320000 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  exact ⟨q, hq, a, b, hp, hp.injective_anchors hquality,
    hp.not_mem_anchors (by simp) hquality⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov

section

set_option autoImplicit false

open Set Metric
open scoped ENNReal NNReal

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_greatest_euclidean_tangent_rank_of_local_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hcurves : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + ε))
    {n : ℕ} (hdim : dimH (univ : Set X) ≤ n)
    (hlocal : ∀ p : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ p ∈ Ω) :
    letI : ∀ q : X, HasAnglesAt q := fun q => by
      obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q
      exact hasAnglesAt_of_local_fourPointComparison
        (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
    ∃ m : ℕ, m ≤ n ∧ dimH (univ : Set X) = m ∧
      (∀ V : Set X, IsOpen V → V.Nonempty → dimH V = m) ∧
      IsGreatest {k : ℕ | ∃ q : X,
        ∃ f : EuclideanSpace ℝ (Fin k) → TangentCone q, Isometry f} m ∧
      IsGreatest {k : ℕ | ∃ q : X,
        ∃ f : EuclideanSpace ℝ (Fin k) → TangentCone q,
          Isometry f ∧ f 0 = EuclideanCone.tip ∧
            ∀ c : ℝ≥0, ∀ v, f ((c : ℝ) • v) = EuclideanCone.dilate c (f v)} m := by
  let : ∀ q : X, HasAnglesAt q := fun q => by
    obtain ⟨Ω, hΩ, hcomp, hqΩ⟩ := hlocal q
    exact hasAnglesAt_of_local_fourPointComparison
      (by norm_num : (0 : ℝ) ≤ 1) hΩ hcomp hqΩ
  obtain ⟨m, hmn, hglobal, hopen, S, _, hDS, hregular⟩ :=
    exists_dense_euclidean_tangents_of_local_comparison_and_dimH hcurves hdim hlocal
  have hlinear : linearDimension X = m :=
    (linearDimension_eq_dimH_of_local_comparison_and_dimH hcurves hdim hlocal).trans hglobal
  have hbound (q : X) (k : ℕ) (f : EuclideanSpace ℝ (Fin k) → TangentCone q)
      (hf : Isometry f) : k ≤ m := by
    have h := linearDimension_le_iff.mp hlinear.le q k f hf
    exact_mod_cast h
  obtain ⟨q, hq⟩ := hDS.nonempty
  obtain ⟨e, he⟩ := hregular q hq
  have hzero : e.symm 0 = EuclideanCone.tip := by
    apply e.injective
    rw [e.apply_symm_apply, he]
  refine ⟨m, hmn, hglobal, hopen, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨q, e.symm, e.symm.isometry⟩
  · rintro k ⟨p, f, hf⟩
    exact hbound p k f hf
  · exact ⟨q, e.symm, e.symm.isometry, hzero,
      EuclideanCone.symm_map_smul_of_isometryEquiv e he⟩
  · rintro k ⟨p, f, hf, _⟩
    exact hbound p k f hf

end DifferentialGeometry.Geometry.Comparison.Toponogov

end
