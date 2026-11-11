module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import DifferentialGeometry.Geometry.Comparison.RankThreeComparison
public import DifferentialGeometry.Geometry.Comparison.PairedAngleAnchors
public import DifferentialGeometry.Geometry.Comparison.UniformImageCube
public import DifferentialGeometry.Geometry.Comparison.UniformPairedLift
public import DifferentialGeometry.Geometry.Comparison.LocalVolumePackets

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter Real
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.MetricGeometry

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

end DifferentialGeometry.Geometry.Collapse
