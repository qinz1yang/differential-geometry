module

public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
public import DifferentialGeometry.Geometry.Metric.CurveVariation.Basic
public import DifferentialGeometry.Geometry.Metric.CurveVariation.WeakLength

@[expose] public section

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem riemannianCurveVariation_le_of_quad (g h : SmoothRiemannianMetric I M) {c : ℝ}
    (hc : 0 < c) (hgh : ∀ x v, h.inner x v v ≤ c * g.inner x v v)
    (γ : ℝ → M) (a b : ℝ) :
    riemannianCurveVariation h γ a b ≤
      ENNReal.ofReal (Real.sqrt c) * riemannianCurveVariation g γ a b := by
  let : PseudoEMetricSpace (PLift M) := PseudoEMetricSpace.ofEDist
    (fun x y : PLift M => riemannianEDistOf g x.down y.down)
    (fun x => riemannianEDistOf_self g x.down)
    (fun x y => riemannianEDistOf_comm g x.down y.down)
    (fun x y z => riemannianEDistOf_triangle g x.down y.down z.down)
  let : TopologicalSpace (PLift M) := PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
  let : PseudoEMetricSpace (PLift (PLift M)) := PseudoEMetricSpace.ofEDist
    (fun x y : PLift (PLift M) => riemannianEDistOf h x.down.down y.down.down)
    (fun x => riemannianEDistOf_self h x.down.down)
    (fun x y => riemannianEDistOf_comm h x.down.down y.down.down)
    (fun x y z => riemannianEDistOf_triangle h x.down.down y.down.down z.down.down)
  let : TopologicalSpace (PLift (PLift M)) :=
    PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
  have hcoeff : ENNReal.ofReal (Real.sqrt c) =
      (Real.toNNReal (Real.sqrt c) : ℝ≥0∞) := by
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (Real.sqrt_nonneg c)]
  have hleft : eVariationOn (fun t => PLift.up (PLift.up (γ t))) (Icc a b) =
      riemannianCurveVariation h γ a b := rfl
  have hright : eVariationOn (fun t => PLift.up (γ t)) (Icc a b) =
      riemannianCurveVariation g γ a b := rfl
  rw [← hleft, ← hright, hcoeff]
  exact DifferentialGeometry.Topology.eVariationOn_comp_le
    (f := PLift.up) (L := Real.toNNReal (Real.sqrt c))
    (fun x y => edistOf_le_of_quad g h hc hgh x.down y.down)
    (fun t => PLift.up (γ t)) (Icc a b)

theorem le_riemannianCurveVariation_of_quad (g h : SmoothRiemannianMetric I M) {c : ℝ}
    (hc : 0 < c) (hl : ∀ x v, c * g.inner x v v ≤ h.inner x v v)
    (γ : ℝ → M) (a b : ℝ) :
    ENNReal.ofReal (Real.sqrt c) * riemannianCurveVariation g γ a b ≤
      riemannianCurveVariation h γ a b := by
  let : PseudoEMetricSpace (PLift M) := PseudoEMetricSpace.ofEDist
    (fun x y : PLift M => riemannianEDistOf h x.down y.down)
    (fun x => riemannianEDistOf_self h x.down)
    (fun x y => riemannianEDistOf_comm h x.down y.down)
    (fun x y z => riemannianEDistOf_triangle h x.down y.down z.down)
  let : TopologicalSpace (PLift M) := PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
  let : PseudoEMetricSpace (PLift (PLift M)) := PseudoEMetricSpace.ofEDist
    (fun x y : PLift (PLift M) => riemannianEDistOf g x.down.down y.down.down)
    (fun x => riemannianEDistOf_self g x.down.down)
    (fun x y => riemannianEDistOf_comm g x.down.down y.down.down)
    (fun x y z => riemannianEDistOf_triangle g x.down.down y.down.down z.down.down)
  let : TopologicalSpace (PLift (PLift M)) :=
    PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
  have hcg : ∀ x v, g.inner x v v ≤ c⁻¹ * h.inner x v v := fun x v =>
    (le_inv_mul_iff₀ hc).mpr (hl x v)
  have hcomp := DifferentialGeometry.Topology.eVariationOn_comp_le
    (f := PLift.up) (L := Real.toNNReal (Real.sqrt c⁻¹))
    (fun x y => edistOf_le_of_quad h g (inv_pos.mpr hc) hcg x.down y.down)
    (fun t => PLift.up (γ t)) (Icc a b)
  have hcoeff : ENNReal.ofReal (Real.sqrt c⁻¹) =
      (Real.toNNReal (Real.sqrt c⁻¹) : ℝ≥0∞) := by
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (Real.sqrt_nonneg c⁻¹)]
  have hcomp' : eVariationOn (fun t => PLift.up (PLift.up (γ t))) (Icc a b) ≤
      ENNReal.ofReal (Real.sqrt c⁻¹) * eVariationOn (fun t => PLift.up (γ t)) (Icc a b) := by
    change eVariationOn (PLift.up ∘ (fun t => PLift.up (γ t))) (Icc a b) ≤
      ENNReal.ofReal (Real.sqrt c⁻¹) * eVariationOn (fun t => PLift.up (γ t)) (Icc a b)
    rw [hcoeff]
    exact hcomp
  have hleft : eVariationOn (fun t => PLift.up (PLift.up (γ t))) (Icc a b) =
      riemannianCurveVariation g γ a b := rfl
  have hright : eVariationOn (fun t => PLift.up (γ t)) (Icc a b) =
      riemannianCurveVariation h γ a b := rfl
  rw [← hright, ← hleft]
  calc
    ENNReal.ofReal (Real.sqrt c) * eVariationOn (fun t => PLift.up (PLift.up (γ t))) (Icc a b)
        ≤ ENNReal.ofReal (Real.sqrt c) *
            (ENNReal.ofReal (Real.sqrt c⁻¹) * eVariationOn (fun t => PLift.up (γ t)) (Icc a b)) :=
          mul_le_mul' le_rfl hcomp'
    _ = (ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal (Real.sqrt c⁻¹)) *
          eVariationOn (fun t => PLift.up (γ t)) (Icc a b) := by
        rw [mul_assoc]
    _ = eVariationOn (fun t => PLift.up (γ t)) (Icc a b) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg c),
          ← Real.sqrt_mul hc.le, mul_inv_cancel₀ hc.ne', Real.sqrt_one, ENNReal.ofReal_one,
          one_mul]

theorem _root_.DifferentialGeometry.riemannianCurveVariation_le_of_edist_le_sub (g : SmoothRiemannianMetric I M)
    (f : ℝ → M) {v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hv : MonotoneOn v (Icc a b))
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      riemannianEDistOf g (f y) (f x) ≤ ENNReal.ofReal (v y - v x)) :
    riemannianCurveVariation g f a b ≤ ENNReal.ofReal (v b - v a) := by
  unfold riemannianCurveVariation
  refine iSup_le fun p => ?_
  obtain ⟨n, ⟨u, hu, hs⟩⟩ := p
  have hstep : ∀ i ∈ Finset.range n,
      riemannianEDistOf g (f (u (i + 1))) (f (u i)) ≤
        ENNReal.ofReal (v (u (i + 1)) - v (u i)) :=
    fun i _ => h (u i) (hs i) (u (i + 1)) (hs (i + 1)) (hu (Nat.le_succ i))
  calc
    ∑ i ∈ Finset.range n, riemannianEDistOf g (f (u (i + 1))) (f (u i))
        ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (v (u (i + 1)) - v (u i)) :=
          Finset.sum_le_sum hstep
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (v (u (i + 1)) - v (u i))) :=
          (ENNReal.ofReal_sum_of_nonneg
            (fun i _ => sub_nonneg.mpr (hv (hs i) (hs (i + 1)) (hu (Nat.le_succ i))))).symm
    _ = ENNReal.ofReal (v (u n) - v (u 0)) := by
          rw [Finset.sum_range_sub fun i => v (u i)]
    _ ≤ ENNReal.ofReal (v b - v a) :=
          ENNReal.ofReal_le_ofReal
            (by linarith [hv ⟨le_rfl, hab⟩ (hs 0) (hs 0).1,
              hv (hs n) ⟨hab, le_rfl⟩ (hs n).2])

theorem riemannianCurveVariation_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (a b : ℝ) :
    riemannianCurveVariation (scaleMetric (I := I) c hc g) γ a b =
      ENNReal.ofReal (Real.sqrt c) * riemannianCurveVariation g γ a b := by
  refine le_antisymm ?_ ?_
  · refine riemannianCurveVariation_le_of_quad g (scaleMetric (I := I) c hc g) hc ?_ γ a b
    intro x v
    simp
  · exact le_riemannianCurveVariation_of_quad g (scaleMetric (I := I) c hc g) hc
      (fun x v => by simp) γ a b

namespace Metric.CurveVariation

theorem curveLengthComparison_scaleMetric
    (g : SmoothRiemannianMetric I M) {ell : ℝ} (hell : 1 ≤ ell) (γ : ℝ → M) (a b : ℝ) :
    Geometry.Metric.CurveVariation.riemannianCurveLength (scaleMetric (I := I) (ell ^ 2)
        (pow_pos (lt_of_lt_of_le zero_lt_one hell) 2) g) γ a b ≤
      ENNReal.ofReal ell * Geometry.Metric.CurveVariation.riemannianCurveLength g γ a b := by
  change riemannianCurveVariation (scaleMetric (I := I) (ell ^ 2)
      (pow_pos (lt_of_lt_of_le zero_lt_one hell) 2) g) γ a b ≤
    ENNReal.ofReal ell * riemannianCurveVariation g γ a b
  rw [DifferentialGeometry.Geometry.riemannianCurveVariation_scaleMetric (ell ^ 2)
    (pow_pos (lt_of_lt_of_le zero_lt_one hell) 2) g γ a b, Real.sqrt_sq (zero_le_one.trans hell)]

end Metric.CurveVariation

end DifferentialGeometry.Geometry
