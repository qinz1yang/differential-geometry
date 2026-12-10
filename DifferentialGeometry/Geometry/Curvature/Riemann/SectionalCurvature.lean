module

public import DifferentialGeometry.Geometry.Curvature.Coordinates.ChartRiemannTensor
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Basic
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Cross
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
public import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature.Defs

public section

open DifferentialGeometry.Geometry.Coordinates.Frame

noncomputable section

open Bundle Manifold Set Finset
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Curvature.Riemann



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartRiemannLower_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k l : Fin (Module.finrank ℝ E)) (y : E) :
    SectionalCurvature.chartRiemannLower (I := I) g α i j k l y =
      ∑ m : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l m y *
          chartRiemannTensor (I := I) g α i j k m y := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRiemannLower_antisymm_jk
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k l : Fin (Module.finrank ℝ E)) (y : E) :
    SectionalCurvature.chartRiemannLower (I := I) g α i j k l y =
      - SectionalCurvature.chartRiemannLower (I := I) g α i k j l y := by
  classical
  rw [chartRiemannLower_def, chartRiemannLower_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [chartRiemannTensor_antisymm_jk]
  ring

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma sectionalCurvatureNumerator_def
    (g : SmoothRiemannianMetric I M) (p : M)
    (v w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvatureNumerator (I := I) g p v w =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) l *
                ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) i *
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j *
                    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) k *
                      SectionalCurvature.chartRiemannLower (I := I) g p i j k l
                        (extChartAt I p p) := rfl

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
@[simp] lemma sectionalCurvatureDenominator_def
    (g : SmoothRiemannianMetric I M) (p : M)
    (v w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvatureDenominator (I := I) g p v w =
      g.inner p v v * g.inner p w w - (g.inner p v w) ^ 2 := rfl

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma sectionalCurvature_def
    (g : SmoothRiemannianMetric I M) (p : M)
    (v w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvature (I := I) g p v w =
      SectionalCurvature.sectionalCurvatureNumerator (I := I) g p v w /
        SectionalCurvature.sectionalCurvatureDenominator (I := I) g p v w := rfl

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvatureDenominator_nonneg
    (g : SmoothRiemannianMetric I M) (p : M)
    (v w : TangentSpace I p) :
    0 ≤ SectionalCurvature.sectionalCurvatureDenominator (I := I) g p v w := by
  rw [sectionalCurvatureDenominator_def]
  linarith [SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq (I := I) g p v w]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvatureDenominator_pos_of_linearIndependent
    (g : SmoothRiemannianMetric I M) (p : M)
    (v w : TangentSpace I p) (hvw : LinearIndependent Real ![v, w]) :
    0 < SectionalCurvature.sectionalCurvatureDenominator (I := I) g p v w := by
  have hw : w ≠ 0 := by simpa using hvw.ne_zero 1
  have ha : 0 < g.inner p w w := g.pos p w hw
  have hne : g.inner p w w • v - g.inner p v w • w ≠ 0 := by
    intro hz
    have hh := LinearIndependent.pair_iff.mp hvw
      (g.inner p w w) (-g.inner p v w)
      (by simpa [sub_eq_add_neg] using hz)
    exact ha.ne' hh.1
  have hp := g.pos p _ hne
  have hexpand :
      g.inner p (g.inner p w w • v - g.inner p v w • w)
          (g.inner p w w • v - g.inner p v w • w) =
        g.inner p w w *
          (g.inner p v v * g.inner p w w - (g.inner p v w) ^ 2) := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      g.symm p w v]
    ring
  rw [hexpand] at hp
  rw [sectionalCurvatureDenominator_def]
  exact (mul_pos_iff_of_pos_left ha).mp hp

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvatureDenominator_eq_zero_of_left_smul
    (g : SmoothRiemannianMetric I M) (p : M) (c : ℝ)
    (v : TangentSpace I p) :
    SectionalCurvature.sectionalCurvatureDenominator (I := I) g p (c • v) v = 0 := by
  rw [sectionalCurvatureDenominator_def]
  have h1 : g.inner p (c • v) = c • g.inner p v := map_smul _ _ _
  have hLL : g.inner p (c • v) (c • v) = c ^ 2 * g.inner p v v := by
    rw [h1, smul_apply, smul_eq_mul,
        ContinuousLinearMap.map_smul, smul_eq_mul]; ring
  have hL : g.inner p (c • v) v = c * g.inner p v v := by
    rw [h1, smul_apply, smul_eq_mul]
  rw [hLL, hL]; ring

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvatureDenominator_eq_zero_of_right_smul
    (g : SmoothRiemannianMetric I M) (p : M) (c : ℝ)
    (v : TangentSpace I p) :
    SectionalCurvature.sectionalCurvatureDenominator (I := I) g p v (c • v) = 0 := by
  rw [sectionalCurvatureDenominator_def]
  have h1 : g.inner p (c • v) = c • g.inner p v := map_smul _ _ _
  have hRR : g.inner p (c • v) (c • v) = c ^ 2 * g.inner p v v := by
    rw [h1, smul_apply, smul_eq_mul,
        ContinuousLinearMap.map_smul, smul_eq_mul]; ring
  have hR : g.inner p v (c • v) = c * g.inner p v v := by
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
  rw [hRR, hR]; ring

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem linearIndependent_pair_of_sectionalCurvatureDenominator_pos
    (g : SmoothRiemannianMetric I M) (p : M) (v w : TangentSpace I p)
    (hpos : 0 < SectionalCurvature.sectionalCurvatureDenominator (I := I) g p v w) :
    LinearIndependent ℝ ![v, w] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  by_cases ha : a = 0
  · subst ha
    have hbw : b • w = 0 := by simpa using hab
    by_cases hb : b = 0
    · exact ⟨rfl, hb⟩
    · exfalso
      have hw : w = 0 := (smul_eq_zero.mp hbw).resolve_left hb
      rw [hw, sectionalCurvatureDenominator_def] at hpos
      simp at hpos
  · exfalso
    have h1 : a • v = -(b • w) := eq_neg_of_add_eq_zero_left hab
    have hv : v = (-(b * a⁻¹)) • w := by
      calc v = a⁻¹ • (a • v) := (inv_smul_smul₀ ha v).symm
        _ = a⁻¹ • (-(b • w)) := by rw [h1]
        _ = -(a⁻¹ • (b • w)) := by rw [smul_neg]
        _ = -((b * a⁻¹) • w) := by rw [smul_comm, smul_smul]
        _ = (-(b * a⁻¹)) • w := (neg_smul _ _).symm
    have hz := sectionalCurvatureDenominator_eq_zero_of_left_smul (I := I) g p
      (-(b * a⁻¹)) w
    rw [hv] at hpos
    rw [hz] at hpos
    exact (lt_irrefl 0) hpos

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvatureNumerator_smul_left
    (g : SmoothRiemannianMetric I M) (p : M) (c : ℝ)
    (v w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvatureNumerator (I := I) g p (c • v) w =
      c ^ 2 * SectionalCurvature.sectionalCurvatureNumerator (I := I) g p v w := by
  classical
  rw [sectionalCurvatureNumerator_def, sectionalCurvatureNumerator_def,
      Finset.mul_sum]
  refine Finset.sum_congr rfl ?_; intro i _
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro j _
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro k _
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro l _
  have h_repr : (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (c • v) =
      c • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v := map_smul _ _ _
  rw [h_repr]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvatureNumerator_smul_right
    (g : SmoothRiemannianMetric I M) (p : M) (c : ℝ)
    (v w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvatureNumerator (I := I) g p v (c • w) =
      c ^ 2 * SectionalCurvature.sectionalCurvatureNumerator (I := I) g p v w := by
  classical
  rw [sectionalCurvatureNumerator_def, sectionalCurvatureNumerator_def,
      Finset.mul_sum]
  refine Finset.sum_congr rfl ?_; intro i _
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro j _
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro k _
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro l _
  have h_repr : (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (c • w) =
      c • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w := map_smul _ _ _
  rw [h_repr]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvatureDenominator_smul_left
    (g : SmoothRiemannianMetric I M) (p : M) (c : ℝ)
    (v w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvatureDenominator (I := I) g p (c • v) w =
      c ^ 2 * SectionalCurvature.sectionalCurvatureDenominator (I := I) g p v w := by
  rw [sectionalCurvatureDenominator_def, sectionalCurvatureDenominator_def]
  have h1 : g.inner p (c • v) = c • g.inner p v := map_smul _ _ _
  have hLL : g.inner p (c • v) (c • v) = c ^ 2 * g.inner p v v := by
    rw [h1, smul_apply, smul_eq_mul,
        ContinuousLinearMap.map_smul, smul_eq_mul]; ring
  have hL : g.inner p (c • v) w = c * g.inner p v w := by
    rw [h1, smul_apply, smul_eq_mul]
  rw [hLL, hL]; ring

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvatureDenominator_smul_right
    (g : SmoothRiemannianMetric I M) (p : M) (c : ℝ)
    (v w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvatureDenominator (I := I) g p v (c • w) =
      c ^ 2 * SectionalCurvature.sectionalCurvatureDenominator (I := I) g p v w := by
  rw [sectionalCurvatureDenominator_def, sectionalCurvatureDenominator_def]
  have h1 : g.inner p (c • w) = c • g.inner p w := map_smul _ _ _
  have hRR : g.inner p (c • w) (c • w) = c ^ 2 * g.inner p w w := by
    rw [h1, smul_apply, smul_eq_mul,
        ContinuousLinearMap.map_smul, smul_eq_mul]; ring
  have hR : g.inner p v (c • w) = c * g.inner p v w := by
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
  rw [hRR, hR]; ring

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_smul_left
    (g : SmoothRiemannianMetric I M) (p : M) {c : ℝ} (hc : c ≠ 0)
    (v w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvature (I := I) g p (c • v) w =
      SectionalCurvature.sectionalCurvature (I := I) g p v w := by
  rw [sectionalCurvature_def, sectionalCurvature_def,
      sectionalCurvatureNumerator_smul_left,
      sectionalCurvatureDenominator_smul_left,
      mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_smul_right
    (g : SmoothRiemannianMetric I M) (p : M) {c : ℝ} (hc : c ≠ 0)
    (v w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvature (I := I) g p v (c • w) =
      SectionalCurvature.sectionalCurvature (I := I) g p v w := by
  rw [sectionalCurvature_def, sectionalCurvature_def,
      sectionalCurvatureNumerator_smul_right,
      sectionalCurvatureDenominator_smul_right,
      mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_of_linearly_dependent_left
    (g : SmoothRiemannianMetric I M) (p : M) (c : ℝ)
    (v : TangentSpace I p) :
    SectionalCurvature.sectionalCurvature (I := I) g p (c • v) v = 0 := by
  rw [sectionalCurvature_def,
      sectionalCurvatureDenominator_eq_zero_of_left_smul]
  exact div_zero _

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_of_linearly_dependent_right
    (g : SmoothRiemannianMetric I M) (p : M) (c : ℝ)
    (v : TangentSpace I p) :
    SectionalCurvature.sectionalCurvature (I := I) g p v (c • v) = 0 := by
  rw [sectionalCurvature_def,
      sectionalCurvatureDenominator_eq_zero_of_right_smul]
  exact div_zero _

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_self
    (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    SectionalCurvature.sectionalCurvature (I := I) g p v v = 0 := by
  have h := sectionalCurvature_of_linearly_dependent_left (I := I) g p 1 v
  rw [one_smul] at h; exact h

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_zero_left
    (g : SmoothRiemannianMetric I M) (p : M)
    (w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvature (I := I) g p 0 w = 0 := by
  have h := sectionalCurvature_of_linearly_dependent_left (I := I) g p 0 w
  rw [zero_smul] at h; exact h

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_zero_right
    (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    SectionalCurvature.sectionalCurvature (I := I) g p v 0 = 0 := by
  have h := sectionalCurvature_of_linearly_dependent_right (I := I) g p 0 v
  rw [zero_smul] at h; exact h

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_neg_left
    (g : SmoothRiemannianMetric I M) (p : M)
    (v w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvature (I := I) g p (-v) w =
      SectionalCurvature.sectionalCurvature (I := I) g p v w := by
  have h := sectionalCurvature_smul_left (I := I) g p
    (c := (-1 : ℝ)) (by norm_num) v w
  rw [neg_one_smul] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_neg_right
    (g : SmoothRiemannianMetric I M) (p : M)
    (v w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvature (I := I) g p v (-w) =
      SectionalCurvature.sectionalCurvature (I := I) g p v w := by
  have h := sectionalCurvature_smul_right (I := I) g p
    (c := (-1 : ℝ)) (by norm_num) v w
  rw [neg_one_smul] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_neg_neg
    (g : SmoothRiemannianMetric I M) (p : M)
    (v w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvature (I := I) g p (-v) (-w) =
      SectionalCurvature.sectionalCurvature (I := I) g p v w := by
  rw [sectionalCurvature_neg_left (I := I) g p v (-w),
      sectionalCurvature_neg_right (I := I) g p v w]

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_smul_smul
    (g : SmoothRiemannianMetric I M) (p : M) {c d : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (v w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvature (I := I) g p (c • v) (d • w) =
      SectionalCurvature.sectionalCurvature (I := I) g p v w := by
  rw [sectionalCurvature_smul_left (I := I) g p hc v (d • w),
      sectionalCurvature_smul_right (I := I) g p hd v w]

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_neg_smul_left
    (g : SmoothRiemannianMetric I M) (p : M) {c : ℝ} (hc : c ≠ 0)
    (v w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvature (I := I) g p (-(c • v)) w =
      SectionalCurvature.sectionalCurvature (I := I) g p v w := by
  rw [sectionalCurvature_neg_left (I := I) g p (c • v) w,
      sectionalCurvature_smul_left (I := I) g p hc v w]

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_neg_smul_right
    (g : SmoothRiemannianMetric I M) (p : M) {c : ℝ} (hc : c ≠ 0)
    (v w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvature (I := I) g p v (-(c • w)) =
      SectionalCurvature.sectionalCurvature (I := I) g p v w := by
  rw [sectionalCurvature_neg_right (I := I) g p v (c • w),
      sectionalCurvature_smul_right (I := I) g p hc v w]

private lemma fourfold_sum_reverse
    {n : ℕ}
    (α β : Fin n → ℝ) (T : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        α l * β i * α j * β k * T i j k l) =
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        β l * α i * β j * α k * T l k j i) := by
  classical
  conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, l, 2, i]; rw [Finset.sum_comm]
  conv_lhs => enter [2, l]; rw [Finset.sum_comm]
  conv_lhs => enter [2, l, 2, k]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_; intro l _
  refine Finset.sum_congr rfl ?_; intro k _
  refine Finset.sum_congr rfl ?_; intro j _
  refine Finset.sum_congr rfl ?_; intro i _
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvatureNumerator_symm_of_chartRiemannLower_second_pair_antisymm
    (g : SmoothRiemannianMetric I M) (p : M)
    (h_pair : ∀ i j k l : Fin (Module.finrank ℝ E),
        SectionalCurvature.chartRiemannLower (I := I) g p i j k l (extChartAt I p p) =
          - SectionalCurvature.chartRiemannLower (I := I) g p l j k i (extChartAt I p p))
    (v w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvatureNumerator (I := I) g p v w =
      SectionalCurvature.sectionalCurvatureNumerator (I := I) g p w v := by
  classical
  have h_combined : ∀ i j k l : Fin (Module.finrank ℝ E),
      SectionalCurvature.chartRiemannLower (I := I) g p i j k l (extChartAt I p p) =
        SectionalCurvature.chartRiemannLower (I := I) g p l k j i (extChartAt I p p) := by
    intro i j k l
    rw [chartRiemannLower_antisymm_jk (I := I) g p i j k l, h_pair i k j l]
    ring
  rw [sectionalCurvatureNumerator_def, sectionalCurvatureNumerator_def]
  refine Eq.trans ?_ (fourfold_sum_reverse (n := Module.finrank ℝ E)
    (α := fun i => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) i)
    (β := fun i => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) i)
    (T := fun a b c d =>
      SectionalCurvature.chartRiemannLower (I := I) g p d c b a (extChartAt I p p)))
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [h_combined i j k l]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvatureDenominator_symm
    (g : SmoothRiemannianMetric I M) (p : M)
    (v w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvatureDenominator (I := I) g p v w =
      SectionalCurvature.sectionalCurvatureDenominator (I := I) g p w v := by
  rw [sectionalCurvatureDenominator_def, sectionalCurvatureDenominator_def]
  rw [g.symm p v w]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_symm_of_chartRiemannLower_second_pair_antisymm
    (g : SmoothRiemannianMetric I M) (p : M)
    (h_pair : ∀ i j k l : Fin (Module.finrank ℝ E),
        SectionalCurvature.chartRiemannLower (I := I) g p i j k l (extChartAt I p p) =
          - SectionalCurvature.chartRiemannLower (I := I) g p l j k i (extChartAt I p p))
    (v w : TangentSpace I p) :
    SectionalCurvature.sectionalCurvature (I := I) g p v w =
      SectionalCurvature.sectionalCurvature (I := I) g p w v := by
  rw [sectionalCurvature_def, sectionalCurvature_def]
  rw [sectionalCurvatureNumerator_symm_of_chartRiemannLower_second_pair_antisymm
        (I := I) g p h_pair v w,
      sectionalCurvatureDenominator_symm (I := I) g p v w]

variable [I.Boundaryless] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvatureNumerator_eq_metricRm04StandardAt
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    SectionalCurvature.sectionalCurvatureNumerator (I := I) g x v w =
      Curvature.metricRm04StandardAt (I := I) g x v w w v := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace Real E
  have hbas (i : Fin (Module.finrank Real E)) :
      chartBasisVecFiber (I := I) x i x = centeredChartTangentBasis (I := I) x i := by
    change (trivializationAt E (TangentSpace I) x).symmL Real x (Analysis.Multilinear.Coordinates.chartModelBasis E i) =
      (centeredChartTangentEquiv (I := I) x).symm (Analysis.Multilinear.Coordinates.chartModelBasis E i)
    exact (congrFun ((trivializationAt E (TangentSpace I) x).symm_continuousLinearEquivAt_eq
      (FiberBundle.mem_baseSet_trivializationAt' x)) (Analysis.Multilinear.Coordinates.chartModelBasis E i)).symm
  have hrepr (z : TangentSpace I x) :
      (centeredChartTangentBasis (I := I) x).repr z = (Analysis.Multilinear.Coordinates.chartModelBasis E).repr z := by
    rw [centeredChartTangentBasis_repr, centeredChartTangentEquiv_apply,
      tangentSpaceModelContinuousLinearEquiv_apply]
  have hgram (i j : Fin (Module.finrank Real E)) :
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g x i j (extChartAt I x x) =
        g.inner x (centeredChartTangentBasis (I := I) x i)
          (centeredChartTangentBasis (I := I) x j) := by
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, (extChartAt I x).left_inv (mem_extChartAt_source x),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, hbas, hbas]
  have hinner (j : Fin (Module.finrank Real E)) :
      g.inner x v (centeredChartTangentBasis (I := I) x j) =
      ∑ l : Fin (Module.finrank Real E), (Analysis.Multilinear.Coordinates.chartModelBasis E).repr v l *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g x l j (extChartAt I x x) := by
    have hv := (centeredChartTangentBasis (I := I) x).sum_repr v
    have hv' := congrArg (fun z : TangentSpace I x =>
      g.inner x z (centeredChartTangentBasis (I := I) x j)) hv
    simpa only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, hrepr, hgram]
      using hv'.symm
  rw [metricRm04StandardAt_eq_chartRiemannCLM, Connection.chartRiemannCLM_apply]
  simp only [map_sum, map_smul, smul_eq_mul, hrepr, hinner]
  rw [sectionalCurvatureNumerator_def]
  simp only [SectionalCurvature.chartRiemannLower, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_eq_metricRm04StandardAt_div
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    SectionalCurvature.sectionalCurvature (I := I) g x v w =
      Curvature.metricRm04StandardAt (I := I) g x v w w v /
        (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2) := by
  rw [sectionalCurvature_def, sectionalCurvatureNumerator_eq_metricRm04StandardAt,
    sectionalCurvatureDenominator_def]

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_eq_zero_of_metricRm04StandardAt_eq_zero
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x)
    (hzero : Curvature.metricRm04StandardAt (I := I) g x v w w v = 0) :
    SectionalCurvature.sectionalCurvature (I := I) g x v w = 0 := by
  rw [sectionalCurvature_eq_metricRm04StandardAt_div, hzero, zero_div]

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_eq_zero_of_metricRm04At_vec4_eq_zero
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x)
    (hzero : Curvature.metricRm04At (I := I) (M := M) g x
      (vec4 (I := I) v w w v) = 0) :
    SectionalCurvature.sectionalCurvature (I := I) g x v w = 0 :=
  sectionalCurvature_eq_zero_of_metricRm04StandardAt_eq_zero (I := I) g x v w
    ((Curvature.metricRm04StandardAt_apply (I := I) (M := M) g x v w w v).trans hzero)

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x)
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1) (hvw : g.inner x v w = 0) :
    SectionalCurvature.sectionalCurvature (I := I) g x v w =
      Curvature.metricRm04StandardAt (I := I) g x v w w v := by
  rw [sectionalCurvature_eq_metricRm04StandardAt_div, hv, hw, hvw]
  norm_num

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_scaleMetric
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    SectionalCurvature.sectionalCurvature (I := I) (scaleMetric (I := I) c hc g) x v w =
      c⁻¹ * SectionalCurvature.sectionalCurvature (I := I) g x v w := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace Real E
  let _ : IsManifold I 1 M := IsManifold.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  have hd : SectionalCurvature.sectionalCurvatureDenominator (I := I) (scaleMetric (I := I) c hc g) x v w =
      c ^ 2 * SectionalCurvature.sectionalCurvatureDenominator (I := I) g x v w := by
    simp only [sectionalCurvatureDenominator_def, scaleMetric_inner]
    ring
  rw [sectionalCurvature_def, sectionalCurvature_def,
    sectionalCurvatureNumerator_eq_metricRm04StandardAt,
    sectionalCurvatureNumerator_eq_metricRm04StandardAt, DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale, hd]
  by_cases hden : SectionalCurvature.sectionalCurvatureDenominator (I := I) g x v w = 0
  · simp only [hden, mul_zero, div_zero]
  · field_simp [hc.ne', hden]

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_pullback
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N)
    (x : M) (v w : TangentSpace I x) :
    SectionalCurvature.sectionalCurvature (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ) x v w =
      SectionalCurvature.sectionalCurvature (I := I) g (Φ x)
        (mfderiv I I (Φ : M → N) x v) (mfderiv I I (Φ : M → N) x w) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace Real E
  let _ : IsManifold I 1 M := IsManifold.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let _ : IsManifold I 1 N := IsManifold.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  simp only [sectionalCurvature_def, sectionalCurvatureNumerator_eq_metricRm04StandardAt,
    Curvature.metricRm04Standard_pullback, sectionalCurvatureDenominator_def,
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_pullbackMetricCross
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [T2Space Q]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ N)
    (x : Q) (v w : TangentSpace I x) :
    SectionalCurvature.sectionalCurvature (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ) x v w =
      SectionalCurvature.sectionalCurvature (I := 𝓘(ℝ, E)) g (Φ x)
        (mfderiv I 𝓘(ℝ, E) (Φ : Q → N) x v)
        (mfderiv I 𝓘(ℝ, E) (Φ : Q → N) x w) := by
  rw [Riemann.sectionalCurvature_eq_metricRm04StandardAt_div,
    Riemann.sectionalCurvature_eq_metricRm04StandardAt_div]
  rw [DifferentialGeometry.Geometry.Curvature.metricRm04Standard_pullbackCross]
  simp only [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]

omit [NeZero (Module.finrank ℝ E)] in
theorem sectionalCurvature_pullbackMetricCross_symm
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [T2Space Q]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric I Q) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ N)
    (x : Q) (v w : TangentSpace I x) :
    SectionalCurvature.sectionalCurvature (I := 𝓘(ℝ, E)) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm) (Φ x)
        (mfderiv I 𝓘(ℝ, E) (Φ : Q → N) x v)
        (mfderiv I 𝓘(ℝ, E) (Φ : Q → N) x w) = SectionalCurvature.sectionalCurvature (I := I) g x v w := by
  have hsymm (X : TangentSpace I x) :
      mfderiv 𝓘(ℝ, E) I (Φ.symm : N → Q) (Φ x)
        (mfderiv I 𝓘(ℝ, E) (Φ : Q → N) x X) = X := by
    have h1 : MDifferentiableAt I 𝓘(ℝ, E) (Φ : Q → N) x :=
      Φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E) I (Φ.symm : N → Q) (Φ x) :=
      Φ.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hid : (fun y => Φ.symm (Φ y)) = id := funext fun y => Φ.symm_apply_apply y
    have hcomp := mfderiv_comp (I := I) (I' := 𝓘(ℝ, E)) (I'' := I)
      (f := (Φ : Q → N)) (g := (Φ.symm : N → Q)) x h2 h1
    simp only [Function.comp_def] at hcomp
    rw [hid, mfderiv_id] at hcomp
    exact (congrArg (fun (L : TangentSpace I x →L[ℝ] TangentSpace I x) => L X) hcomp).symm
  rw [Riemann.sectionalCurvature_eq_metricRm04StandardAt_div,
    Riemann.sectionalCurvature_eq_metricRm04StandardAt_div]
  rw [DifferentialGeometry.Geometry.Curvature.metricRm04Standard_pullbackCross
    (g := g) (Phi := Φ.symm) (x := Φ x)
    (X := mfderiv I 𝓘(ℝ, E) (Φ : Q → N) x v)
    (Y := mfderiv I 𝓘(ℝ, E) (Φ : Q → N) x w)
    (Z := mfderiv I 𝓘(ℝ, E) (Φ : Q → N) x w)
    (W := mfderiv I 𝓘(ℝ, E) (Φ : Q → N) x v)]
  simp only [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, hsymm]
  rw [Φ.symm_apply_apply]



end DifferentialGeometry.Geometry.Curvature.Riemann
