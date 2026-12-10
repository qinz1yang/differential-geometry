module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StrongNeck
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Parameter
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ShrinkingCylinder

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology BigOperators
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry

def cylFam (σ : ℝ) : SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder :=
  _root_.DifferentialGeometry.RicciFlow.shrinkingCylinderMetric
    (E := EuclideanSpace ℝ (Fin 3)) σ

theorem cylFam_inner {σ : ℝ} (hσ : σ < 1) (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder)
    (v w : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
    (cylFam σ).inner x v w =
      2 * (1 - σ) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x.1 v.1 w.1 +
        v.2 * w.2 :=
  _root_.DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_inner hσ x v w

theorem strongNeckBackgroundMetric_eq_cylFam (ε s : ℝ) (hs : s ≤ 0) :
    strongNeckBackgroundMetric ε s = (cylFam s).restrictOpen (Neck.SpatialNeck.spatialNeckBuffer ε) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hs1 : s < 1 := by linarith
  rw [strongNeckBackgroundMetric_of_nonpos ε s hs, SmoothRiemannianMetric.restrictOpen_inner,
    SmoothRiemannianMetric.restrictOpen_inner]
  exact (Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner s hs1 x.val.1 x.val.2 v.1 w.1 v.2 w.2).trans
    (cylFam_inner hs1 x.val v w).symm

theorem cylFam_chartGram_contDiffOn (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder)
    (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × (EuclideanSpace ℝ (Fin 2) × ℝ) => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (cylFam q.1) x i j q.2)
      (Ioo (-3 : ℝ) 1 ×ˢ interior (extChartAt DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x).target) := by
  have hS := _root_.DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_isSolutionOn_interval
    (E := EuclideanSpace ℝ (Fin 3)) (show (-3 : ℝ) < 1 by norm_num) le_rfl
  exact hS.smoothMetric.chartGramOnE_contDiffOn (J := Ioo (-3) 1) (fun _ ht => ht) x i j

def posOr (a : ℝ) : ℝ := if 0 < a then a else 1

theorem posOr_pos (a : ℝ) : 0 < posOr a := by
  unfold posOr
  split_ifs with h
  · exact h
  · exact one_pos

private theorem posOr_of_pos {a : ℝ} (h : 0 < a) : posOr a = a := by
  simp [posOr, h]

def cyl2 (σ c : ℝ) : SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder :=
  (scaleMetric (posOr (2 * (1 - σ))) (posOr_pos _)
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod
    (scaleMetric (posOr c) (posOr_pos _) (euclideanMetric (E := ℝ)))

theorem cyl2_inner {σ c : ℝ} (hσ : σ < 1) (hc : 0 < c) (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder)
    (v w : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
    (cyl2 σ c).inner x v w =
      2 * (1 - σ) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x.1 v.1 w.1 +
        c * (v.2 * w.2) := by
  rw [cyl2, SmoothRiemannianMetric.prod_inner]
  erw [scaleMetric_inner, scaleMetric_inner]
  rw [posOr_of_pos (by linarith : (0 : ℝ) < 2 * (1 - σ)), posOr_of_pos hc]
  change _ + c * inner ℝ (v.2 : ℝ) (w.2 : ℝ) = _
  rw [RCLike.inner_apply, conj_trivial]
  ring

theorem cyl2_one {σ : ℝ} (hσ : σ < 1) : cyl2 σ 1 = cylFam σ := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [cyl2_inner hσ one_pos, cylFam_inner hσ]
  ring

theorem cyl2_chartGram_eq {σ c : ℝ} (hσ : σ < 1) (hc : 0 < c) (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder)
    (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)))
    (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (cyl2 σ c) x i j z =
      (2 * (2 * (1 - σ)) - c) * DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (cylFam (1 / 2)) x i j z +
        2 * (c - 2 * (1 - σ)) * DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (cylFam (3 / 4)) x i j z := by
  simp only [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
  rw [cyl2_inner hσ hc, cylFam_inner (by norm_num), cylFam_inner (by norm_num)]
  ring

theorem cyl2_chartGram_contDiffOn (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder)
    (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (cyl2 q.1.1 q.1.2) x i j q.2)
      ((Ioo (-3 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) ×ˢ
        interior (extChartAt DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x).target) := by
  let V := interior (extChartAt DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x).target
  have hG (σ₀ : ℝ) (h0 : σ₀ ∈ Ioo (-3 : ℝ) 1) :
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (cylFam σ₀) x i j q.2) ((Ioo (-3 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) ×ˢ V) :=
    ((cylFam_chartGram_contDiffOn x i j).comp
      ((contDiff_const.prodMk contDiff_snd).contDiffOn) (fun q hq => by exact ⟨h0, hq.2⟩)).congr
      fun _ _ => rfl
  have hA : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) =>
      2 * (2 * (1 - q.1.1)) - q.1.2) := by fun_prop
  have hB : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) =>
      2 * (q.1.2 - 2 * (1 - q.1.1))) := by fun_prop
  refine ((hA.contDiffOn.mul (hG (1 / 2) ⟨by norm_num, by norm_num⟩)).add
    (hB.contDiffOn.mul (hG (3 / 4) ⟨by norm_num, by norm_num⟩))).congr ?_
  rintro ⟨⟨σ, c⟩, z⟩ ⟨⟨hσ, hc⟩, -⟩
  exact cyl2_chartGram_eq hσ.2 hc x i j z

theorem cyl2_metricDerivNorm_continuousOn (r : ℕ) :
    ContinuousOn (fun q : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder =>
      metricDerivNorm r (cyl2 q.1.1.1 q.1.1.2) (cyl2 q.1.2.1.1 q.1.2.1.2)
        (cyl2 q.1.2.2.1 q.1.2.2.2) q.2)
      (((Ioo (-3 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) ×ˢ (Ioo (-3 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) ×ˢ
        (Ioo (-3 : ℝ) 1 ×ˢ Ioi (0 : ℝ))) ×ˢ univ) := by
  let B : Set (ℝ × ℝ) := Ioo (-3 : ℝ) 1 ×ˢ Ioi (0 : ℝ)
  let A : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := B ×ˢ B ×ˢ B
  have hsm (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)))
      (f : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) (hf : ContDiff ℝ ∞ f)
      (hfA : ∀ q ∈ A, f q ∈ B) :
      ContDiffOn ℝ ∞ (fun q : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × (EuclideanSpace ℝ (Fin 2) × ℝ) =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (cyl2 (f q.1).1 (f q.1).2) x i j q.2)
        (A ×ˢ interior (extChartAt DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x).target) := by
    have hc := cyl2_chartGram_contDiffOn x i j
    have hg : ContDiff ℝ ∞ (fun q : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) ×
        (EuclideanSpace ℝ (Fin 2) × ℝ) => (f q.1, q.2)) :=
      (hf.comp contDiff_fst).prodMk contDiff_snd
    exact (hc.comp hg.contDiffOn (fun q hq => by exact ⟨hfA q.1 hq.1, hq.2⟩)).congr fun _ _ => rfl
  have hlocal : ∀ x ∈ (univ : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder),
      ∃ V : Set (EuclideanSpace ℝ (Fin 2) × ℝ), IsOpen V ∧
        extChartAt DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x x ∈ V ∧
        V ⊆ (extChartAt DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x).target ∧
        ∀ i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)),
          ContDiffOn ℝ ∞ (fun q : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) ×
            (EuclideanSpace ℝ (Fin 2) × ℝ) =>
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (cyl2 q.1.1.1 q.1.1.2) x i j q.2) (A ×ˢ V) ∧
          ContDiffOn ℝ ∞ (fun q : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) ×
            (EuclideanSpace ℝ (Fin 2) × ℝ) =>
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (cyl2 q.1.2.1.1 q.1.2.1.2) x i j q.2) (A ×ˢ V) ∧
          ContDiffOn ℝ ∞ (fun q : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) ×
            (EuclideanSpace ℝ (Fin 2) × ℝ) =>
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (cyl2 q.1.2.2.1 q.1.2.2.2) x i j q.2) (A ×ˢ V) := by
    intro x _
    have hopen : IsOpen (extChartAt DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x).target :=
      isOpen_extChartAt_target x
    refine ⟨interior (extChartAt DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x).target, isOpen_interior, ?_,
      interior_subset, fun i j => ⟨?_, ?_, ?_⟩⟩
    · rw [hopen.interior_eq]
      exact mem_extChartAt_target x
    · exact hsm x i j (fun q => q.1) contDiff_fst fun q hq => hq.1
    · exact hsm x i j (fun q => q.2.1) contDiff_snd.fst fun q hq => hq.2.1
    · exact hsm x i j (fun q => q.2.2) contDiff_snd.snd fun q hq => hq.2.2
  exact metricDerivNorm_joint_continuousOn
    (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => cyl2 q.1.1 q.1.2)
    (fun q => cyl2 q.2.1.1 q.2.1.2) (fun q => cyl2 q.2.2.1 q.2.2.2) hlocal r

def cylBox : Set (ℝ × ℝ) := Icc (-2 : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) 2

private theorem s16h_box_sub {a : ℝ × ℝ} (ha : a ∈ cylBox) :
    a ∈ Ioo (-3 : ℝ) 1 ×ˢ Ioi (0 : ℝ) :=
  ⟨⟨by linarith [ha.1.1], by linarith [ha.1.2]⟩, by
    change (0 : ℝ) < a.2
    linarith [ha.2.1]⟩

theorem exists_cyl2_shift_small (r : ℕ) {K : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ a b c : ℝ × ℝ, a ∈ cylBox → b ∈ cylBox → c ∈ cylBox →
      |a.1 - b.1| < η → |a.2 - b.2| < η → ∀ x ∈ K,
        metricDerivNorm r (cyl2 a.1 a.2) (cyl2 b.1 b.2) (cyl2 c.1 c.2) x < δ := by
  have hbox : IsCompact cylBox := isCompact_Icc.prod isCompact_Icc
  have hA : IsCompact ((cylBox ×ˢ cylBox ×ˢ cylBox) ×ˢ K) :=
    (hbox.prod (hbox.prod hbox)).prod hK
  have hsub : (cylBox ×ˢ cylBox ×ˢ cylBox) ×ˢ K ⊆
      (((Ioo (-3 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) ×ˢ (Ioo (-3 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) ×ˢ
        (Ioo (-3 : ℝ) 1 ×ˢ Ioi (0 : ℝ))) ×ˢ univ) := by
    rintro ⟨⟨a, b, c⟩, x⟩ ⟨⟨ha, hb, hc⟩, -⟩
    exact ⟨⟨s16h_box_sub ha, s16h_box_sub hb, s16h_box_sub hc⟩, mem_univ _⟩
  have hunif := hA.uniformContinuousOn_of_continuous
    ((cyl2_metricDerivNorm_continuousOn r).mono hsub)
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨η, hη, h⟩ := hunif δ hδ
  refine ⟨η, hη, fun a b c ha hb hc h1 h2 x hx => ?_⟩
  have hdist : dist ((a, b, c), x) ((b, b, c), x) < η := by
    have hab : dist a b < η := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt h1 h2
    refine lt_of_le_of_lt ?_ hab
    simp [Prod.dist_eq]
  have hh := h _ ⟨⟨ha, hb, hc⟩, hx⟩ _ ⟨⟨hb, hb, hc⟩, hx⟩ hdist
  rw [DerivativeNorm.metricDerivNorm_self, Real.dist_eq, sub_zero] at hh
  exact (le_abs_self _).trans_lt hh

private theorem s16h_norm_iterCov_eq (ε : ℝ)
    (h g : SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (Neck.SpatialNeck.spatialNeckBuffer ε)) (j : ℕ)
    (hj : 1 ≤ j) (x : Neck.SpatialNeck.spatialNeckBuffer ε) :
    Real.sqrt (normSq0S g x (2 + j) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov g 2 (Connection.MetricCompatibility.Tensor.metricTensorField h) j x)) =
      metricDerivNorm j h g g x := by
  classical
  obtain ⟨b, hb⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis g x
  rw [DerivativeNorm.metricDerivNorm_eq_iterCov h g g j b (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal g b hb)]
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov_sub, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov_metric_zero, sub_zero]

private theorem s16h_box_weighted_le {a b : ℝ × ℝ}
    (ha : a ∈ cylBox) (hb : b ∈ cylBox) {R Z : ℝ}
    (hR : 0 ≤ R) (hZ : 0 ≤ Z) :
    2 * (1 - a.1) * R + a.2 * Z ≤ 6 * (2 * (1 - b.1) * R + b.2 * Z) := by
  have h1 : 2 * (1 - a.1) ≤ 6 * (2 * (1 - b.1)) := by
    linarith only [ha.1.1, hb.1.2]
  have h2 : a.2 ≤ 6 * b.2 := by
    linarith only [ha.2.2, hb.2.1]
  calc
    2 * (1 - a.1) * R + a.2 * Z ≤
        (6 * (2 * (1 - b.1))) * R + (6 * b.2) * Z :=
      add_le_add (mul_le_mul_of_nonneg_right h1 hR) (mul_le_mul_of_nonneg_right h2 hZ)
    _ = 6 * (2 * (1 - b.1) * R + b.2 * Z) := by ring

theorem exists_cyl2_reference_bound (ε : ℝ) (p : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a ∈ cylBox, ∀ b ∈ cylBox,
      ∀ A B : SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (Neck.SpatialNeck.spatialNeckBuffer ε),
      ∀ r ≤ p, ∀ x : Neck.SpatialNeck.spatialNeckBuffer ε,
        metricDerivNorm r A B ((cyl2 b.1 b.2).restrictOpen (Neck.SpatialNeck.spatialNeckBuffer ε)) x ≤
          D * ∑ k ∈ Finset.range (p + 1),
            metricDerivNorm k A B ((cyl2 a.1 a.2).restrictOpen (Neck.SpatialNeck.spatialNeckBuffer ε)) x := by
  let U := Neck.SpatialNeck.spatialNeckBuffer ε
  let K₀ : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder := univ ×ˢ Icc (-(ε⁻¹ + 1)) (ε⁻¹ + 1)
  have hK₀ : IsCompact K₀ := isCompact_univ.prod isCompact_Icc
  have hUK (x : U) : x.val ∈ K₀ := by
    have hx := x.2
    change -ε⁻¹ - 1 < x.val.2 ∧ x.val.2 < ε⁻¹ + 1 at hx
    exact ⟨mem_univ _, by linarith [hx.1], by linarith [hx.2]⟩
  have hbox : IsCompact cylBox := isCompact_Icc.prod isCompact_Icc
  have hbd (j : ℕ) : ∃ M₀ : ℝ, ∀ q ∈ cylBox ×ˢ cylBox, ∀ y ∈ K₀,
      metricDerivNorm j (cyl2 q.1.1 q.1.2) (cyl2 q.2.1 q.2.2)
        (cyl2 q.2.1 q.2.2) y ≤ M₀ := by
    have hcont : ContinuousOn (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder =>
        metricDerivNorm j (cyl2 q.1.1.1 q.1.1.2) (cyl2 q.1.2.1 q.1.2.2)
          (cyl2 q.1.2.1 q.1.2.2) q.2)
        ((cylBox ×ˢ cylBox) ×ˢ K₀) := by
      refine (cyl2_metricDerivNorm_continuousOn j).comp
        (f := fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder =>
          ((q.1.1, q.1.2, q.1.2), q.2))
        ((continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_fst.snd)).prodMk
          continuous_snd).continuousOn ?_
      rintro ⟨⟨a, b⟩, y⟩ ⟨⟨ha, hb⟩, -⟩
      exact ⟨⟨s16h_box_sub ha, s16h_box_sub hb, s16h_box_sub hb⟩, mem_univ _⟩
    obtain ⟨M₀, hM₀⟩ := ((hbox.prod hbox).prod hK₀).exists_bound_of_continuousOn hcont
    refine ⟨M₀, fun q hq y hy => ?_⟩
    have h1 := hM₀ (q, y) ⟨hq, hy⟩
    rw [Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  choose M₀ hM₀ using hbd
  let Mt : ℝ := ∑ j ∈ Finset.range (p + 1), |M₀ j|
  let Bc : ℝ := Real.sqrt (6 ^ (2 + p)) * Mt
  have hBc : 0 ≤ Bc :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  obtain ⟨D, hD, hbound⟩ := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.exists_uniform_metric_deriv_norm_reference_bound
    (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel) (M := U) p (show (1 : ℝ) ≤ 6 by norm_num) hBc
  refine ⟨D, hD, fun a ha b hb A B r hr x => ?_⟩
  have ha1 : a.1 < 1 := (s16h_box_sub ha).1.2
  have hb1 : b.1 < 1 := (s16h_box_sub hb).1.2
  have ha2 : 0 < a.2 := (s16h_box_sub ha).2
  have hb2 : 0 < b.2 := (s16h_box_sub hb).2
  have heq : ∀ y ∈ (univ : Set U), ∀ v : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel y,
      (6 : ℝ)⁻¹ * ((cyl2 a.1 a.2).restrictOpen U).inner y v v ≤
          ((cyl2 b.1 b.2).restrictOpen U).inner y v v ∧
        ((cyl2 b.1 b.2).restrictOpen U).inner y v v ≤
          6 * ((cyl2 a.1 a.2).restrictOpen U).inner y v v := by
    intro y _ v
    have e1 : ((cyl2 a.1 a.2).restrictOpen U).inner y v v =
        2 * (1 - a.1) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y.val.1 v.1
          v.1 + a.2 * (v.2 * v.2) := by
      rw [SmoothRiemannianMetric.restrictOpen_inner]
      exact cyl2_inner ha1 ha2 y.val v v
    have e2 : ((cyl2 b.1 b.2).restrictOpen U).inner y v v =
        2 * (1 - b.1) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y.val.1 v.1
          v.1 + b.2 * (v.2 * v.2) := by
      rw [SmoothRiemannianMetric.restrictOpen_inner]
      exact cyl2_inner hb1 hb2 y.val v v
    rw [e1, e2]
    have hR := metric_inner_self_nonneg (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
      y.val.1 v.1
    have hv := mul_self_nonneg v.2
    constructor
    · rw [inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
      exact s16h_box_weighted_le ha hb hR hv
    · exact s16h_box_weighted_le hb ha hR hv
  have hEq : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (univ : Set U) ((cyl2 a.1 a.2).restrictOpen U)
      ((cyl2 b.1 b.2).restrictOpen U) 6 := ⟨by norm_num, heq⟩
  have hbB : ∀ y ∈ (univ : Set U), ∀ j : ℕ, 1 ≤ j → j ≤ p →
      Real.sqrt (normSq0S ((cyl2 b.1 b.2).restrictOpen U) y (2 + j)
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov ((cyl2 a.1 a.2).restrictOpen U) 2
          (Connection.MetricCompatibility.Tensor.metricTensorField ((cyl2 b.1 b.2).restrictOpen U)) j y)) ≤ Bc := by
    intro y _ j hj1 hjp
    calc _ ≤ Real.sqrt (6 ^ (2 + j)) * Real.sqrt (normSq0S ((cyl2 a.1 a.2).restrictOpen U)
            y (2 + j) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov ((cyl2 a.1 a.2).restrictOpen U) 2
              (Connection.MetricCompatibility.Tensor.metricTensorField ((cyl2 b.1 b.2).restrictOpen U)) j y)) :=
          hEq.sqrt_normSq0S_le (mem_univ y) _
      _ = Real.sqrt (6 ^ (2 + j)) * metricDerivNorm j (cyl2 b.1 b.2) (cyl2 a.1 a.2)
            (cyl2 a.1 a.2) y.val := by
          rw [s16h_norm_iterCov_eq ε _ _ j hj1 y, DerivativeNorm.Restriction.metricDerivNorm_restrictOpen]
      _ ≤ Real.sqrt (6 ^ (2 + p)) * Mt := by
          apply mul_le_mul (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) (by omega)))
            _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          exact ((hM₀ j (b, a) ⟨hb, ha⟩ y.val (hUK y)).trans (le_abs_self _)).trans
            (Finset.single_le_sum (f := fun k => |M₀ k|) (fun k _ => abs_nonneg (M₀ k))
              (Finset.mem_range.mpr (by omega)))
  exact hbound univ isOpen_univ _ _ heq hbB A B r hr x (mem_univ x)

end DifferentialGeometry.RicciFlow.LongTime
