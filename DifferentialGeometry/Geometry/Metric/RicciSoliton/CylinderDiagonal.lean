module

public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.DistancePullback
public import DifferentialGeometry.Geometry.Metric.Product.Completeness
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderQuotients
public import DifferentialGeometry.Geometry.Metric.Scaling.EuclideanBalls
public import DifferentialGeometry.Geometry.Neck.CollarMetricControl
public import DifferentialGeometry.Geometry.Neck.CylinderReferenceModel
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
public import DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient

public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Homotopy.LoopModel

private theorem ofReal_abs_snd_sub_le
    (p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    ENNReal.ofReal |p.2 - q.2| ≤
      riemannianEDistOf (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) roundThreeCylinderShrinkerMetric p q := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have heq : roundThreeCylinderShrinkerMetric =
      roundTwoSphereShrinkerMetric.prod (standardEuclideanMetric ℝ) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rfl
  rw [heq]
  have h := riemannianEDistOf_snd_le_prod roundTwoSphereShrinkerMetric
    (standardEuclideanMetric ℝ) p q
  simpa only [riemannianEDistOf_standardEuclideanMetric, edist_dist, Real.dist_eq] using h

private theorem cylinder_reference_zero_eq_shrinker :
    Neck.cylinderReference.metric 0 = roundThreeCylinderShrinkerMetric := by
  apply SmoothRiemannianMetric.ext_inner
  rintro ⟨y, s⟩ ⟨v, a⟩ ⟨w, b⟩
  change (cylinderMetric (scaleMetric (max (2 * (1 - 0)) 1) _
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))).inner
      (y, s) (v, a) (w, b) = _
  erw [cylinderMetric_inner, roundThreeCylinderShrinkerMetric, SmoothRiemannianMetric.prod_inner,
    roundTwoSphereShrinkerMetric, roundSphereShrinkerMetric, scaleMetric_inner,
    scaleMetric_inner, roundSphereShrinkerRadius_sq (by decide : 2 ≤ 2),
    DifferentialGeometry.euclideanMetric_inner]
  norm_num
  change a * b = b * a
  exact mul_comm a b

theorem cylinderDiagonalQuotientMap_edist_le
    (z w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    riemannianEDistOf cylinderDiagonalQuotientMetric
      (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap z) (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap w) ≤
        riemannianEDistOf roundThreeCylinderShrinkerMetric z w := by
  have hquad : ∀ x v,
      cylinderDiagonalQuotientMetric.inner (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
          DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
          DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x v) ≤
        (1 : ℝ) * roundThreeCylinderShrinkerMetric.inner x v v := by
    intro x v
    rw [one_mul]
    have h := congrArg
      (fun g : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) => g.inner x v v)
        localPullMetric_cylinderDiagonalQuotientMetric
    rw [localPullMetric_inner] at h
    exact h.le
  have h := edistOf_le_of_quad_of_localDiffeomorph
    roundThreeCylinderShrinkerMetric cylinderDiagonalQuotientMetric
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph
    zero_lt_one hquad z w
  simpa only [Real.sqrt_one, _root_.ENNReal.ofReal_one, one_mul] using h

private theorem cylinderReference_axial_edist_le_static (C : Neck.CylinderReference)
    (p : Sphere 2) (a b : ℝ) :
    riemannianEDistOf (C.metric 0) (p, a) (p, b) ≤ ENNReal.ofReal |a - b| := by
  have hforward (a b : ℝ) (hab : a ≤ b) :
      riemannianEDistOf (C.metric 0) (p, a) (p, b) ≤ ENNReal.ofReal (b - a) := by
    have hcurve : ContMDiffOn 𝓘(ℝ, ℝ) Neck.CylinderModel 1 (fun s : ℝ => (p, s)) (Icc a b) :=
      contMDiffOn_const.prodMk contMDiffOn_id
    exact (edistOf_le_metricPathELength (C.metric 0) hab hcurve).trans
      (C.axial_metricPathELength_le p a b)
  rcases le_total a b with hab | hba
  · simpa only [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] using hforward a b hab
  · rw [riemannianEDistOf_comm]
    simpa only [abs_of_nonneg (sub_nonneg.mpr hba)] using hforward b a hba

private theorem exists_cylinderReference_axial_distance_error_static :
    ∃ D : ℝ, 0 < D ∧ ∀ (C : Neck.CylinderReference) (x y : Neck.Cylinder),
      |((riemannianEDistOf (C.metric 0) x y).toReal - |x.2 - y.2|)| ≤ D := by
  obtain ⟨B, hB, hpaths⟩ := exists_roundSphere_path_length_bound
  refine ⟨Real.sqrt 2 * B, mul_pos (Real.sqrt_pos.mpr (by norm_num)) hB, ?_⟩
  intro C x y
  obtain ⟨gamma, hg0, hg1, hg, hlen⟩ := hpaths x.1 y.1
  have htrans : riemannianEDistOf (C.metric 0) x (y.1, x.2) ≤
      ENNReal.ofReal (Real.sqrt 2 * B) := by
    have hcurve : ContMDiffOn 𝓘(ℝ, ℝ) Neck.CylinderModel 1 (fun s : ℝ => (gamma s, x.2)) (Icc 0 1) :=
      hg.prodMk contMDiffOn_const
    have hh := edistOf_le_metricPathELength (C.metric 0) (by norm_num : (0 : ℝ) ≤ 1) hcurve
    rw [hg0, hg1] at hh
    exact hh.trans ((C.transverse_length_le x.2 hg).trans
      ((mul_le_mul' le_rfl hlen.le).trans_eq
        (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm))
  have hupper : riemannianEDistOf (C.metric 0) x y ≤
      ENNReal.ofReal (Real.sqrt 2 * B + |x.2 - y.2|) := by
    have hh := (riemannianEDistOf_triangle (C.metric 0) x (y.1, x.2) y).trans
      (add_le_add htrans (cylinderReference_axial_edist_le_static C y.1 x.2 y.2))
    simpa only [ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) hB.le) (abs_nonneg _)] using hh
  have hfin : riemannianEDistOf (C.metric 0) x y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  have hlower := ENNReal.toReal_mono hfin (C.height_edist_le x y)
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hlower
  have hupper' := ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB.le) (abs_nonneg _)) hupper
  rw [abs_le]
  constructor <;> linarith [mul_pos (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)) hB]

theorem exists_cylinderDiagonalQuotient_distance_upper_constant :
    ∃ B : ℝ, 0 < B ∧ ∀ z w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
      (riemannianEDistOf cylinderDiagonalQuotientMetric
        (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap z) (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap w)).toReal ≤
          abs (|z.2| - |w.2|) + B := by
  obtain ⟨B, hB, herror⟩ := exists_cylinderReference_axial_distance_error_static
  refine ⟨B, hB, ?_⟩
  intro z w
  have hup (a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
      (riemannianEDistOf cylinderDiagonalQuotientMetric
        (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap a) (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap b)).toReal ≤
          |a.2 - b.2| + B := by
    have hfin := riemannianEDistOf_ne_top (Neck.cylinderReference.metric 0) a b
    have hproj := cylinderDiagonalQuotientMap_edist_le a b
    rw [← cylinder_reference_zero_eq_shrinker] at hproj
    have h := ENNReal.toReal_mono hfin hproj
    have he := (abs_le.mp (herror Neck.cylinderReference a b)).2
    linarith
  have hflip (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph p) = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p :=
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_eq_iff.mpr (Or.inr rfl)
  rcases le_total 0 z.2 with hz | hz <;> rcases le_total 0 w.2 with hw | hw
  · simpa only [abs_of_nonneg hz, abs_of_nonneg hw] using hup z w
  · have h := hup z (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph w)
    rw [hflip] at h
    rw [DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph_apply] at h
    change _ ≤ |z.2 - -w.2| + B at h
    simpa only [abs_of_nonneg hz, abs_of_nonpos hw] using h
  · have h := hup (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph z) w
    rw [hflip] at h
    rw [DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph_apply] at h
    change _ ≤ |-z.2 - w.2| + B at h
    simpa only [abs_of_nonpos hz, abs_of_nonneg hw] using h
  · simpa only [abs_of_nonpos hz, abs_of_nonpos hw, neg_sub_neg, abs_sub_comm] using hup z w

theorem exists_cylinderDiagonalQuotient_slab_ball_bound :
    ∃ B : ℝ, 0 < B ∧
      ∀ (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) (R r : ℝ),
        max |z.2| (R - |z.2|) + B < 2 * r →
        DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (Set.univ ×ˢ Set.Icc (-R) R) ⊆
          riemannianBallOf cylinderDiagonalQuotientMetric
            (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap z) (2 * r) := by
  obtain ⟨B, hB, hup⟩ := exists_cylinderDiagonalQuotient_distance_upper_constant
  refine ⟨B, hB, ?_⟩
  intro z R r hr
  rintro q ⟨w, hw, rfl⟩
  have hwR : |w.2| ≤ R := abs_le.mpr hw.2
  have hheight : abs (|z.2| - |w.2|) ≤ max |z.2| (R - |z.2|) := by
    rw [abs_le]
    constructor
    · linarith [le_max_right |z.2| (R - |z.2|)]
    · linarith [le_max_left |z.2| (R - |z.2|), abs_nonneg w.2]
  have hdist := (hup z w).trans (add_le_add_left hheight B)
  have hfiniteSource : riemannianEDistOf roundThreeCylinderShrinkerMetric z w ≠ ⊤ := by
    rw [← cylinder_reference_zero_eq_shrinker]
    exact riemannianEDistOf_ne_top (Neck.cylinderReference.metric 0) z w
  have hfinite : riemannianEDistOf cylinderDiagonalQuotientMetric
      (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap z) (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap w) ≠ ⊤ :=
    ne_top_of_le_ne_top hfiniteSource (cylinderDiagonalQuotientMap_edist_le z w)
  exact (ENNReal.lt_ofReal_iff_toReal_lt hfinite).mpr (hdist.trans_lt hr)

open DifferentialGeometry.Topology.Homotopy.LoopModel

theorem ofReal_abs_abs_snd_sub_le_diagonalQuotient_edist
    (p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    ENNReal.ofReal (abs (|p.2| - |q.2|)) ≤
      riemannianEDistOf cylinderDiagonalQuotientMetric
        (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p) (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap q) := by
  apply le_edistOf_of_coveringMap_localPullMetric roundThreeCylinderShrinkerMetric
    cylinderDiagonalQuotientMetric DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isCoveringMap localPullMetric_cylinderDiagonalQuotientMetric
    p (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap q)
  intro w hw
  have habs : |w.2| = |q.2| := by
    rcases DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_eq_iff.mp hw with h | h
    · rw [h]
    · rw [h, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph_apply]
      exact abs_neg q.2
  calc
    ENNReal.ofReal (abs (|p.2| - |q.2|)) = ENNReal.ofReal (abs (|p.2| - |w.2|)) := by rw [habs]
    _ ≤ ENNReal.ofReal |p.2 - w.2| := ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le _ _)
    _ ≤ riemannianEDistOf roundThreeCylinderShrinkerMetric p w := ofReal_abs_snd_sub_le p w

theorem abs_abs_snd_sub_le_diagonalQuotient_distance
    (p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    abs (|p.2| - |q.2|) ≤
      (riemannianEDistOf cylinderDiagonalQuotientMetric
        (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p) (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap q)).toReal := by
  have hsource : riemannianEDistOf roundThreeCylinderShrinkerMetric p q ≠ ⊤ :=
    riemannianEDistOf_ne_top roundThreeCylinderShrinkerMetric p q
  have hfin := ne_top_of_le_ne_top hsource (cylinderDiagonalQuotientMap_edist_le p q)
  have h := ENNReal.toReal_mono hfin (ofReal_abs_abs_snd_sub_le_diagonalQuotient_edist p q)
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Scaling
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]

private theorem diagonal_metric_edist_eq
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ M)
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g d = cylinderDiagonalQuotientMetric)
    (p q : Neck.Cylinder) :
    riemannianEDistOf g (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap q)) =
      riemannianEDistOf cylinderDiagonalQuotientMetric
        (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p) (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap q) := by
  have h := edistOf_pullbackMetricCross g d
    (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p) (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap q)
  rw [hmetric] at h
  exact h.symm

private theorem diagonal_tube_distance_lower
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ M)
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g d = cylinderDiagonalQuotientMetric)
    (p : Neck.Cylinder) {L R : ℝ} {y : M}
    (hy : y ∈ d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L R))) :
    L - |p.2| ≤ Neck.metricDistance g (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) y := by
  obtain ⟨q,⟨w,hw,rfl⟩,rfl⟩ := hy
  have hlower := abs_abs_snd_sub_le_diagonalQuotient_distance p w
  unfold Neck.metricDistance
  rw [diagonal_metric_edist_eq g d hmetric]
  have hwL : L ≤ w.2 := hw.2.1
  linarith [le_abs_self w.2, neg_le_abs (|p.2| - |w.2|)]

private theorem diagonal_ball_subset_slab
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ M)
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g d = cylinderDiagonalQuotientMetric)
    (p : Neck.Cylinder) {R r : ℝ} (hr : r ≤ R - |p.2|) :
    riemannianBallOf g (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) r ⊆
      d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-R) R)) := by
  intro y hy
  obtain ⟨q,rfl⟩ := d.surjective y
  obtain ⟨w,rfl⟩ := DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_surjective q
  have hdist := ENNReal.toReal_lt_of_lt_ofReal hy
  change (riemannianEDistOf g (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p))
    (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap w))).toReal < r at hdist
  rw [diagonal_metric_edist_eq g d hmetric] at hdist
  have hlower := abs_abs_snd_sub_le_diagonalQuotient_distance p w
  have hheight : |w.2| ≤ R := by
    linarith [neg_le_abs (|p.2| - |w.2|)]
  exact ⟨DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap w,⟨w,⟨mem_univ _,abs_le.mp hheight⟩,rfl⟩,rfl⟩

private theorem diagonal_slab_margin_arithmetic
    (a B m : ℝ) (ha : 0 ≤ a) (hB : 0 < B) (hm : 10000 ≤ m) :
    let L := 3 * a + B + m + 1
    a < L ∧ m < L - a ∧
      ∀ w : ℝ, 0 < w →
        let R := L + w
        let r := R - a
        L < R ∧ 1 ≤ r ∧ max a r + B < 2 * r := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · linarith only [ha, hB, hm]
  · linarith only [ha, hB]
  · intro w hw
    refine ⟨?_, ?_, ?_⟩
    · linarith only [hw]
    · linarith only [ha, hB, hm, hw]
    · have hra : a ≤ 3 * a + B + m + 1 + w - a := by
        linarith only [ha, hB, hm, hw]
      rw [max_eq_right hra]
      linarith only [ha, hm, hw]

theorem exists_diagonal_quotient_ball_slab_sandwich
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ M)
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g d = cylinderDiagonalQuotientMetric)
    (p : Neck.Cylinder) (H : ℝ) :
    ∃ L : ℝ, |p.2| < L ∧ max 10000 H < L - |p.2| ∧
      ∀ w : ℝ, 0 < w →
      ∃ R r : ℝ, R = L + w ∧ L < R ∧ 1 ≤ r ∧
      riemannianBallOf g (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) r ⊆
        d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-R) R)) ∧
      d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-R) R)) ⊆
        riemannianBallOf g (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) (2 * r) ∧
      ∀ y ∈ d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L R)),
        max 10000 H < Neck.metricDistance g (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) y := by
  obtain ⟨B,hB,hupper⟩ := exists_cylinderDiagonalQuotient_slab_ball_bound
  let a := |p.2|
  let m := max (10000 : ℝ) H
  let L := 3 * a + B + m + 1
  have ha : 0 ≤ a := abs_nonneg _
  have hm : 10000 ≤ m := le_max_left _ _
  obtain ⟨hL, hml, hbounds⟩ := diagonal_slab_margin_arithmetic a B m ha hB hm
  refine ⟨L,hL,hml,?_⟩
  intro w hw
  let R := L + w
  let r := R - a
  obtain ⟨hLR, hr, hmargin⟩ := hbounds w hw
  refine ⟨R,r,rfl,hLR,hr,?_,?_,?_⟩
  · exact diagonal_ball_subset_slab g d hmetric p le_rfl
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨v,hv,rfl⟩ := hq
    have hup := hupper p R r hmargin ⟨v,hv,rfl⟩
    change riemannianEDistOf g (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p))
      (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap v)) < ENNReal.ofReal (2 * r)
    rw [diagonal_metric_edist_eq g d hmetric]
    exact hup
  · intro y hy
    have hlow := diagonal_tube_distance_lower g d hmetric p hy
    change m < _
    exact hml.trans_le hlow

end DifferentialGeometry.Geometry.Metric
