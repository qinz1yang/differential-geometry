module

public import DifferentialGeometry.Geometry.Geodesic.CompleteMetricMinimizingCurve
public import DifferentialGeometry.Geometry.Neck.SpatialNeckCoreCurves
public import DifferentialGeometry.Geometry.Neck.Spatial
public import DifferentialGeometry.Geometry.Neck.SpatialRegionBall
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Geometry.Metric.Product.UnitCylinderSphereLength

@[expose] public section

open DifferentialGeometry.Geometry.Geodesic

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff _root_.Topology ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance ambientNeckC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace SpatialNeck.SpatialNeckWitness

variable {h : SmoothRiemannianMetric I N} {yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere}
  {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)

theorem exists_minimizing_core_lift (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x y : spatialNeckBuffer epsilon)
    (hx : |x.val.2| ≤ 5 * Real.pi) (hy : |y.val.2| ≤ 5 * Real.pi) :
    ∃ β : ℝ → spatialNeckBuffer epsilon,
      ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel 1 β (Icc 0 1) ∧
      β 0 = x ∧ β 1 = y ∧
      (∀ t ∈ Icc (0 : ℝ) 1, β t ∈ spatialNeckClosedCore epsilon) ∧
      metricPathELength (I := I) h ((W.embedding : spatialNeckBuffer epsilon → N) ∘ β) 0 1 =
        riemannianEDistOf (I := I) h (W.embedding x) (W.embedding y) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [W.dimension_three]; norm_num⟩
  have hfin : riemannianEDistOf (I := I) h (W.embedding x) (W.embedding y) ≠ ⊤ :=
    ne_of_lt ((W.band_edist_lt hsmall x y hx hy).trans_le le_top)
  obtain ⟨γ, hγ, hγ0, hγ1, hlength⟩ :=
    completeMetric_exists_minimizing_curve h W.complete (W.embedding x) (W.embedding y) hfin
  have hcore := W.minimizing_curve_stays_core hsmall x y hx hy hγ hγ0 hlength
  obtain ⟨β, hβ, hβcore, hβeq⟩ := W.lift_core_curve hγ hcore
  have hβ0 : β 0 = x := W.smooth_embedding.isEmbedding.injective
    ((hβeq 0 ⟨le_rfl, zero_le_one⟩).trans hγ0)
  have hβ1 : β 1 = y := W.smooth_embedding.isEmbedding.injective
    ((hβeq 1 ⟨zero_le_one, le_rfl⟩).trans hγ1)
  have hsame : metricPathELength (I := I) h
      ((W.embedding : spatialNeckBuffer epsilon → N) ∘ β) 0 1 =
      metricPathELength (I := I) h γ 0 1 := by
    let _ : RiemannianBundle (fun q : N => TangentSpace I q) := ⟨h.toRiemannianMetric⟩
    exact Manifold.pathELength_congr hβeq
  exact ⟨β, hβ, hβ0, hβ1, hβcore, hsame.trans hlength⟩

theorem band_axial_edist_lower (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x y : spatialNeckBuffer epsilon)
    (hx : |x.val.2| ≤ 5 * Real.pi) (hy : |y.val.2| ≤ 5 * Real.pi) :
    ENNReal.ofReal (11 / 12 * spatialNeckScale h p * |y.val.2 - x.val.2|) ≤
      riemannianEDistOf (I := I) h (W.embedding x) (W.embedding y) := by
  obtain ⟨β, hβ, hβ0, hβ1, hcore, hlength⟩ := W.exists_minimizing_core_lift hsmall x y hx hy
  have hlower := DifferentialGeometry.Geometry.spatialNeck_axial_displacement_le_pathELength W hsmall zero_le_one hβ hcore
  rw [hβ0, hβ1, hlength] at hlower
  exact hlower

theorem band_antipodal_edist_lower (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x y : spatialNeckBuffer epsilon)
    (hx : |x.val.2| ≤ 5 * Real.pi) (hy : |y.val.2| ≤ 5 * Real.pi)
    (hanti : y.val.1 = -x.val.1) :
    ENNReal.ofReal (11 / 12 * spatialNeckScale h p * Real.pi) ≤
      riemannianEDistOf (I := I) h (W.embedding x) (W.embedding y) := by
  obtain ⟨β, hβ, hβ0, hβ1, hcore, hlength⟩ := W.exists_minimizing_core_lift hsmall x y hx hy
  have hanti' : (β 1).val.1 = -(β 0).val.1 := by rw [hβ0, hβ1]; exact hanti
  have hsphere := DifferentialGeometry.Geometry.Metric.Product.unitCylinder_antipodal_length_lower_on_open
    (spatialNeckBuffer epsilon) zero_le_one hβ hanti'
  have hscale := spatialNeckScale_pos h p W.scalar_pos
  have hlower := (mul_le_mul_of_nonneg_left hsphere
    (zero_le : 0 ≤ ENNReal.ofReal (11 / 12 * spatialNeckScale h p))).trans
      (DifferentialGeometry.Geometry.spatialNeck_pathLength_bilipschitz W hsmall hβ hcore).1
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 11 / 12 * spatialNeckScale h p),
    hlength] at hlower
  exact hlower

omit [I.Boundaryless] in
theorem slice_edist_upper (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x y : spatialNeckBuffer epsilon)
    (hx : x ∈ spatialNeckClosedCore epsilon) (hy : y ∈ spatialNeckClosedCore epsilon)
    (hslice : y.val.2 = x.val.2) :
    riemannianEDistOf (I := I) h (W.embedding x) (W.embedding y) ≤
      ENNReal.ofReal (13 / 12 * spatialNeckScale h p * Real.pi) := by
  have hupper := W.core_edist_upper hsmall x y hx hy
  simpa only [hslice, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero,
    Real.sqrt_sq Real.pi_pos.le] using hupper

theorem band_axial_length_lower (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x y : spatialNeckBuffer epsilon)
    (hx : |x.val.2| ≤ 5 * Real.pi) (hy : |y.val.2| ≤ 5 * Real.pi)
    {γ : ℝ → N} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hγa : γ a = W.embedding x) (hγb : γ b = W.embedding y) :
    ENNReal.ofReal (11 / 12 * spatialNeckScale h p * |y.val.2 - x.val.2|) ≤
      metricPathELength (I := I) h γ a b := by
  let _ : RiemannianBundle (fun q : N => TangentSpace I q) := ⟨h.toRiemannianMetric⟩
  exact (W.band_axial_edist_lower hsmall x y hx hy).trans
    (Manifold.riemannianEDist_le_pathELength hγ hγa hγb hab)

end SpatialNeck.SpatialNeckWitness

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem SpatialNeck.metricDistance_center_axial_bounds {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {eps : ℝ} {x : M} (nk : SpatialNeck g eps x) {L : ℝ} (hL : 0 < L) (hLeps : L < eps⁻¹) :
    riemannianEDistOf g x (nk.map (nk.center, L)) ≠ ⊤ ∧
      Real.sqrt (1 - eps) * L / Real.sqrt (metricScalarAt g x) ≤
        metricDistance g x (nk.map (nk.center, L)) ∧
      metricDistance g x (nk.map (nk.center, L)) ≤
        Real.sqrt (1 + eps) * L / Real.sqrt (metricScalarAt g x) := by
  have hi : 0 < eps⁻¹ := inv_pos.mpr nk.eps_pos
  have h0 : (0 : ℝ) ∈ Ioo (-eps⁻¹) eps⁻¹ := ⟨by linarith, hi⟩
  have hLm : L ∈ Ioo (-eps⁻¹) eps⁻¹ := ⟨by linarith, hLeps⟩
  have hup := nk.edist_same_fiber_le nk.center h0 hLm
  rw [nk.center_eq, zero_sub, abs_neg, abs_of_pos hL] at hup
  have hfin : riemannianEDistOf g x (nk.map (nk.center, L)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  refine ⟨hfin, ?_, ENNReal.toReal_le_of_le_ofReal (by positivity) hup⟩
  have hsQ : 0 < Real.sqrt (metricScalarAt g x) := Real.sqrt_pos.mpr nk.Q_pos
  have hm : 0 < Real.sqrt (1 - eps) := Real.sqrt_pos.mpr (by linarith [nk.eps_small])
  by_contra hlt
  rw [not_le] at hlt
  have hd0 : 0 ≤ metricDistance g x (nk.map (nk.center, L)) := ENNReal.toReal_nonneg
  set d := metricDistance g x (nk.map (nk.center, L)) with hd
  set sQ := Real.sqrt (metricScalarAt g x)
  set sm := Real.sqrt (1 - eps)
  have hdsm : d * sQ < sm * L := by
    have := (lt_div_iff₀ hsQ).mp hlt
    linarith
  set r := (d * sQ / sm + L) / 2 with hr
  have hq : d * sQ / sm < L := by
    rw [div_lt_iff₀ hm]
    linarith
  have hq0 : 0 ≤ d * sQ / sm := by positivity
  have hrL : r < L := by linarith
  have hr0 : 0 < r := by linarith
  have hdr : d < r * sm / sQ := by
    rw [lt_div_iff₀ hsQ]
    have h1 : d * sQ / sm < r := by linarith
    have h2 := (div_lt_iff₀ hm).mp h1
    linarith
  have hmem : nk.map (nk.center, L) ∈ riemannianBallOf g x (r * sm / sQ) := by
    change riemannianEDistOf g x _ < ENNReal.ofReal _
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hdr
  obtain ⟨⟨w, h⟩, ⟨-, hh⟩, heq⟩ := nk.ball_subset_image_slab hr0 (hrL.trans hLeps) hmem
  have hsrc1 : ((w, h) : Cylinder) ∈ nk.map.source :=
    nk.domain ⟨mem_univ _, by constructor <;> linarith [hh.1, hh.2]⟩
  have hsrc2 : ((nk.center, L) : Cylinder) ∈ nk.map.source := nk.domain ⟨mem_univ _, hLm⟩
  have hpair := (nk.map.left_inv' hsrc1).symm.trans
    ((congrArg nk.map.symm heq).trans (nk.map.left_inv' hsrc2))
  have hhL : h = L := congrArg Prod.snd hpair
  linarith [hh.2]

end DifferentialGeometry.Geometry.Neck
