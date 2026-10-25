import Mathlib.Topology.Connected.TotallyDisconnected
import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Comparison.Splitting.MetricLineLimit
import DifferentialGeometry.Geometry.Exponential.RadialGeodesic
import DifferentialGeometry.Topology.Ends.EscapingComponent
import DifferentialGeometry.Topology.Ends.FiniteEnds
import DifferentialGeometry.Topology.Ends.ProperMaps
import DifferentialGeometry.Topology.Ends.Line
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

set_option autoImplicit false

noncomputable section

open Set Filter Metric Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow

namespace DifferentialGeometry.Geometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_riemannian_metric_line_of_two_ends (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g) (hends : HasAtLeastEnds M 2) :
    ∃ gamma : ℝ → M, ∀ s t : ℝ,
      riemannianEDistOf (I := I) g (gamma s) (gamma t) = ENNReal.ofReal |s - t| := by
  classical
  by_cases hz : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hz
    let : Subsingleton H := I.injective.subsingleton
    let : DiscreteTopology H := inferInstance
    let : DiscreteTopology M := ChartedSpace.discreteTopology H M
    let : Subsingleton M := subsingleton_of_preconnected_totallyDisconnected
    exact (not_hasAtLeastEnds_of_compact (X := M) (by decide : 0 < 2) hends).elim
  · let : NeZero (Module.finrank ℝ E) := ⟨hz⟩
    let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : T3Space M := inferInstance
    let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    let : CompleteSpace M := hcomplete.complete
    have hEnorm : IsMetricNorm (I := I) (M := M) g := fun x v =>
      tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
    let : MetricSpace M := riemMetricSpace (I := I) (M := M)
    let : ProperSpace M := properSpace_riemMetric (I := I) hcomplete.complete g hEnorm
    have hdist (p q : M) : dist p q = (riemannianEDist I p q).toReal :=
      riemMetric_dist_eq (I := I) p q
    have hsegments (p q : M) (hpq : p ≠ q) : ∃ f : ℝ → M,
        LipschitzWith 1 f ∧ f 0 = p ∧ f (dist p q) = q := by
      obtain ⟨v, hv, hlen⟩ := minExp_of_ne_top (I := I) g hEnorm p q
        (riemannianEDist_ne_top (I := I) p q)
      let d : ℝ := dist p q
      have hd : 0 < d := dist_pos.mpr hpq
      let u : TangentSpace I p := d⁻¹ • v
      have hsq : g.inner p v v = d ^ 2 := by
        rw [← Real.sq_sqrt (gInner_self_nonneg (I := I) g p v), hlen, ← hdist p q]
      have hu : g.inner p u u = 1 := by
        dsimp only [u]
        rw [SmoothRiemannianMetric.metric_inner_smul_self (I := I) g p d⁻¹ v, hsq, ← mul_pow,
          inv_mul_cancel₀ hd.ne', one_pow]
      have hsmul : d • u = v := by
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
      let f : ℝ → M := intrinsicGeodesic (I := I) g hEnorm p u
      have hbound (s t : ℝ) (hst : s ≤ t) : dist (f s) (f t) ≤ t - s := by
        have h := intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p u hst
        rw [hu, Real.sqrt_one, one_mul] at h
        have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
        rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hst)] at hr
        simpa only [hdist] using hr
      refine ⟨f, ?_, intrinsicGeodesic_zero (I := I) g hEnorm p u, ?_⟩
      · apply LipschitzWith.of_dist_le_mul
        intro s t
        rcases le_total s t with hst | hts
        · simpa only [NNReal.coe_one, one_mul, Real.dist_eq,
            abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] using hbound s t hst
        · simpa only [NNReal.coe_one, one_mul, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr hts), dist_comm] using hbound t s hts
      · calc
          _ = expMapIntrinsic (I := I) g hEnorm p (d • u) := by
            rw [expMapIntrinsic_def]
            exact (intrinsicGeodesic_smul (I := I) g hEnorm p u d).symm
          _ = q := by rw [hsmul, hv]
    obtain ⟨gamma, hgamma⟩ :=
      _root_.DifferentialGeometry.exists_isometry_of_two_ends_of_segments hsegments hends
    refine ⟨gamma, fun s t => ?_⟩
    rw [riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
    calc
      _ = ENNReal.ofReal (riemannianEDist I (gamma s) (gamma t)).toReal :=
        (ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := I) (gamma s) (gamma t))).symm
      _ = ENNReal.ofReal |s - t| := by rw [← hdist, hgamma.dist_eq, Real.dist_eq]

end DifferentialGeometry.Geometry.Topology

end

set_option autoImplicit false
noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] [NoncompactSpace Y]

theorem exists_riemannian_metric_line_of_proper_maps_into_separated_sets
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete (I := I) g)
    {K A B : Set M} (hK : IsCompact K) (hA : IsOpen A) (hB : IsOpen B)
    (hdisjoint : Disjoint A B) (hcover : A ∪ B = Kᶜ)
    (f₀ f₁ : Y → M) (hf₀ : IsProperMap f₀) (hf₁ : IsProperMap f₁) (p₀ p₁ : Y)
    (h₀ : range f₀ ⊆ A) (h₁ : range f₁ ⊆ B) :
    ∃ gamma : ℝ → M, ∀ s t : ℝ,
      riemannianEDistOf (I := I) g (gamma s) (gamma t) = ENNReal.ofReal |s - t| := by
  exact exists_riemannian_metric_line_of_two_ends g hcomplete
    (hasAtLeastEnds_two_of_proper_maps_into_separated_sets hK hA hB hdisjoint hcover
      f₀ f₁ hf₀ hf₁ p₀ p₁ h₀ h₁)

end DifferentialGeometry.Geometry.Topology
