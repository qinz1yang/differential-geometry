module

public import Mathlib.Topology.Sequences
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.Busemann
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
public import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.CalibratedCoray

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Manifold Function
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation

namespace DifferentialGeometry.Geometry.Comparison.Busemann.Ray.CalibratedRay

private theorem busemannFunction_eq_neg_busemann
    {X : Type*} [MetricSpace X] {gamma : ℝ → X}
    (hgamma : Isometry gamma) (x : X) :
    busemannFunction gamma x =
      - DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemann
          (fun t : ℝ≥0 => gamma (t : ℝ)) x := by
  let c : ℝ≥0 → X := fun t => gamma (t : ℝ)
  have hc : Isometry c := by
    apply Isometry.of_dist_eq
    intro s t
    simpa only [c, NNReal.dist_eq, Real.dist_eq] using hgamma.dist_eq (s : ℝ) (t : ℝ)
  have hlim₁ : Tendsto (fun t : ℝ≥0 => dist x (gamma (t : ℝ)) - (t : ℝ)) atTop
      (𝓝 (busemannFunction gamma x)) :=
    (busemannFunction_tendsto hgamma x).comp
      (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hlim₂ : Tendsto (fun t : ℝ≥0 =>
      DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemannApprox c t x) atTop
      (𝓝 (DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemann c x)) :=
    DifferentialGeometry.Geometry.Comparison.Busemann.Ray.tendsto_busemannApprox hc x
  have hlim₂' : Tendsto (fun t : ℝ≥0 => dist x (gamma (t : ℝ)) - (t : ℝ)) atTop
      (𝓝 (- DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemann
        (fun t : ℝ≥0 => gamma (t : ℝ)) x)) := by
    simpa only [c, DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemannApprox, neg_sub]
      using hlim₂.neg
  exact tendsto_nhds_unique hlim₁ hlim₂'

section CompatibleMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_calibrated_intrinsic_ray
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (gamma : ℝ → M) (hgamma : Isometry gamma) (x : M) :
    ∃ w : TangentSpace I x, g.inner x w w = 1 ∧
      let sigma : ℝ → M := intrinsicGeodesic g hEnorm x w
      ContMDiff 𝓘(ℝ, ℝ) I ∞ sigma ∧ IsGeodesic g sigma ∧ sigma 0 = x ∧
      (∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t → dist (sigma s) (sigma t) = |s - t|) ∧
      (∀ s : ℝ, 0 ≤ s → busemannFunction gamma (sigma s) = busemannFunction gamma x - s) := by
  let c : ℝ≥0 → M := fun t => gamma (t : ℝ)
  have hc : Isometry c := by
    apply Isometry.of_dist_eq
    intro s t
    simpa only [c, NNReal.dist_eq, Real.dist_eq] using hgamma.dist_eq (s : ℝ) (t : ℝ)
  obtain ⟨w, hw, hiso, hcal⟩ :=
    DifferentialGeometry.Geometry.Comparison.Busemann.Ray.CalibratedCoray.exists_calibrated_intrinsic_ray
      (I := I) g hEnorm c hc x
  have hdist : ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t →
      dist (intrinsicGeodesic g hEnorm x w s)
        (intrinsicGeodesic g hEnorm x w t) = |s - t| := by
    intro s hs t ht
    have h := hiso.dist_eq ⟨s, hs⟩ ⟨t, ht⟩
    have h' : dist (⟨s, hs⟩ : ℝ≥0) ⟨t, ht⟩ = |s - t| :=
      NNReal.dist_eq _ _
    exact h.trans h'
  have hcal' : ∀ s : ℝ, 0 ≤ s →
      busemannFunction gamma (intrinsicGeodesic g hEnorm x w s) =
        busemannFunction gamma x - s := by
    intro s hs
    calc
      busemannFunction gamma (intrinsicGeodesic g hEnorm x w s) =
          - DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemann c
            (intrinsicGeodesic g hEnorm x w s) := by
            simpa only [c] using busemannFunction_eq_neg_busemann hgamma _
      _ = - (DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemann c x + s) := by
            rw [hcal s hs]
      _ = - DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemann c x - s := by ring
      _ = busemannFunction gamma x - s := by
            rw [show busemannFunction gamma x =
              - DifferentialGeometry.Geometry.Comparison.Busemann.Ray.busemann c x by
                simpa only [c] using busemannFunction_eq_neg_busemann hgamma x]
  exact ⟨w, hw, intrinsicGeodesic_contMDiff g hEnorm x w,
    intrinsicGeodesic_isGeodesic g hEnorm x w, intrinsicGeodesic_zero g hEnorm x w,
    hdist, hcal'⟩

end CompatibleMetric

section ActualMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_calibrated_ray_with_initial_velocity_of_complete_metric
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (gamma : ℝ → M)
    (hgamma : ∀ s t : ℝ,
      riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t|)
    (x : M) :
    ∃ w : TangentSpace I x, ∃ sigma : ℝ → M,
      g.inner x w w = 1 ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ sigma ∧ IsGeodesic g sigma ∧ sigma 0 = x ∧
      (mfderiv 𝓘(ℝ, ℝ) I sigma 0 (1 : ℝ) : E) = (w : E) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t →
        riemannianEDistOf g (sigma s) (sigma t) = ENNReal.ofReal |s - t|) ∧
      let bplus : M → ℝ := fun y ↦ ⨅ t : ℝ, (riemannianEDistOf g y (gamma t)).toReal - t
      ∀ s : ℝ, 0 ≤ s → bplus (sigma s) = bplus x - s := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞)
    (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let m : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  let : MetricSpace M := m
  let : PseudoMetricSpace M := m.toPseudoMetricSpace
  let : PseudoEMetricSpace M := m.toPseudoEMetricSpace
  let : UniformSpace M := m.toUniformSpace
  let : IsRiemannianManifold I M := ⟨by intro y z; rfl⟩
  let : @CompleteSpace M m.toUniformSpace := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) g := by
    intro y v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm g y v
  have hed (y z : M) : edist y z = riemannianEDistOf g y z := by
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm]
    exact IsRiemannianManifold.out (I := I) y z
  have hdist (y z : M) : dist y z = (riemannianEDistOf g y z).toReal := by
    rw [← hed, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hisometry : Isometry gamma := by
    intro s t
    rw [hed, hgamma, edist_dist, Real.dist_eq]
  obtain ⟨w, hunit, hsmooth, hgeo, hzero, hmin, hcalib⟩ :=
    exists_calibrated_intrinsic_ray g hEnorm gamma hisometry x
  let sigma : ℝ → M := intrinsicGeodesic g hEnorm x w
  refine ⟨w, sigma, hunit, hsmooth, hgeo, hzero,
    intrinsicGeodesic_mfderiv_zero g hEnorm x w, ?_, ?_⟩
  · intro s hs t ht
    rw [← hed, edist_dist, hmin s hs t ht]
  · dsimp only
    intro s hs
    simpa only [busemannFunction, hdist] using hcalib s hs

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_calibrated_ray_of_complete_metric
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (gamma : ℝ → M)
    (hgamma : ∀ s t : ℝ,
      riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t|)
    (x : M) :
    ∃ sigma : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I ∞ sigma ∧ IsGeodesic g sigma ∧ sigma 0 = x ∧
      (∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t →
        riemannianEDistOf g (sigma s) (sigma t) = ENNReal.ofReal |s - t|) ∧
      let bplus : M → ℝ := fun y ↦ ⨅ t : ℝ, (riemannianEDistOf g y (gamma t)).toReal - t
      ∀ s : ℝ, 0 ≤ s → bplus (sigma s) = bplus x - s := by
  obtain ⟨w, sigma, _hunit, hsmooth, hgeo, hzero, _hvelocity, hmin, hcalib⟩ :=
    exists_calibrated_ray_with_initial_velocity_of_complete_metric g hcomplete gamma hgamma x
  exact ⟨sigma, hsmooth, hgeo, hzero, hmin, hcalib⟩

end ActualMetric

end DifferentialGeometry.Geometry.Comparison.Busemann.Ray.CalibratedRay
end
