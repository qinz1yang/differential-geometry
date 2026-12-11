module

public import DifferentialGeometry.Geometry.Neck.StandardCap.Distance
public import DifferentialGeometry.Geometry.Neck.StandardCap.EndTranslations
public import DifferentialGeometry.Geometry.Metric.LocalExponential
public import DifferentialGeometry.Geometry.Metric.IntrinsicInjectivityRadius

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Exponential

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal NNReal


attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

namespace DifferentialGeometry.Geometry.Neck.StandardCap

open _root_.Bundle _root_.Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal _root_.Bundle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem le_intrinsicInjRadius_of_local_isometry
    (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g)
    (Φ : PartialDiffeomorph I I M M ∞)
    (U : Opens M) (hU : (U : Set M) ⊆ Φ.source)
    (hpres : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      g.inner x v w = g.inner (Φ x)
        (mfderiv I I Φ x v) (mfderiv I I Φ x w))
    (p : M) (hp : p ∈ U) (rho : ℝ)
    (hrho : ENNReal.ofReal rho < intrinsicInjectivityRadiusOf g hg (Φ p))
    (hstay : ∀ z : E, ‖z‖ < rho →
      MapsTo (fun t : ℝ => expMap g p (t • normalFrame g p z))
        (Icc (-1 : ℝ) 1) U) :
    ENNReal.ofReal rho ≤ intrinsicInjectivityRadiusOf g hg p := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let _ : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := fun x =>
    InnerProductSpace.ofCoreOfTopology ((g.toRiemannianMetric).toCore x)
      ((g.toRiemannianMetric).continuousAt x) ((g.toRiemannianMetric).isVonNBounded x)
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let metricSpace : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := metricSpace.toPseudoEMetricSpace
  let : IsRiemannianManifold I M := inferInstance
  let : @CompleteSpace M metricSpace.toUniformSpace := hg.complete
  have hnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) := by
    intro x v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  let hnormI : TensorInner.Tangent.IsMetricNorm g := hnorm
  have hdef (q : M) :
      intrinsicInjectivityRadiusOf g hg q = Comparison.InjectivityRadius.intrinsicInjRadius g hnorm q := by
    unfold intrinsicInjectivityRadiusOf
    rfl
  have hrho' : ENNReal.ofReal rho < Comparison.InjectivityRadius.intrinsicInjRadius g hnorm (Φ p) := by
    simpa only [hdef (Φ p)] using hrho
  have hstay' : ∀ z : E, ‖z‖ < rho →
      MapsTo (intrinsicGeodesic g hnormI p (normalFrame g p z))
        (Icc (-1 : ℝ) 1) U := by
    intro z hz t ht
    have h := hstay z hz ht
    rw [Intrinsic.expMap_eq_expMapIntrinsic g hnormI p] at h
    change expMapIntrinsic g hnormI p (t • normalFrame g p z) ∈ U at h
    rw [expMapIntrinsic_def g hnormI p,
      intrinsicGeodesic_smul g hnormI p (normalFrame g p z) t] at h
    exact h
  have hmain : ENNReal.ofReal rho ≤ Comparison.InjectivityRadius.intrinsicInjRadius g hnorm p := by
    let D := (Φ.isLocalDiffeomorphAt I I ∞ (hU hp)).mfderivToContinuousLinearEquiv
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    let T : E ≃L[ℝ] E :=
      ((normalFrame g p).trans D).trans (normalFrame g (Φ p)).symm
    have hT (z : E) : normalFrame g (Φ p) (T z) =
        mfderiv I I Φ p (normalFrame g p z) := by
      exact (normalFrame g (Φ p)).apply_symm_apply _
    have hTnorm (z : E) : ‖T z‖ = ‖z‖ := by
      have hsq : ‖T z‖ ^ 2 = ‖z‖ ^ 2 := calc
        ‖T z‖ ^ 2 = g.inner (Φ p)
            (normalFrame g (Φ p) (T z)) (normalFrame g (Φ p) (T z)) :=
          (normalFrame_normSq g (Φ p) (T z)).symm
        _ = g.inner (Φ p) (mfderiv I I Φ p (normalFrame g p z))
            (mfderiv I I Φ p (normalFrame g p z)) := by rw [hT]
        _ = g.inner p (normalFrame g p z) (normalFrame g p z) :=
          (hpres p hp _ _).symm
        _ = ‖z‖ ^ 2 := normalFrame_normSq g p z
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    apply Comparison.InjectivityRadius.le_intrInjRadius g hnorm p
    change Set.InjOn (Intrinsic.Framed.Coordinates.intrinsicFramedExp g hnorm p) _
    rw [Metric.eball_ofReal]
    intro v hv w hw heq
    have hvnorm : ‖v‖ < rho := by simpa only [Metric.mem_ball, dist_zero_right] using hv
    have hwnorm : ‖w‖ < rho := by simpa only [Metric.mem_ball, dist_zero_right] using hw
    have hmap (z : E) (hz : ‖z‖ < rho) :
        Φ (Intrinsic.Framed.Coordinates.intrinsicFramedExp g hnorm p z) =
          Intrinsic.Framed.Coordinates.intrinsicFramedExp g hnorm (Φ p) (T z) := by
      rw [Intrinsic.Framed.intrinsicFrame_apply, Intrinsic.Framed.intrinsicFrame_apply, hT]
      exact expMapIntrinsic_map_partialIso g g hnormI hnormI Φ U hU hpres
        p (normalFrame g p z) (hstay' z hz)
    apply T.injective
    apply Comparison.InjectivityRadius.intrinsicInjOn_ball g hnorm (Φ p) hrho'
    · simpa only [Metric.mem_ball, dist_zero_right, hTnorm] using hvnorm
    · simpa only [Metric.mem_ball, dist_zero_right, hTnorm] using hwnorm
    · exact (hmap v hvnorm).symm.trans
        ((congrArg (Φ : M → M) heq).trans (hmap w hwnorm))
  simpa only [hdef p] using hmain

end DifferentialGeometry.Geometry.Neck.StandardCap

namespace DifferentialGeometry.Geometry.Neck.StandardCap


abbrev InjectivityRadius.E3 := EuclideanSpace ℝ (Fin 3)

private local instance capBundle : RiemannianBundle (fun x : InjectivityRadius.E3 => TangentSpace (𝓡 3) x) :=
  ⟨metric.toRiemannianMetric⟩

private local instance capContinuous :
    IsContinuousRiemannianBundle InjectivityRadius.E3 (fun x : InjectivityRadius.E3 => TangentSpace (𝓡 3) x) :=
  ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ => rfl⟩

private abbrev capSpace : EMetricSpace InjectivityRadius.E3 := EMetricSpace.ofRiemannianMetric (𝓡 3) InjectivityRadius.E3

private local instance capPseudo : PseudoEMetricSpace InjectivityRadius.E3 := capSpace.toPseudoEMetricSpace

private local instance capComplete : @CompleteSpace InjectivityRadius.E3 capSpace.toUniformSpace :=
  metric_complete.complete

private theorem intrinsicGeodesic_radial_bound (p z : InjectivityRadius.E3) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    |‖intrinsicGeodesic metric (fun p v => by rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl) p (normalFrame metric p z) t‖ - ‖p‖| ≤ ‖z‖ := by
  have hdist : riemannianEDistOf metric p
      (intrinsicGeodesic metric (fun p v => by rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl) p (normalFrame metric p z) t) ≤
      ENNReal.ofReal ‖z‖ := by
    by_cases ht0 : 0 ≤ t
    · have h := intrinsicGeodesic_riemannianEDist_le metric (fun p v => by rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl) p
        (normalFrame metric p z) ht0
      rw [intrinsicGeodesic_zero metric (fun p v => by rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl) p (normalFrame metric p z),
        normalFrame_sqrt metric p z, sub_zero] at h
      exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg z) ht.2))
    · have h := intrinsicGeodesic_riemannianEDist_le metric (fun p v => by rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl) p
        (normalFrame metric p z) (le_of_lt (lt_of_not_ge ht0))
      rw [intrinsicGeodesic_zero metric (fun p v => by rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl) p (normalFrame metric p z),
        normalFrame_sqrt metric p z, zero_sub] at h
      rw [riemannianEDist_comm] at h
      exact h.trans (ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right (norm_nonneg z) (by linarith [ht.1])))
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg z)).mp
    ((radial_difference_le_edist p _).trans hdist)

theorem exists_pos_le_intrinsicInjectivityRadius :
    ∃ ι : ℝ, 0 < ι ∧ ∀ p : InjectivityRadius.E3,
      ENNReal.ofReal ι ≤ intrinsicInjectivityRadius metric metric_complete p := by
  obtain ⟨σ, hσ, hcompact⟩ := exists_pos_le_intrinsicInjectivityRadius_on_compact
    metric metric_complete (isCompact_closedBall (0 : InjectivityRadius.E3) (transitionEnd + 2))
  let ι : ℝ := min (σ / 2) (1 / 2)
  have hι : 0 < ι := lt_min (half_pos hσ) (by norm_num)
  have hισ : ι < σ := (min_le_left _ _).trans_lt (half_lt_self hσ)
  have hιhalf : ι ≤ 1 / 2 := min_le_right _ _
  have hbound (q : InjectivityRadius.E3) (hq : ‖q‖ ≤ transitionEnd + 2) :
      ENNReal.ofReal σ ≤ intrinsicInjectivityRadius metric metric_complete q :=
    hcompact q (by simpa only [Metric.mem_closedBall, dist_zero_right] using hq)
  refine ⟨ι, hι, fun p => ?_⟩
  by_cases hp : ‖p‖ ≤ transitionEnd + 1
  · exact (ENNReal.ofReal_le_ofReal hισ.le).trans (hbound p (by linarith))
  · have hpend : transitionEnd < ‖p‖ := by linarith [lt_of_not_ge hp]
    let s : ℝ := transitionEnd + 2 - ‖p‖
    have hpin : p ∈ endTranslationDomain s := mem_endTranslationDomain_to_fixed_radius hpend
    have href : ‖radialTranslationDiffeomorph s p‖ = transitionEnd + 2 :=
      endTranslationDiffeomorph_norm_to_fixed_radius hpend
    have hrefInj : ENNReal.ofReal ι <
        Comparison.InjectivityRadius.intrinsicInjRadius metric (fun p v => by rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl) (radialTranslationDiffeomorph s p) :=
      ((ENNReal.ofReal_lt_ofReal_iff hσ).mpr hισ).trans_le (hbound _ href.le)
    change ENNReal.ofReal ι ≤ Comparison.InjectivityRadius.intrinsicInjRadius metric (fun p v => by rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl) p
    have hbridge (q : InjectivityRadius.E3) :
        intrinsicInjectivityRadiusOf metric metric_complete q =
          Comparison.InjectivityRadius.intrinsicInjRadius metric (fun p v => by rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl) q := by
      rw [intrinsicInjectivityRadiusOf_model_eq]
      rfl
    have hρ' : ENNReal.ofReal ι <
        intrinsicInjectivityRadiusOf metric metric_complete
          (radialTranslationDiffeomorph s p) := by
      simpa only [hbridge (radialTranslationDiffeomorph s p)] using hrefInj
    have hstay' : ∀ z : InjectivityRadius.E3, ‖z‖ < ι →
        MapsTo (fun t : ℝ => expMap metric p (t • normalFrame metric p z))
          (Icc (-1 : ℝ) 1) (endTranslationDomain s) := by
      intro z hz t ht
      have hmem : intrinsicGeodesic metric (fun p v => by rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl) p (normalFrame metric p z) t ∈
          endTranslationDomain s := by
        have hrad := intrinsicGeodesic_radial_bound p z ht
        have hlower := (abs_le.mp hrad).1
        change transitionEnd < ‖intrinsicGeodesic metric (fun p v => by rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl) p (normalFrame metric p z) t‖ ∧
          transitionEnd < ‖intrinsicGeodesic metric (fun p v => by rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl) p (normalFrame metric p z) t‖ + s
        constructor
        · linarith [lt_of_not_ge hp]
        · dsimp only [s]
          linarith
      have hEq : expMap metric p (t • normalFrame metric p z) =
          intrinsicGeodesic metric (fun p v => by rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl) p (normalFrame metric p z) t := by
        rw [Intrinsic.expMap_eq_expMapIntrinsic metric (fun p v => by rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl) p]
        rw [expMapIntrinsic_def metric (fun p v => by rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl) p,
          intrinsicGeodesic_smul metric (fun p v => by rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl) p (normalFrame metric p z) t]
      dsimp only
      rw [hEq]
      exact hmem
    have h := DifferentialGeometry.Geometry.Neck.StandardCap.le_intrinsicInjRadius_of_local_isometry
      metric metric_complete (radialTranslationDiffeomorph s) (endTranslationDomain s)
      (endTranslationDomain_subset_source s) (endTranslationDiffeomorph_metric_inner s)
      p hpin ι hρ' hstay'
    simpa only [hbridge p] using h

end DifferentialGeometry.Geometry.Neck.StandardCap
