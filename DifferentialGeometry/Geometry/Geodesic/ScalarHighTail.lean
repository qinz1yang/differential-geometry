module

public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Geodesic.Ray
public import DifferentialGeometry.Topology.Order.LastThreshold
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Geometry.Metric.Distance.Ball

public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Geodesic


universe u

theorem exists_scalar_high_tail_on_segment
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric ThreeModel M) {γ : ℝ → M} {L ρ Q : ℝ}
    (hγ : ContinuousOn γ (Icc 0 L)) (hL : 0 ≤ L) (hρ : L < ρ)
    (hdist : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L,
      riemannianEDistOf g (γ a) (γ b) = ENNReal.ofReal |a - b|)
    (hseed : metricScalarAt g (γ 0) < Q) (hend : Q < metricScalarAt g (γ L)) :
    ∃ s ∈ Ioo (0 : ℝ) L, metricScalarAt g (γ s) = Q ∧
      (∀ w ∈ Icc (0 : ℝ) L, metricScalarAt g (γ w) = Q → w ≤ s) ∧
      (∀ v ∈ Icc (0 : ℝ) (L - s),
        γ (s + v) ∈ riemannianBallOf g (γ 0) ρ ∧ Q ≤ metricScalarAt g (γ (s + v))) ∧
      (∀ v ∈ Ioc (0 : ℝ) (L - s), Q < metricScalarAt g (γ (s + v))) ∧
      riemannianEDistOf g (γ s) (γ L) = ENNReal.ofReal (L - s) ∧
      L - s < ρ ∧
      ∀ a ∈ Icc (0 : ℝ) (L - s), ∀ b ∈ Icc (0 : ℝ) (L - s),
        riemannianEDistOf g (γ (s + a)) (γ (s + b)) = ENNReal.ofReal |a - b| := by
  have hf : ContinuousOn (fun v => metricScalarAt g (γ v)) (Icc 0 L) :=
    (metricScalar_smooth g).continuous.comp_continuousOn hγ
  obtain ⟨s, hs, hQ, hlast, hclosed, hopen⟩ :=
    DifferentialGeometry.Topology.Order.exists_last_threshold hf hL hseed hend
  have hmem (v : ℝ) (hv : v ∈ Icc (0 : ℝ) (L - s)) : s + v ∈ Icc (0 : ℝ) L :=
    ⟨by linarith [hs.1, hv.1], by linarith [hv.2]⟩
  refine ⟨s, hs, hQ, hlast, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    refine ⟨?_, hclosed (s + v) ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
    change riemannianEDistOf g (γ 0) (γ (s + v)) < ENNReal.ofReal ρ
    rw [hdist 0 ⟨le_rfl, hL⟩ (s + v) (hmem v hv),
      zero_sub, abs_neg, abs_of_nonneg (hmem v hv).1]
    exact (ENNReal.ofReal_lt_ofReal_iff (hL.trans_lt hρ)).mpr
      ((hmem v hv).2.trans_lt hρ)
  · intro v hv
    exact hopen (s + v) ⟨by linarith [hv.1], by linarith [hv.2]⟩
  · rw [hdist s ⟨hs.1.le, hs.2.le⟩ L ⟨hL, le_rfl⟩,
      abs_of_nonpos (sub_nonpos.mpr hs.2.le), neg_sub]
  · linarith [hs.1]
  · intro a ha b hb
    rw [hdist (s + a) (hmem a ha) (s + b) (hmem b hb)]
    congr 2
    ring

theorem exists_scalar_high_tail_geodesic_of_complete
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [T2Space (TangentBundle ThreeModel M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric ThreeModel M)
    (hcomplete : DifferentialGeometry.RiemannianMetricComplete g)
    (p x : M) {ρ Q : ℝ} (hx : x ∈ riemannianBallOf g p ρ)
    (hseed : metricScalarAt g p < Q) (hhigh : Q < metricScalarAt g x) :
    let L := (riemannianEDistOf g p x).toReal
    ∃ (γ : ℝ → M) (s : ℝ), s ∈ Ioo (0 : ℝ) L ∧
      γ 0 = p ∧ γ L = x ∧ ContMDiff 𝓘(ℝ, ℝ) ThreeModel ∞ γ ∧
      (∀ v, Equation.IsGeodesicAt g γ v) ∧
      (∀ v, g.inner (γ v) (mfderiv 𝓘(ℝ, ℝ) ThreeModel γ v 1)
        (mfderiv 𝓘(ℝ, ℝ) ThreeModel γ v 1) = 1) ∧
      (∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L,
        riemannianEDistOf g (γ a) (γ b) = ENNReal.ofReal |a - b|) ∧
      metricScalarAt g (γ s) = Q ∧
      (∀ v ∈ Icc (0 : ℝ) (L - s),
        γ (s + v) ∈ riemannianBallOf g p ρ ∧ Q ≤ metricScalarAt g (γ (s + v))) ∧
      (∀ v ∈ Ioc (0 : ℝ) (L - s), Q < metricScalarAt g (γ (s + v))) ∧
      riemannianEDistOf g (γ s) x = ENNReal.ofReal (L - s) ∧ L - s < ρ := by
  let L := (riemannianEDistOf g p x).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hfinite (a b : M) : riemannianEDistOf g a b =
      ENNReal.ofReal (riemannianEDistOf g a b).toReal :=
    (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g a b)).symm
  have hρ : 0 < ρ := by
    exact ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hx)
  have hlen : L < ρ := by
    have hreal : ENNReal.ofReal L < ENNReal.ofReal ρ := by
      rw [← hfinite p x]
      exact hx
    exact (ENNReal.ofReal_lt_ofReal_iff hρ).mp hreal
  have hpx : p ≠ x := by
    intro h
    rw [h] at hseed
    exact (lt_trans hseed hhigh).false
  let : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]⟩
  obtain ⟨γ, hstart, hend, hsmooth, hgeo, hunit, hdist⟩ :=
    DifferentialGeometry.Geometry.exists_unitSpeed_minimizing_geodesic_of_complete
      g hcomplete p x hpx
  change γ L = x at hend
  change ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L,
    (riemannianEDistOf g (γ a) (γ b)).toReal = |a - b| at hdist
  have hdistE : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L,
      riemannianEDistOf g (γ a) (γ b) = ENNReal.ofReal |a - b| := by
    intro a ha b hb
    rw [hfinite, hdist a ha b hb]
  obtain ⟨s, hs, hQ, _, hclosed, hopen, hdistend, hshort, _⟩ :=
    exists_scalar_high_tail_on_segment g hsmooth.continuous.continuousOn hL hlen hdistE
      (by simpa only [hstart] using hseed) (by simpa only [hend] using hhigh)
  refine ⟨γ, s, hs, hstart, hend, hsmooth, hgeo, hunit, hdistE, hQ, ?_, hopen, ?_, hshort⟩
  · intro v hv
    simpa only [hstart] using hclosed v hv
  · simpa only [hend] using hdistend

end DifferentialGeometry.Geometry.Geodesic
