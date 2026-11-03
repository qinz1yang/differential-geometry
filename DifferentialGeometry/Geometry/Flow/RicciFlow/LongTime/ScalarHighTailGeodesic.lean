module

public import DifferentialGeometry.Geometry.Geodesic.ScalarHighTail
public import DifferentialGeometry.Geometry.Geodesic.Ray

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_scalar_high_tail_geodesic_of_complete
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [T2Space (TangentBundle ThreeModel M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric ThreeModel M)
    (hcomplete : DifferentialGeometry.RiemannianMetricComplete g)
    (p x : M) {ρ Q : ℝ} (hx : x ∈ riemannianBallOf g p ρ)
    (hseed : metricScalarAt g p < Q) (hhigh : Q < metricScalarAt g x) :
    let L := (riemannianEDistOf g p x).toReal
    ∃ (γ : ℝ → M) (s : ℝ), s ∈ Ioo (0 : ℝ) L ∧
      γ 0 = p ∧ γ L = x ∧ ContMDiff 𝓘(ℝ, ℝ) ThreeModel ∞ γ ∧
      (∀ v, IsGeodesicAt g γ v) ∧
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
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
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

end DifferentialGeometry.RicciFlow.LongTime
