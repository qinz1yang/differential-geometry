module

public import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.KcanVolumeChain
public import DifferentialGeometry.Geometry.Comparison.Volume.RecenteredBall
public import DifferentialGeometry.Topology.Manifold.Background
import all DifferentialGeometry.Geometry.Comparison.Volume.RecenteredBall

public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Volume

universe u

open DifferentialGeometry.Geometry.Comparison.Volume (ballVolume_small_of_sectionalBoundedBelow)

private theorem ball_subset_of_edist {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) {x y : M} {a r R : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal a)
    (hR : r + a ≤ R) : riemannianBallOf g y r ⊆ riemannianBallOf g x R := by
  intro z hz
  change riemannianEDistOf g y z < ENNReal.ofReal r at hz
  change riemannianEDistOf g x z < ENNReal.ofReal R
  calc riemannianEDistOf g x z ≤ riemannianEDistOf g x y + riemannianEDistOf g y z :=
        riemannianEDistOf_triangle _ _ _ _
    _ < ENNReal.ofReal a + ENNReal.ofReal r :=
        ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxy) hxy hz
    _ = ENNReal.ofReal (a + r) := (ENNReal.ofReal_add ha hr).symm
    _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal (by linarith)

theorem centre_ball_volume_lower_bound
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (hg : RiemannianMetricComplete g)
    {p q : M} {ρ w ρ' : ℝ} (hρ : 0 < ρ)
    (hsec : ∀ z ∈ riemannianBallOf g p (2 * ρ), SectionalBoundedBelowAt g z (-(ρ ^ 2)⁻¹))
    (hvol : ENNReal.ofReal (w * ρ ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume g p ρ)
    (hq : q ∈ riemannianBallOf g p ρ)
    (hρ' : 0 < ρ') (hρ'ρ : ρ' ≤ ρ) :
    ENNReal.ofReal (w / (27 * Real.exp 5) * ρ' ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume g q ρ' := by
  have hsecq : ∀ z ∈ riemannianBallOf g p (2 * ρ), SectionalBoundedBelowAt g z (-(ρ⁻¹ ^ 2)) := by
    intro z hz
    simpa only [inv_pow] using hsec z hz
  have hq0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
  have hq' : riemannianEDistOf g p q < ENNReal.ofReal ρ := hq
  obtain ⟨m, hpm, hmq⟩ := DifferentialGeometry.Geometry.Comparison.Volume.Bishop.exists_intermediate_point g (c := ρ / 2) (D := ρ) (by positivity)
    (by linarith) hq'
  have hmq' : riemannianEDistOf g q m < ENNReal.ofReal (ρ / 2) := by
    rw [riemannianEDistOf_comm]
    have : ρ - ρ / 2 = ρ / 2 := by ring
    rwa [this] at hmq
  have hqm : riemannianEDistOf g q m ≤ ENNReal.ofReal (ρ / 2) := hmq'.le
  have hmp : riemannianEDistOf g m p ≤ ENNReal.ofReal (ρ / 2) := by
    rw [riemannianEDistOf_comm]; exact hpm
  have h1 : riemannianBallOf g p ρ ⊆ riemannianBallOf g m (3 * ρ / 2) :=
    ball_subset_of_edist g (a := ρ / 2) (by positivity) hρ.le hmp (by linarith)
  have h2 : riemannianBallOf g m (3 * ρ / 2) ⊆ riemannianBallOf g p (2 * ρ) :=
    ball_subset_of_edist g (a := ρ / 2) (by positivity) (by positivity) hpm (by linarith)
  have hv1 : ENNReal.ofReal ((8 * w / 27) * (3 * ρ / 2) ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume g m (3 * ρ / 2) := by
    have he : (8 * w / 27) * (3 * ρ / 2) ^ 3 = w * ρ ^ 3 := by ring
    rw [he]; exact hvol.trans (MeasureTheory.measure_mono h1)
  have hb1 := ballVolume_small_of_sectionalBoundedBelow g hg (by simp [ThreeSpace])
    m (q := ρ⁻¹) (s := ρ / 2) (R := 3 * ρ / 2)
    hq0 (by positivity) (by linarith) (fun z hz => hsecq z (h2 hz)) hv1
  have he1 : 2 * ρ⁻¹ * (3 * ρ / 2) = (3 : ℝ) := by field_simp
  rw [he1] at hb1
  have h3 : riemannianBallOf g m (ρ / 2) ⊆ riemannianBallOf g q ρ :=
    ball_subset_of_edist g (a := ρ / 2) (by positivity) (by positivity) hqm (by linarith)
  have h4 : riemannianBallOf g q ρ ⊆ riemannianBallOf g p (2 * ρ) := by
    refine ball_subset_of_edist g (a := ρ) hρ.le hρ.le hq'.le (by linarith)
  have hv2 : ENNReal.ofReal ((w / (27 * Real.exp 3)) * ρ ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume g q ρ := by
    have he : 8 * w / 27 * (ρ / 2) ^ 3 / Real.exp 3 = (w / (27 * Real.exp 3)) * ρ ^ 3 := by
      field_simp; ring
    rw [he] at hb1
    exact hb1.trans (MeasureTheory.measure_mono h3)
  have hb2 := ballVolume_small_of_sectionalBoundedBelow g hg (by simp [ThreeSpace])
    q (q := ρ⁻¹) (s := ρ') (R := ρ)
    hq0 hρ' hρ'ρ (fun z hz => hsecq z (h4 hz)) hv2
  have he2 : 2 * ρ⁻¹ * ρ = (2 : ℝ) := by field_simp
  rw [he2] at hb2
  have hfin : w / (27 * Real.exp 3) * ρ' ^ 3 / Real.exp 2 = w / (27 * Real.exp 5) * ρ' ^ 3 := by
    have hexp : Real.exp 5 = Real.exp 3 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [hexp]; field_simp
  rw [hfin] at hb2
  exact hb2

end DifferentialGeometry.Geometry.Comparison.Volume
