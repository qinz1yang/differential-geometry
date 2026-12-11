module

public import DifferentialGeometry.Analysis.Calculus.UniformRelativeContinuity
public import DifferentialGeometry.Geometry.Comparison.Volume.LargeTriggerSeed
public import DifferentialGeometry.Geometry.Comparison.Volume.AllCentreSeedVolume

open DifferentialGeometry.Geometry.Comparison.Volume.Model

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

universe u

theorem almost_euclidean_subball_of_almost_model_ball {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ∀ ε > 0, ∃ θ > 0, ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
      [IsManifold ThreeModel ∞ X] [T2Space X] [CompactSpace X]
      (g : SmoothRiemannianMetric ThreeModel X) {p y : X} {r σ ε₁ : ℝ},
      0 < r →
      (∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹)) →
      σ₀ * r ≤ σ →
      riemannianEDistOf g p y + ENNReal.ofReal (2 * σ) ≤ ENNReal.ofReal r →
      ε₁ ≤ ε / 2 →
      ENNReal.ofReal ((1 - ε₁) * modelVolume (-(r ^ 2)⁻¹) 3 σ) ≤ DifferentialGeometry.Geometry.Measure.ballVolume g y σ →
      riemannianBallOf g y (θ * r) ⊆ riemannianBallOf g p r ∧
        ∀ z ∈ riemannianBallOf g y (θ * r), ∀ b : ℝ, 0 < b → b ≤ θ * r →
          ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * b ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume g z b := by
  intro ε hε
  obtain ⟨δ, hδ, hδ2, hratio⟩ :=
    DifferentialGeometry.Analysis.exists_mul_le_of_continuousOn_pos
      (f := fun x : ℝ => modelVolume (-((1 : ℝ) ^ 2)) 3 x) (σ0 := σ₀)
      (modelVolume_continuous (-((1 : ℝ) ^ 2)) 3).continuousOn
      (fun s hs => DifferentialGeometry.Geometry.Comparison.modelVolume_neg_one_pos
        (lt_of_lt_of_le hσ₀ hs.1)) (ε / 2) (by positivity)
  refine ⟨min (σ₀ / 2) δ, by positivity, ?_⟩
  intro X _ _ _ _ _ g p y r σ ε₁ hr hsec hsigma hsub hε₁ hvol
  set θ := min (σ₀ / 2) δ with hθ
  have hθpos : 0 < θ := by positivity
  have hσpos : 0 < σ := lt_of_lt_of_le (mul_pos hσ₀ hr) hsigma
  have hVσnonneg : 0 ≤ modelVolume (-(r ^ 2)⁻¹) 3 σ := by
    have hK : (-(r ^ 2)⁻¹) ≤ 0 := neg_nonpos.mpr (by positivity)
    exact (modelVolume_pos (by norm_num : 1 ≤ 3) hσpos
      ⟨hσpos.le, fun hpos => (not_lt_of_ge hK hpos).elim⟩).le
  have hyvol : ENNReal.ofReal ((1 - ε / 2) * modelVolume (-(r ^ 2)⁻¹) 3 σ) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume g y σ := by
    refine le_trans ?_ hvol
    apply ENNReal.ofReal_le_ofReal
    have hcoef : 1 - ε / 2 ≤ 1 - ε₁ := by linarith
    exact mul_le_mul_of_nonneg_right hcoef hVσnonneg
  set ρ := θ * r with hρ
  have hρpos : 0 < ρ := by positivity
  have hρσ : 2 * ρ ≤ σ := by
    have : θ ≤ σ₀ / 2 := min_le_left _ _
    have h2 : 2 * (θ * r) ≤ σ₀ * r := by nlinarith
    linarith
  have hpy_le : riemannianEDistOf g p y ≤ ENNReal.ofReal r :=
    le_trans le_self_add hsub
  have hpy_ne : riemannianEDistOf g p y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpy_le
  have hσr : 2 * σ ≤ r := by
    have h1 : ENNReal.ofReal (2 * σ) ≤ ENNReal.ofReal r := le_trans le_add_self hsub
    exact (ENNReal.ofReal_le_ofReal_iff hr.le).mp h1
  have hsub2 : riemannianBallOf g y (2 * σ) ⊆ riemannianBallOf g p r := by
    intro q hq
    have hq' : riemannianEDistOf g y q < ENNReal.ofReal (2 * σ) := hq
    change riemannianEDistOf g p q < ENNReal.ofReal r
    calc riemannianEDistOf g p q ≤ riemannianEDistOf g p y + riemannianEDistOf g y q :=
          riemannianEDistOf_triangle g p y q
      _ < riemannianEDistOf g p y + ENNReal.ofReal (2 * σ) :=
          ENNReal.add_lt_add_left hpy_ne hq'
      _ ≤ ENNReal.ofReal r := hsub
  have hball_mono : ∀ {a c : ℝ}, a ≤ c → riemannianBallOf g y a ⊆ riemannianBallOf g y c := by
    intro a c hac q hq
    exact lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal hac)
  refine ⟨(hball_mono (by linarith)).trans hsub2, ?_⟩
  intro z hz b hb hbρ
  have hz' : riemannianEDistOf g y z < ENNReal.ofReal ρ := hz
  have hsecz : ∀ q ∈ riemannianBallOf g z (σ + ρ),
      SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹) := by
    intro q hq
    apply hsec q
    apply hsub2
    have hq' : riemannianEDistOf g z q < ENNReal.ofReal (σ + ρ) := hq
    change riemannianEDistOf g y q < ENNReal.ofReal (2 * σ)
    calc riemannianEDistOf g y q ≤ riemannianEDistOf g y z + riemannianEDistOf g z q :=
          riemannianEDistOf_triangle g y z q
      _ < ENNReal.ofReal ρ + ENNReal.ofReal (σ + ρ) := ENNReal.add_lt_add hz' hq'
      _ = ENNReal.ofReal (σ + 2 * ρ) := by
          rw [← ENNReal.ofReal_add hρpos.le (by positivity)]; ring_nf
      _ ≤ ENNReal.ofReal (2 * σ) := ENNReal.ofReal_le_ofReal (by linarith)
  have hyz : riemannianBallOf g y σ ⊆ riemannianBallOf g z (σ + ρ) := by
    intro q hq
    have hq' : riemannianEDistOf g y q < ENNReal.ofReal σ := hq
    change riemannianEDistOf g z q < ENNReal.ofReal (σ + ρ)
    have hzy : riemannianEDistOf g z y < ENNReal.ofReal ρ := by
      rw [riemannianEDistOf_comm]; exact hz'
    calc riemannianEDistOf g z q ≤ riemannianEDistOf g z y + riemannianEDistOf g y q :=
          riemannianEDistOf_triangle g z y q
      _ < ENNReal.ofReal ρ + ENNReal.ofReal σ := ENNReal.add_lt_add hzy hq'
      _ = ENNReal.ofReal (σ + ρ) := by
          rw [← ENNReal.ofReal_add hρpos.le hσpos.le, add_comm]
  have hmono : DifferentialGeometry.Geometry.Measure.ballVolume g y σ ≤ DifferentialGeometry.Geometry.Measure.ballVolume g z (σ + ρ) :=
    MeasureTheory.measure_mono hyz
  have hκ : (0 : ℝ) ≤ (r ^ 2)⁻¹ := by positivity
  have hBG := FILL910.localBishopGromov_cross_of_compact_three g z hκ hb
    (by linarith : b ≤ σ + ρ) hsecz
  by_cases hε1 : 1 ≤ ε
  · have h0 : (1 - ε) * euclideanUnitBallVolume 3 * b ^ 3 ≤ 0 := by
      have := euclideanUnitBallVolume_pos 3
      have hb3 : 0 < b ^ 3 := by positivity
      have h1 : (1 - ε) * euclideanUnitBallVolume 3 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) this.le
      exact mul_nonpos_of_nonpos_of_nonneg h1 hb3.le
    rw [ENNReal.ofReal_eq_zero.mpr h0]; exact zero_le
  have hε1 : ε < 1 := lt_of_not_ge hε1
  set V := fun c : ℝ => modelVolume (-(r ^ 2)⁻¹) 3 c with hV
  set V1 := fun c : ℝ => modelVolume (-((1 : ℝ) ^ 2)) 3 c with hV1
  have hVσ : V σ = r ^ 3 * V1 (σ / r) := by
    have h := DifferentialGeometry.Geometry.Comparison.modelVolume_neg_inv_sq_scale hr (σ / r)
    rw [show r * (σ / r) = σ by field_simp] at h
    exact h
  have hVσρ : V (σ + ρ) = r ^ 3 * V1 (σ / r + θ) := by
    have h := DifferentialGeometry.Geometry.Comparison.modelVolume_neg_inv_sq_scale hr (σ / r + θ)
    rw [show r * (σ / r + θ) = σ + ρ by rw [hρ]; field_simp] at h
    exact h
  have hs0 : σ₀ ≤ σ / r := (le_div_iff₀ hr).mpr hsigma
  have hs2 : σ / r ≤ 1 / 2 := (div_le_iff₀ hr).mpr (by linarith)
  have hrat := hratio (σ / r) θ hs0 hs2 hθpos.le (min_le_right _ _)
  have hV1pos : 0 < V1 (σ / r) :=
    DifferentialGeometry.Geometry.Comparison.modelVolume_neg_one_pos (by positivity)
  have hVσρ_le : V (σ + ρ) ≤ (1 + ε / 2) * V σ := by
    rw [hVσρ, hVσ]
    have hr3 : 0 < r ^ 3 := by positivity
    calc r ^ 3 * V1 (σ / r + θ) ≤ r ^ 3 * ((1 + ε / 2) * V1 (σ / r)) :=
          mul_le_mul_of_nonneg_left hrat hr3.le
      _ = (1 + ε / 2) * (r ^ 3 * V1 (σ / r)) := by ring
  have hVσpos : 0 < V σ := by rw [hVσ]; positivity
  have hVσρpos : 0 < V (σ + ρ) := by
    rw [hVσρ]
    exact mul_pos (by positivity)
      (DifferentialGeometry.Geometry.Comparison.modelVolume_neg_one_pos (by positivity))
  have hVb : euclideanUnitBallVolume 3 * b ^ 3 ≤ V b := by
    have h :=
      DifferentialGeometry.Geometry.Comparison.Volume.Model.euclideanUnitBallVolume_mul_pow_le_modelVolume_neg_sq
        (n := 3) (by norm_num) (q := 1 / r) hb.le
    have hq : (1 / r) ^ 2 = (r ^ 2)⁻¹ := by field_simp
    rwa [hq] at h
  have hchain : ENNReal.ofReal ((1 - ε / 2) * V σ) * ENNReal.ofReal (V b) ≤
      ENNReal.ofReal (V (σ + ρ)) * DifferentialGeometry.Geometry.Measure.ballVolume g z b :=
    calc ENNReal.ofReal ((1 - ε / 2) * V σ) * ENNReal.ofReal (V b)
        ≤ DifferentialGeometry.Geometry.Measure.ballVolume g z (σ + ρ) * ENNReal.ofReal (V b) := by
          gcongr; exact hyvol.trans hmono
      _ ≤ ENNReal.ofReal (V (σ + ρ)) * DifferentialGeometry.Geometry.Measure.ballVolume g z b := hBG
  have hreal : V (σ + ρ) * ((1 - ε) * euclideanUnitBallVolume 3 * b ^ 3) ≤
      (1 - ε / 2) * V σ * V b := by
    have hω := euclideanUnitBallVolume_pos 3
    have hb3 : 0 < b ^ 3 := by positivity
    have h1 : 0 ≤ 1 - ε := by linarith
    have hA : 0 ≤ (1 - ε) * (euclideanUnitBallVolume 3 * b ^ 3) := by positivity
    calc V (σ + ρ) * ((1 - ε) * euclideanUnitBallVolume 3 * b ^ 3)
        = V (σ + ρ) * ((1 - ε) * (euclideanUnitBallVolume 3 * b ^ 3)) := by ring
      _ ≤ ((1 + ε / 2) * V σ) * ((1 - ε) * V b) := by
          apply mul_le_mul hVσρ_le _ hA (by positivity)
          exact mul_le_mul_of_nonneg_left hVb h1
      _ ≤ (1 - ε / 2) * V σ * V b := by
          have hVbpos : 0 ≤ V b := le_trans (by positivity) hVb
          have hkey : (1 + ε / 2) * (1 - ε) ≤ 1 - ε / 2 := by nlinarith
          have := mul_le_mul_of_nonneg_right hkey (mul_nonneg hVσpos.le hVbpos)
          nlinarith
  have hkey : ENNReal.ofReal (V (σ + ρ)) *
      ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * b ^ 3) ≤
      ENNReal.ofReal (V (σ + ρ)) * DifferentialGeometry.Geometry.Measure.ballVolume g z b := by
    rw [← ENNReal.ofReal_mul hVσρpos.le]
    refine le_trans ?_ hchain
    rw [← ENNReal.ofReal_mul (by nlinarith)]
    exact ENNReal.ofReal_le_ofReal hreal
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hVσρpos).ne'
    ENNReal.ofReal_ne_top).mp hkey

end DifferentialGeometry.Geometry
