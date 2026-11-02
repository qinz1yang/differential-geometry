import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
import DifferentialGeometry.Analysis.Calculus.NoCrossing
import DifferentialGeometry.Analysis.Calculus.IntegralMeanValue

set_option autoImplicit false
noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem exists_path_lintegral_speed_lt_of_mem_closedBall
    (g : SmoothRiemannianMetric I M) {z y : M} {r eta : ℝ}
    (hr : 0 ≤ r) (heta : 0 < eta)
    (hy : y ∈ riemannianClosedBallOf (I := I) g z r) :
    ∃ gamma : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 gamma ∧ gamma 0 = z ∧ gamma 1 = y ∧
      (∫⁻ tau in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
        (g.inner (gamma tau) (mfderiv 𝓘(ℝ, ℝ) I gamma tau (DifferentialGeometry.Analysis.Calculus.realTangentOne tau))
          (mfderiv 𝓘(ℝ, ℝ) I gamma tau (DifferentialGeometry.Analysis.Calculus.realTangentOne tau))))) <
        ENNReal.ofReal (r + eta) := by
  have hball : riemannianEDistOf (I := I) g z y ≤ ENNReal.ofReal r := hy
  have hlt : riemannianEDistOf (I := I) g z y < ENNReal.ofReal (r + eta) :=
    lt_of_le_of_lt hball ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).2 (by linarith))
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hlt' : Manifold.riemannianEDist I z y < ENNReal.ofReal (r + eta) := hlt
  obtain ⟨gamma, h0, h1, hsm, hlen, -, -⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hlt' zero_lt_one
  refine ⟨gamma, hsm, h0, h1, ?_⟩
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc] at hlen
  refine lt_of_le_of_lt (le_of_eq ?_) hlen
  refine MeasureTheory.lintegral_congr fun tau => ?_
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  congr 2

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_eq_of_le_of_le_of_metricDistance_le [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : Continuous f)
    {z y : M} {A B D : ℝ} (hz : f z ≤ A) (hAB : A < B) (hy : B ≤ f y)
    (hD : 0 ≤ D) (hd : (riemannianEDistOf g z y).toReal ≤ D) :
    ∃ w : M, f w = B ∧ (riemannianEDistOf g z w).toReal ≤ D + 1 ∧
      (riemannianEDistOf g w y).toReal ≤ D + 1 := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hgfin : riemannianEDistOf (I := I) g z y ≠ ⊤ :=
    riemannianEDistOf_ne_top (I := I) g z y
  have hball : y ∈ riemannianClosedBallOf (I := I) g z D :=
    (ENNReal.le_ofReal_iff_toReal_le hgfin hD).mpr hd
  obtain ⟨gam, hsm, hg0, hg1, hlen⟩ :=
    exists_path_lintegral_speed_lt_of_mem_closedBall (I := I) g hD one_pos hball
  let v : ℝ → ℝ≥0∞ := fun tau => ENNReal.ofReal (Real.sqrt
    (g.inner (gam tau)
      (mfderiv 𝓘(ℝ, ℝ) I gam tau
        (DifferentialGeometry.Analysis.Calculus.realTangentOne tau))
      (mfderiv 𝓘(ℝ, ℝ) I gam tau
        (DifferentialGeometry.Analysis.Calculus.realTangentOne tau))))
  have hlen' : (∫⁻ tau in Set.Icc (0 : ℝ) 1, v tau) < ENNReal.ofReal (D + 1) := hlen
  have hcont : ContinuousOn (fun u : ℝ => f (gam u)) (Set.Icc 0 1) :=
    (hf.comp hsm.continuous).continuousOn
  have hmem : B ∈ Set.Icc ((fun u : ℝ => f (gam u)) 0)
      ((fun u : ℝ => f (gam u)) 1) := by
    constructor
    · change f (gam 0) ≤ B
      rw [hg0]
      exact le_of_lt (lt_of_le_of_lt hz hAB)
    · change B ≤ f (gam 1)
      rw [hg1]
      exact hy
  obtain ⟨u₀, hu₀, hval⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  have hpl : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (riemannianEDistOf g (gam a) (gam b)).toReal ≤ D + 1 := by
    intro a b ha hab hb1
    have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha hb1
    have hmono : (∫⁻ tau in Set.Icc a b, v tau) ≤ ∫⁻ tau in Set.Icc (0 : ℝ) 1, v tau :=
      MeasureTheory.lintegral_mono_set hsub
    have hlenab : (∫⁻ tau in Set.Icc a b, v tau) < ENNReal.ofReal (D + 1) :=
      lt_of_le_of_lt hmono hlen'
    have hpl : Manifold.pathELength I gam a b ≤ ENNReal.ofReal (D + 1) := by
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
      refine le_trans (le_of_eq ?_) hlenab.le
      refine MeasureTheory.lintegral_congr fun tau => ?_
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      rfl
    have hed : riemannianEDistOf (I := I) g (gam a) (gam b) ≤
        Manifold.pathELength I gam a b := by
      exact Manifold.riemannianEDist_le_pathELength (I := I) (γ := gam) (a := a) (b := b)
        (hsm.contMDiffOn.mono (Set.subset_univ _)) rfl rfl hab
    have := ENNReal.toReal_mono (show (ENNReal.ofReal (D + 1)) ≠ ⊤ by simp)
      (le_trans hed hpl)
    simpa only [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ D + 1)] using this
  refine ⟨gam u₀, hval, ?_, ?_⟩
  · have := hpl 0 u₀ le_rfl hu₀.1 hu₀.2
    simpa only [hg0] using this
  · simpa only [hg1] using hpl u₀ 1 hu₀.1 hu₀.2 le_rfl

end DifferentialGeometry.Geometry.Metric
