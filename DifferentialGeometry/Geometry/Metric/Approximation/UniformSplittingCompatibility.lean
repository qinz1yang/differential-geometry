module

public import DifferentialGeometry.Geometry.Comparison.ExactSplittingCompatibility
public import DifferentialGeometry.Geometry.Metric.Approximation.ExactLimitApproximation
public import DifferentialGeometry.Geometry.Metric.Approximation.GrowingRegionExtraction
public import DifferentialGeometry.Geometry.Metric.Approximation.PointedFullProductLimits
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingCompatibilityTransfer
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.MetricSegment
public import DifferentialGeometry.Geometry.Comparison.RiemannianFourPoint
public import DifferentialGeometry.Geometry.Metric.Approximation.HausdorffDimensionBound
public import DifferentialGeometry.Topology.MetricSpace.SegmentCurves

public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.Approximation

open Set Filter _root_.Metric
open scoped _root_.Topology

universe u

theorem exists_splitting_compatibility_parameter {j k n : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) (hkn : k ≤ n)
    {τ ν : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (hν : 0 < ν) (hνone : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧
      ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] (p : X),
      (∀ x y : X, ∀ η : ℝ, 0 < η →
        ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
          eVariationOn c univ < ENNReal.ofReal (dist x y + η)) →
      dimH (ball p σ⁻¹) ≤ n →
      (∀ z ∈ ball p σ⁻¹, ∃ Ω : Set X,
        IsOpen Ω ∧ Comparison.fourPointComparison σ Ω ∧ z ∈ Ω) →
      (¬ ∃ (W : Type u) (m : MetricSpace W), letI := m
        ∃ w : W, Nonempty (KleinerLottApproximation.KleinerLottApprox p
          (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (k + 1))), w)) ν)) →
      ∀ (A B : Type u) [MetricSpace A] [MetricSpace B] (a : A) (b : B)
        (φ : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin j)), a)) σ)
        (ψ : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), b)) σ),
        SplittingCompatible φ ψ τ := by
  classical
  let Bad (σ : ℝ) : Prop :=
    ∃ (X : Type u) (m : MetricSpace X), letI := m
      ∃ (_ : CompleteSpace X) (p : X)
        (A : Type u) (mA : MetricSpace A), letI := mA
        ∃ (B : Type u) (mB : MetricSpace B), letI := mB
          ∃ (a : A) (b : B)
            (φ : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin j)), a)) σ)
            (ψ : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), b)) σ),
            (∀ x y : X, ∀ η : ℝ, 0 < η →
              ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
                eVariationOn c univ < ENNReal.ofReal (dist x y + η)) ∧
            dimH (ball p σ⁻¹) ≤ n ∧
            (∀ z ∈ ball p σ⁻¹, ∃ Ω : Set X,
              IsOpen Ω ∧ Comparison.fourPointComparison σ Ω ∧ z ∈ Ω) ∧
            (¬ ∃ (W : Type u) (mW : MetricSpace W), letI := mW
              ∃ w : W, Nonempty (KleinerLottApproximation.KleinerLottApprox p
                (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (k + 1))), w)) ν)) ∧
            ¬ SplittingCompatible φ ψ τ
  by_contra hnone
  have hbad (σ : ℝ) (hσ : 0 < σ) (hσone : σ < 1) : Bad σ := by
    by_contra hb
    apply hnone
    refine ⟨σ, hσ, hσone, ?_⟩
    intro X m hcomplete p hcurves hdim hlocal hno A B mA mB a b φ ψ
    by_contra hfail
    apply hb
    exact ⟨X, m, hcomplete, p, A, mA, B, mB, a, b, φ, ψ,
      hcurves, hdim, hlocal, hno, hfail⟩
  let σ : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 2)
  have hσpos (i : ℕ) : 0 < σ i := by dsimp [σ]; positivity
  have hσone (i : ℕ) : σ i < 1 := by
    dsimp [σ]
    exact (div_lt_one₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hσzero : Tendsto σ atTop (𝓝 0) := by
    have hh : Tendsto (fun i : ℕ => (i : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
    simpa only [σ, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hh
  have hwithin : Tendsto σ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hσzero, Eventually.of_forall hσpos⟩
  have hR : Tendsto (fun i => (σ i)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hwithin
  choose X m hcomplete p A mA B mB a b Φ Ψ hcurves hdim hlocal hno hfail using
    fun i => hbad (σ i) (hσpos i) (hσone i)
  let : ∀ i, MetricSpace (X i) := m
  let : ∀ i, CompleteSpace (X i) := hcomplete
  let : ∀ i, MetricSpace (A i) := mA
  let : ∀ i, MetricSpace (B i) := mB
  obtain ⟨Y, mY, q, α, hα, hYcomplete, hYproper, hpointed, _hdimY, hYcomp,
      hYsegments, _hside, _hnets⟩ :=
    exists_pointed_limit_of_growing_local_geometry p ((hj.trans hjk).trans hkn)
      hcurves (fun i => (hσpos i).le) hσzero hR hdim hlocal
  let := mY
  let := hYcomplete
  let := hYproper
  have hmax := hpointed.not_exists_small_product_isometry_of_frequently_no_kleinerLott
    (0 : EuclideanSpace ℝ (Fin (k + 1))) hν hνone
    (Frequently.of_forall (fun i => hno (α i)))
  obtain ⟨W, mW, V, mV, w, v, χ, hχ, _hpW, _hcW, _hpV, _hcV,
      _hAconv, _hBconv, _hsubconv, eA, eB, heA, heB,
      R, ε, P, η, L, ζ, _hR, _hε, hP, hη, hL, hζ, f, g, h, hcontrol⟩ :=
    hpointed.exists_two_full_product_limits
      (fun i => Φ (α i)) (hσzero.comp hα.tendsto_atTop)
      (fun i => Ψ (α i)) (hσzero.comp hα.tendsto_atTop)
  let := mW
  let := mV
  obtain ⟨Q, H, hH, hfactor⟩ := Comparison.exists_exact_compatibility_of_maximal_splitting
    hYcomp hjk hYsegments eA eB heA heB hmax
  have hgood := eventually_splittingCompatible_of_full_product_convergence
    (fun i => Φ (α (χ i))) (fun i => Ψ (α (χ i)))
    (hσzero.comp (hα.comp hχ).tendsto_atTop) (hσzero.comp (hα.comp hχ).tendsto_atTop)
    f g h hP hη hL hζ eA eB hcontrol Q H hH hfactor hτ hτone hjk
  obtain ⟨i, hi⟩ := hgood.exists
  exact hfail (α (χ i)) hi

open DifferentialGeometry.Geometry.Comparison
open scoped _root_.ContDiff _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_splitting_compatibility_parameter_riemannian {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) (hkn : k ≤ Module.finrank ℝ E)
    {τ ν : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (hν : 0 < ν) (hνone : ν < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [SigmaCompactSpace M] [CompleteSpace M] (g : SmoothRiemannianMetric I M),
      (∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) → ∀ p : M,
      (∀ y ∈ ball p σ⁻¹, SectionalBoundedBelowAt g y (-σ)) →
      (¬ ∃ (W : Type u) (m : MetricSpace W), letI := m
        ∃ w : W, Nonempty (KleinerLottApproximation.KleinerLottApprox p
          (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (k + 1))), w)) ν)) →
      ∀ (A B : Type u) [MetricSpace A] [MetricSpace B] (a : A) (b : B)
        (φ : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin j)), a)) σ)
        (ψ : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), b)) σ),
        SplittingCompatible φ ψ τ := by
  have neZero_AC7679 : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨σ, hσ, hσone, hσprop⟩ :=
    exists_splitting_compatibility_parameter.{u} hj hjk hkn hτ hτone hν hνone
  refine ⟨σ, hσ, hσone, ?_⟩
  intro M _ _ _ _ _ g hmetric p hsec hno A B _ _ a b φ ψ
  exact hσprop M p
    (Metric.arbitrarily_short_curves_of_metric_segments
      (DifferentialGeometry.Geometry.Comparison.HopfRinow.segments_of_riemannianEDistOf_eq g hmetric))
    ((dimH_mono (subset_univ _)).trans (dimH_univ_le_finrank_of_riemannian_distance g hmetric))
    (exists_local_fourPointComparison_of_sectional_lower_bound g hmetric isOpen_ball hσ.le hsec)
    hno A B a b φ ψ

end DifferentialGeometry.Geometry.Metric.Approximation
