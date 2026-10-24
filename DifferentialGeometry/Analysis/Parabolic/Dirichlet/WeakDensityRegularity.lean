import DifferentialGeometry.Analysis.Parabolic.Dirichlet.CutoffScalarSource
import DifferentialGeometry.Analysis.Parabolic.Dirichlet.LocalSecondDerivative
import DifferentialGeometry.Analysis.Parabolic.Dirichlet.WeakDensityTimeDerivative
import DifferentialGeometry.Analysis.Parabolic.MetricDivergenceRegularity

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

private local instance h1ComplDirichletBilinearSeminormed
    {q : SmoothRiemannianMetric I_hs M} :
    SeminormedAddCommGroup (H1ComplDirichlet q →L[ℝ] H1ComplDirichlet q →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toSeminormedAddCommGroup ℝ ℝ
    (H1ComplDirichlet q) (H1ComplDirichlet q →L[ℝ] ℝ)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id ℝ) inferInstance

theorem exists_local_dirichlet_second_weak_derivative_of_weighted_weak_equation
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (U F : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (K : Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω)
    (hweak : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, MetricExtension.densityOnEuclid (G.metric p.1) α p.2 * U p *
        fderiv ℝ φ p (1, 0) ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        (∑ j, ∫ p, (∑ i, MetricExtension.weightedInvGramOnEuclid
            (G.metric p.1) α i j p.2 * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) -
        ∫ p, F p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω))
    {c d : ℝ} (hac : a < c) (hdb : d < b)
    {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Lp ℝ 2 (((volume.restrict (Icc a b)).restrict (Icc c d)).prod
          (volume.restrict Ω₀)),
      (∀ i k, ∀ᵐ t ∂(volume.restrict (Icc a b)).restrict (Icc c d),
        DeGiorgi.HasWeakPartialDeriv k (fun x => H i k (t, x))
          (fun x => K i (t, x)) Ω₀) ∧
      ∀ᵐ t ∂(volume.restrict (Icc a b)).restrict (Icc c d),
        Sobolev.Euclidean.MemWkp 2 2 (fun x => U (t, x)) Ω₀ := by
  classical
  have hA (i j : Fin (Module.finrank ℝ EuN)) :
      MemLp (fun p : ℝ × EuStd =>
        MetricExtension.weightedInvGramOnEuclid (G.metric p.1) α i j p.2) ∞
        ((volume.restrict (Icc a b)).prod (volume.restrict Ω)) := by
    have hm := (MetricExtension.weightedInvGramOnEuclid_family_contDiffOn
      hG hreg α hΩs i j).continuousOn.memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩc) (measurableSet_Icc.prod hΩ.measurableSet)
      (Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at hm
    exact hm
  have hweak' : ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, MetricExtension.densityOnEuclid (G.metric p.1) α p.2 * U p *
          fderiv ℝ φ p (1, 0) ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        (∑ i, ∑ j, ∫ p,
          MetricExtension.weightedInvGramOnEuclid (G.metric p.1) α i j p.2 * K i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) -
        ∫ p, F p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω) := by
    intro φ hφ hφc hφs
    have hInt (i j : Fin (Module.finrank ℝ EuN)) :
        Integrable (fun p : ℝ × EuStd =>
          MetricExtension.weightedInvGramOnEuclid (G.metric p.1) α i j p.2 * K i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1))
          ((volume.restrict (Icc a b)).prod (volume.restrict Ω)) := by
      have hAK : MemLp (fun p : ℝ × EuStd =>
          MetricExtension.weightedInvGramOnEuclid (G.metric p.1) α i j p.2 * K i p) 2
          ((volume.restrict (Icc a b)).prod (volume.restrict Ω)) :=
        (hA i j).fun_mul (r := 2) (Lp.memLp (K i))
      have hd : MemLp (fun p : ℝ × EuStd =>
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)) 2
          ((volume.restrict (Icc a b)).prod (volume.restrict Ω)) :=
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          (hφc.fderiv_apply ℝ _)
      exact (hAK.integrable_mul hd).congr
        (Eventually.of_forall fun p => by simp only [Pi.mul_apply, mul_assoc])
    rw [hweak φ hφ hφc hφs]
    congr 1
    calc
      (∑ j, ∫ p, (∑ i,
            MetricExtension.weightedInvGramOnEuclid (G.metric p.1) α i j p.2 * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω))
          = ∑ j, ∑ i, ∫ p,
              MetricExtension.weightedInvGramOnEuclid (G.metric p.1) α i j p.2 * K i p *
              fderiv ℝ φ p (0, EuclideanSpace.single j 1)
                ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [show (fun p : ℝ × EuStd => (∑ i,
                MetricExtension.weightedInvGramOnEuclid (G.metric p.1) α i j p.2 * K i p) *
                fderiv ℝ φ p (0, EuclideanSpace.single j 1)) =
                fun p => ∑ i,
                  MetricExtension.weightedInvGramOnEuclid (G.metric p.1) α i j p.2 * K i p *
                    fderiv ℝ φ p (0, EuclideanSpace.single j 1) by
              funext p
              rw [Finset.sum_mul]]
            rw [integral_finsetSum]
            exact fun i _ => hInt i j
      _ = ∑ i, ∑ j, ∫ p,
              MetricExtension.weightedInvGramOnEuclid (G.metric p.1) α i j p.2 * K i p *
              fderiv ℝ φ p (0, EuclideanSpace.single j 1)
                ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω) := Finset.sum_comm
  obtain ⟨H, hH, hU, _⟩ := exists_local_second_weak_derivative_of_metric_divergence_equation
    (g := G.metric) hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb U F K hspatial hweak'
  exact ⟨H, hH, hU⟩
end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end
