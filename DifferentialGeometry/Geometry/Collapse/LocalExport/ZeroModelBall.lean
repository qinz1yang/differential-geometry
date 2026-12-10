module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.ZeroModelBall.Defs
public import DifferentialGeometry.Geometry.Collapse.SelectedZeroStratumCover
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.UniformMetricModel
public import DifferentialGeometry.Geometry.Collapse.ZeroModel.ZeroModelBalls

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Real Filter Metric
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Convergence

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Producer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem eventually_nonempty_zeroModelFamily (hE : Module.finrank ℝ E = 3)
    {β : ℕ → ℝ} (hβ : 0 < β 1) (hβone : β 1 < 1) {ζ : ℝ} (hβζ : β 1 < ζ) (hζone : ζ < 1)
    {M : ℕ → Type} [∀ α, TopologicalSpace (M α)] [∀ α, ChartedSpace H (M α)]
    [∀ α, IsManifold I ∞ (M α)] [∀ α, T3Space (M α)] [∀ α, SigmaCompactSpace (M α)]
    [∀ α, ConnectedSpace (M α)] [∀ α, CompactSpace (M α)]
    (g : ∀ α, SmoothRiemannianMetric I (M α))
    (ρ : ∀ α, M α → ℝ) (hρc : ∀ α, Continuous (ρ α)) (hρ : ∀ α x, 0 < ρ α x)
    {ι : Type} {N C : ι → Type} [mN : ∀ b, MetricSpace (N b)] [∀ b, ChartedSpace H (N b)]
    [∀ b, IsManifold I ∞ (N b)] [∀ b, SigmaCompactSpace (N b)] [∀ b, ConnectedSpace (N b)]
    [∀ b, RiemannianBundle (fun x : N b => TangentSpace I x)] [∀ b, IsRiemannianManifold I (N b)]
    [∀ b, CompleteSpace (N b)]
    [∀ b, IsContinuousRiemannianBundle E (fun x : N b => TangentSpace I x)]
    [∀ b, T2Space (TangentBundle I (N b))] [mC : ∀ b, MetricSpace (C b)]
    [∀ b, ProperSpace (C b)]
    (gN : ∀ b, SmoothRiemannianMetric I (N b)) (hgN : ∀ b, TensorInner.Tangent.IsMetricNorm (I := I) (gN b))
    (hsecN : ∀ b x, SectionalBoundedBelowAt (gN b) x 0)
    (n : ∀ b, N b) (o : ∀ b, C b) (Hc : ∀ b, RadialConeData (o b))
    (hcone : ∀ b : ι, ∀ τ : ℝ, 0 < τ → τ < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
      Nonempty (@Approximation.KleinerLottApproximation.KleinerLottApprox (N b) (C b) ((mN b).rescale R⁻¹ (inv_pos.mpr hR)) (mC b)
        (n b) (o b) τ))
    (hmodel : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → ∀ z : ∀ j, M (a j),
      ∃ b : ι, ∃ k : ℕ → ℕ, StrictMono k ∧
        @Approximation.PointedGHConverges (fun j => M (a (k j)))
          (fun j => (inducedMetricSpace (g (a (k j)))).rescale (ρ (a (k j)) (z (k j)))⁻¹
            (inv_pos.mpr (hρ _ _)))
          (N b) (mN b) (fun j => z (k j)) (n b) ∧
        (∃ jm : ∀ j, PartialDiffeomorph I I (N b) (M (a (k j))) ∞, (∀ j, jm j (n b) = z (k j)) ∧
          ∀ r : ℝ, 0 < r → ∃ i₀ : ℕ, ∃ hsub : ∀ l,
            ((⟨Metric.ball (n b) r, Metric.isOpen_ball⟩ : TopologicalSpace.Opens (N b)) :
              Set (N b)) ⊆ (jm (l + i₀)).source,
            ∀ K : Set (⟨Metric.ball (n b) r, Metric.isOpen_ball⟩ : TopologicalSpace.Opens (N b)),
              IsCompact K → MetricCPConvergenceOn K 1
                (fun l => DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn (jm (l + i₀)) _ (hsub l)
                  (scaleMetric ((ρ (a (k (l + i₀))) (z (k (l + i₀))))⁻¹ ^ 2)
                    (pow_pos (inv_pos.mpr (hρ _ _)) 2) (g (a (k (l + i₀))))))
                ((gN b).restrictOpen _) ((gN b).restrictOpen _)) ∧
        ∃ Hb : ℕ → ℝ, Tendsto Hb atTop atTop ∧ ∀ j,
          ∀ y ∈ @Metric.ball (M (a (k j)))
            ((inducedMetricSpace (g (a (k j)))).rescale (ρ (a (k j)) (z (k j)))⁻¹
              (inv_pos.mpr (hρ _ _))).toPseudoMetricSpace (z (k j)) (Hb j),
            SectionalBoundedBelowAt (scaleMetric ((ρ (a (k j)) (z (k j)))⁻¹ ^ 2)
              (pow_pos (inv_pos.mpr (hρ _ _)) 2) (g (a (k j)))) y (-((Hb j)⁻¹ ^ 2)))
    {e : ℝ} (he : 0 < e) (he1 : e < 1 / 40) :
    ∃ ε δ T V : ℝ, 0 < ε ∧ ε < 1 / 4 ∧ 0 < δ ∧ 0 < T ∧ T ≤ V ∧ ∃ α₀ : ℕ, ∀ α : ℕ, α₀ < α →
      letI := inducedMetricSpace (g α)
      Nonempty (ZeroModelFamily I (M α) (g α) (ρ α) (hρ α) β N C o δ ε e T V) := by
  obtain ⟨ε, δ, Λ', T, V, hε, hεq, hδ, -, hT, -, hTV, α₀, h⟩ :=
    exists_selected_zero_stratum_cover_with_model_balls hE hβ hβone hβζ hζone g ρ hρc hρ gN hgN hsecN n
      o Hc hcone hmodel he he1
  refine ⟨ε, δ, T, V, hε, hεq, hδ, hT, hTV, α₀, fun α hα => ?_⟩
  obtain ⟨r, hr, b, η, hrange, J, hfin, hdisj, hmeet, -, -, hcover, -, -, hend, hitem⟩ := h α hα
  let _ : MetricSpace (M α) := inducedMetricSpace (g α)
  exact ⟨{ centres := J
           finite_centres := hfin
           zero := fun i hi =>
             { center := i
               radius := r i
               radius_pos := hr i
               model := b i
               coneMap := (hitem i hi).1.some
               radial := η i
               radial_spec := (hitem i hi).2.1
               modelChart := fun ρ' h => ((hitem i hi).2.2 ρ' h).choose
               modelChart_source := fun ρ' h => ((hitem i hi).2.2 ρ' h).choose_spec.1
               modelChart_target := fun ρ' h => ((hitem i hi).2.2 ρ' h).choose_spec.2 }
           zero_center := fun _ _ => rfl
           radius_mem := fun i _ => hrange i
           disjoint := fun _ hi _ hj hij => hdisj hi hj hij
           meets_stratum := fun i hi => hmeet i hi
           covers_stratum := fun _ hq => hcover hq
           one_end := fun i hi => hend i hi }⟩

end Producer

end DifferentialGeometry.Geometry.Collapse
