module

public import DifferentialGeometry.Geometry.Metric.Convergence.IntegrableVelocity
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Scaling
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Field

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open Bundle MeasureTheory Filter Topology Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
theorem exists_metric_limit_of_reparam (h : SmoothRiemannianMetric I M)
    (K : ℝ → SmoothRiemannianMetric I M)
    (W : ℝ → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2) {U : Set ℝ}
    (hKjoint : ∀ t ∈ U, ∀ x : M,
      ∀ W0 W1 : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _),
        ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞)
          (fun q : ℝ × M => (K q.1).inner q.2 (W0 q.2) (W1 q.2)) (t, x))
    (hKderiv : ∀ t ∈ U, ∀ x : M, ∀ v : Fin 2 → TangentSpace I x,
      HasDerivAt (fun r => (K r).inner x (v 0) (v 1)) (W t x v) t)
    (θ θ' : ℝ → ℝ) (σ₀ : ℝ) (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ σ, HasDerivAt θ (θ' σ) σ)
    (hθU : ∀ σ, σ₀ ≤ σ → θ σ ∈ U)
    (hbd : ∀ q : ℕ, ∃ C γ : ℝ, 0 < γ ∧ ∀ σ, σ₀ ≤ σ → ∀ x : M,
      |θ' σ| * tensor02CovDerivNormWith (I := I) q (W (θ σ)) (K (θ σ)) (K (θ σ)) x ≤
        C * Real.exp (-(γ * σ))) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ kInf : SmoothRiemannianMetric I M,
      (∀ σ, σ₀ ≤ σ → ∀ x : M, ∀ v : TangentSpace I x,
        lam * h.inner x v v ≤ (K (θ σ)).inner x v v) ∧
      (∀ x : M, ∀ v : TangentSpace I x, lam * h.inner x v v ≤ kInf.inner x v v) ∧
      (∀ q : ℕ, ∃ B : ℝ, ∀ x : M, metricCovDerivNorm (I := I) q kInf h x ≤ B ∧
        ∀ σ, σ₀ ≤ σ → metricCovDerivNorm (I := I) q (K (θ σ)) h x ≤ B) ∧
      (∀ N : ℕ, ∃ B β : ℝ, 0 < β ∧ ∀ σ, σ₀ ≤ σ → ∀ q : ℕ, q ≤ N → ∀ x : M,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q (K (θ σ)) kInf h x ≤ B * Real.exp (-(β * σ))) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  choose C γ hγ hC using hbd
  refine DifferentialGeometry.Geometry.Metric.Convergence.exists_metric_limit_of_exp_decay_velocity (I := I) h (fun σ => K (θ σ))
    (fun σ => θ' σ • W (θ σ)) σ₀ C γ hγ ?_ ?_ ?_
  · intro σ hσ x Wv
    have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × M => (θ q.1, q.2)) (σ, x) :=
      ((hθ.contMDiff.contMDiffAt).comp (σ, x) contMDiffAt_fst).prodMk contMDiffAt_snd
    exact (hKjoint (θ σ) (hθU σ hσ) x (Wv 0) (Wv 1)).comp (σ, x) hmap
  · intro σ hσ x v
    have h1 := (hKderiv (θ σ) (hθU σ hσ) x v).comp σ (hθ' σ)
    refine HasDerivAt.congr_deriv h1 ?_
    simp [mul_comm]
  · intro q σ hσ x
    rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02CovDerivNormWith_smul]
    exact hC q σ hσ x

end DifferentialGeometry.Geometry
