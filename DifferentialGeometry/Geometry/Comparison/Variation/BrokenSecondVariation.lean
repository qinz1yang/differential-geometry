module

public import DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation

@[expose] public section

noncomputable section

open Set Function Filter Manifold Bundle MeasureTheory intervalIntegral
open scoped Topology Manifold ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem hasDerivAt_deriv_sum_curveEnergy_of_broken_geodesic
    {n : ℕ} (g : SmoothRiemannianMetric I M)
    (α : Fin (n + 1) → ℝ → ℝ → M) (L : Fin (n + 1) → ℝ)
    (hL : ∀ i, 0 < L i)
    (hvar : ∀ i, IsSmoothVariation (I := I) (α i))
    (hgeo : ∀ i, IsGeodesicOn (I := I) g (α i 0) (Set.Icc 0 (L i)))
    (hjoin : ∀ i : Fin n, ∀ᶠ z in 𝓝 (0 : ℝ),
      α i.castSucc z (L i.castSucc) = α i.succ z 0)
    (hvel : ∀ i : Fin n,
      centralVelocity (I := I) (α i.castSucc) (L i.castSucc) =
        centralVelocity (I := I) (α i.succ) 0) :
    HasDerivAt
      (fun z : ℝ => deriv (fun y : ℝ =>
        ∑ i : Fin (n + 1), curveEnergy (I := I) g (α i y) 0 (L i)) z)
      (2 * (∑ i : Fin (n + 1), indexForm (I := I) g (α i 0) 0 (L i)
          (fun t => centralVariationField (I := I) (α i) t)
          (fun t => centralVariationField (I := I) (α i) t)) +
        2 * secondVariationBoundary (I := I) g (α (Fin.last n)) (L (Fin.last n)) -
        2 * secondVariationBoundary (I := I) g (α 0) 0) 0 := by
  classical
  have hsingle (i : Fin (n + 1)) :
      HasDerivAt
        (fun z : ℝ => deriv (fun y : ℝ => curveEnergy (I := I) g (α i y) 0 (L i)) z)
        (2 * (indexForm (I := I) g (α i 0) 0 (L i)
            (fun t => centralVariationField (I := I) (α i) t)
            (fun t => centralVariationField (I := I) (α i) t) +
          secondVariationBoundary (I := I) g (α i) (L i) -
          secondVariationBoundary (I := I) g (α i) 0)) 0 :=
    secondVariation_curveEnergy_eq_indexForm_add_boundary (I := I) g (α i) (L i)
      (hvar i) (hL i) (hgeo i)
  have hseam (i : Fin n) :
      secondVariationBoundary (I := I) g (α i.castSucc) (L i.castSucc) =
        secondVariationBoundary (I := I) g (α i.succ) 0 := by
    have hpoint : α i.castSucc 0 (L i.castSucc) = α i.succ 0 0 :=
      (hjoin i).self_of_nhds
    have hacc : centralVariationAcceleration (I := I) g (α i.castSucc) (L i.castSucc) =
        centralVariationAcceleration (I := I) g (α i.succ) 0 := by
      have hV : ∀ᶠ s in 𝓝 (0 : ℝ),
          ((mfderiv (𝓘(ℝ, ℝ)) I
              (fun r : ℝ => α i.castSucc r (L i.castSucc)) s) (1 : ℝ) : E) =
            ((mfderiv (𝓘(ℝ, ℝ)) I (fun r : ℝ => α i.succ r 0) s) (1 : ℝ) : E) := by
        rcases Metric.eventually_nhds_iff.mp (hjoin i) with ⟨ε, hε, hεP⟩
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
        have hs' : dist s 0 < ε := by simpa [Metric.mem_ball] using hs
        have hδ : 0 < ε - dist s 0 := by linarith
        have hloc : (fun r : ℝ => α i.castSucc r (L i.castSucc)) =ᶠ[𝓝 s]
            (fun r : ℝ => α i.succ r 0) := by
          filter_upwards [Metric.ball_mem_nhds s hδ] with r hr
          exact hεP (by
            have hr' : dist r s < ε - dist s 0 := by
              simpa [Metric.mem_ball] using hr
            calc dist r 0 ≤ dist r s + dist s 0 := dist_triangle _ _ _
              _ < (ε - dist s 0) + dist s 0 := by linarith
              _ = ε := by ring)
        exact congrArg (fun A : ℝ →L[ℝ] TangentSpace I (α i.succ s 0) =>
          A (1 : ℝ)) hloc.mfderiv_eq
      have hcov := covDerivAlong_congr_curve (I := I) g
        (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I
          (fun r : ℝ => α i.castSucc r (L i.castSucc)) s (1 : ℝ))
        (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun r : ℝ => α i.succ r 0) s (1 : ℝ))
        (hjoin i) hV
      simpa only [centralVariationAcceleration] using hcov
    unfold secondVariationBoundary
    rw [hpoint, hacc, hvel i]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hsingle i)
  have hderiv (z : ℝ) :
      deriv (fun y : ℝ =>
        ∑ i : Fin (n + 1), curveEnergy (I := I) g (α i y) 0 (L i)) z =
      ∑ i : Fin (n + 1),
        deriv (fun y : ℝ => curveEnergy (I := I) g (α i y) 0 (L i)) z := by
    apply deriv_fun_sum
    intro i _
    exact (curveEnergy_hasDerivAt (I := I) g (α i) (hvar i) 0 (L i) z).differentiableAt
  have heq : (fun z : ℝ => deriv (fun y : ℝ =>
      ∑ i : Fin (n + 1), curveEnergy (I := I) g (α i y) 0 (L i)) z) =
      (fun z : ℝ => ∑ i : Fin (n + 1),
        deriv (fun y : ℝ => curveEnergy (I := I) g (α i y) 0 (L i)) z) :=
    funext hderiv
  rw [heq]
  apply hsum.congr_deriv
  change (∑ i : Fin (n + 1),
      (2 * (indexForm (I := I) g (α i 0) 0 (L i)
          (fun t => centralVariationField (I := I) (α i) t)
          (fun t => centralVariationField (I := I) (α i) t) +
        secondVariationBoundary (I := I) g (α i) (L i) -
        secondVariationBoundary (I := I) g (α i) 0))) =
    2 * (∑ i : Fin (n + 1), indexForm (I := I) g (α i 0) 0 (L i)
        (fun t => centralVariationField (I := I) (α i) t)
        (fun t => centralVariationField (I := I) (α i) t)) +
      2 * secondVariationBoundary (I := I) g (α (Fin.last n)) (L (Fin.last n)) -
      2 * secondVariationBoundary (I := I) g (α 0) 0
  simp only [mul_add, mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Fin.sum_univ_castSucc (fun i => secondVariationBoundary (I := I) g (α i) (L i)),
    Fin.sum_univ_succ (fun i => secondVariationBoundary (I := I) g (α i) 0)]
  have hs : (∑ i : Fin n,
      secondVariationBoundary (I := I) g (α i.castSucc) (L i.castSucc)) =
      ∑ i : Fin n, secondVariationBoundary (I := I) g (α i.succ) 0 :=
    Finset.sum_congr rfl (fun i _ => hseam i)
  rw [hs]
  ring

end Variation
end Riemannian
end Geometry
end DifferentialGeometry

end
