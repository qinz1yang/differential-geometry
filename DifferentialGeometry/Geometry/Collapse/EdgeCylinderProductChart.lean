module

public import DifferentialGeometry.Geometry.Metric.Splitting.ProductDistance
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceCarrier
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactor
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import DifferentialGeometry.Geometry.Metric.Splitting.SurfaceFactor
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Order.ENatWithTop

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter WithLp Manifold Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Splitting

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "P" => Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - Module.finrank ℝ ℝ) → ℝ

theorem exists_edgeCylinderProductChart {N W S : Type} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N] [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N] [MetricSpace W]
    [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] {k : ℕ}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) (((k : ℕ∞) : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hk : 2 ≤ (k : ℕ∞))
    (hnorm : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E3) x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x v v)))
    (hsec : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E3) x), 0 ≤ G.sectionalCurvature x v w)
    (e : N ≃ᵢ WithLp 2 (ℝ × W)) :
    letI := splittingFactorChartedSpace G hk hnorm e
    letI := splittingFactor_isManifold_one G hk hnorm e
    ∀ (φ : S ≃ₜ {x : N // (e x).fst = 0}),
      ContMDiff (𝓡 2) 𝓘(ℝ, P) ((k + 2 : ℕ) : ℕ∞ω) φ →
      ContMDiff 𝓘(ℝ, P) (𝓡 2) ((k + 2 : ℕ) : ℕ∞ω) φ.symm →
      ∀ {n : ℕ∞ω} (κ : ContMDiffRiemannianMetric (𝓡 2) n E2 (TangentSpace (𝓡 2) : S → Type _)),
      (∀ (x : S) (v w : TangentSpace (𝓡 2) x),
        κ.inner x v w = (inducedMetric G hk hnorm e).inner (φ x)
          (mfderiv (𝓡 2) 𝓘(ℝ, P) φ x v) (mfderiv (𝓡 2) 𝓘(ℝ, P) φ x w)) →
      ∃ Θ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (ℝ × S) N ((k + 2 : ℕ) : ℕ∞ω),
        (∀ p : ℝ × S, e (Θ p) = WithLp.toLp 2 (p.1, (e (φ p.2 : N)).snd)) ∧
        ∀ (p : ℝ × S) (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p),
          G.inner (Θ p) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p v)
            (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p w) = v.1 * w.1 + κ.inner p.2 v.2 w.2 := by
  let _ := splittingFactorChartedSpace G hk hnorm e
  let _ := splittingFactor_isManifold_one G hk hnorm e
  intro φ hφ hφs n κ hκ
  rcases surfaceFactor_of_exactSplitting_noncompact G hk hnorm hsec e with
    ⟨-, -, -, -, -, -, hΨ, hΨs, hpullΨ⟩
  let Ψ := splittingProductDiffeomorph G hk hnorm e
  have hn : (((k : ℕ∞) : ℕ∞ω) + 2) = ((k + 2 : ℕ) : ℕ∞ω) :=
    DifferentialGeometry.Analysis.withTop_natCast_add_two k
  replace hΨ := hΨ.of_le hn.symm.le
  replace hΨs := hΨs.of_le hn.symm.le
  let Θ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (ℝ × S) N ((k + 2 : ℕ) : ℕ∞ω) :=
    { toEquiv := (Equiv.prodCongr (Equiv.refl ℝ) φ.toEquiv).trans Ψ.toEquiv
      contMDiff_toFun := hΨ.comp (contMDiff_fst.prodMk (hφ.comp contMDiff_snd))
      contMDiff_invFun := (contMDiff_fst.comp hΨs).prodMk (hφs.comp (contMDiff_snd.comp hΨs)) }
  have hΘ : ∀ p : ℝ × S, Θ p = Ψ (p.1, φ p.2) := fun _ => rfl
  have hΘfun : (Θ : ℝ × S → N) = fun q : ℝ × S => Ψ (q.1, φ q.2) := funext hΘ
  refine ⟨Θ, fun p => ?_, fun p v w => ?_⟩
  · rw [hΘ, show Ψ = splittingProductDiffeomorph G hk hnorm e from rfl,
      DifferentialGeometry.Geometry.Metric.Approximation.splittingProductDiffeomorph_apply, splittingFactorProductEquiv_apply,
      IsometryEquiv.apply_symm_apply]
    rfl
  · have hk1 : ((k + 2 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
    let dφ := mfderiv (𝓡 2) 𝓘(ℝ, P) φ p.2
    let L := (ContinuousLinearMap.fst ℝ ℝ E2).prod
      (dφ.comp (ContinuousLinearMap.snd ℝ ℝ E2))
    have hφd := (hφ p.2).mdifferentiableAt hk1
    have hΨd := (hΨ (p.1, φ p.2)).mdifferentiableAt hk1
    have hpr : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P))
        (fun q : ℝ × S => (q.1, φ q.2)) p L :=
      (hasMFDerivAt_fst p).prodMk (hφd.hasMFDerivAt.comp p (hasMFDerivAt_snd p))
    have hmf : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (fun q : ℝ × S => Ψ (q.1, φ q.2)) p =
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) 𝓘(ℝ, E3) Ψ (p.1, φ p.2)).comp L :=
      (hΨd.hasMFDerivAt.comp p hpr).mfderiv
    have hD : ∀ u : ℝ × E2, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p u =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) 𝓘(ℝ, E3) Ψ (p.1, φ p.2)
          ((u.1, dφ u.2) : ℝ × P) := by
      intro u
      rw [hΘfun, hmf]
      rfl
    rw [hD v, hD w, hΘ]
    refine (hpullΨ (p.1, φ p.2) (v.1, dφ v.2) (w.1, dφ w.2)).trans ?_
    rw [← hκ p.2 v.2 w.2]
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm]

end DifferentialGeometry.Geometry.Collapse
