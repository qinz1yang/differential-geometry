import Mathlib
import DifferentialGeometry.Geometry.Measure.Area.InducedVolume
import DifferentialGeometry.Geometry.MinimalSurface.Variation.NormalCompetitorVariation
import DifferentialGeometry.Geometry.MinimalSurface.Variation.NormalSecondVariationDensity
import DifferentialGeometry.Geometry.Submanifold.NormalBundle.DiskWeingartenNorm
import DifferentialGeometry.Geometry.Metric.SmoothTangentScaling
import DifferentialGeometry.Geometry.MinimalSurface.Variation.NormalStability
import DifferentialGeometry.Geometry.MinimalSurface.Stability

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Topology
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold _root_.Topology BigOperators

namespace DifferentialGeometry.Geometry

open Riemannian Riemannian.CovariantDerivativeAlong

private local instance (N : TopologicalSpace.Opens ℂ) : MeasurableSpace N := borel N
private local instance (N : TopologicalSpace.Opens ℂ) : BorelSpace N := ⟨rfl⟩
private local instance (N : TopologicalSpace.Opens ℂ) : LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
private local instance (N : TopologicalSpace.Opens ℂ) : SigmaCompactSpace N := by infer_instance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem contMDiffOn_normalSection (N : TopologicalSpace.Opens ℂ) (U : ℂ → M)
    (ν : ∀ q : N, TangentSpace 𝓘(ℝ, E) (U q))
    (hν : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, E).tangent) ∞
      (fun q : N => (⟨U q, ν q⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (φ : N → ℝ) (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ)
    (Wsec : ∀ q : ℂ, TangentSpace 𝓘(ℝ, E) (U q))
    (hW_eq : ∀ q : N, (Wsec q : E) = φ q • (ν q : E)) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q : ℂ => (⟨U q, Wsec q⟩ : TangentBundle 𝓘(ℝ, E) M)) (N : Set ℂ) := by
  have hsub : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q : N => (⟨U q, Wsec q⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
    have h := (contMDiff_tangent_scaling (I := 𝓘(ℝ, E)) (M := M) (n := ∞)).comp
      (hφ.prodMk hν)
    refine h.congr ?_
    intro q
    simp only [Function.comp_apply]
    exact congrArg (fun v : E => (⟨U q, v⟩ : TangentBundle 𝓘(ℝ, E) M)) (hW_eq q)
  intro z hz
  exact (contMDiffAt_subtype_iff (U := N)
    (f := fun q : ℂ => (⟨U q, Wsec q⟩ : TangentBundle 𝓘(ℝ, E) M))
    |>.mp (hsub.contMDiffAt (x := (⟨z, hz⟩ : N)))).contMDiffWithinAt

theorem deriv2_areaDensity_eq_jacobi (hdim : Module.finrank ℝ E = 3)
    (N : TopologicalSpace.Opens ℂ) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M)
    (hU : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun q : N => U q))
    (hi : ∀ q : N, Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : N => U p) q))
    (ν : ∀ q : N, TangentSpace 𝓘(ℝ, E) (U q))
    (hν : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, E).tangent) ∞
      (fun q : N => (⟨U q, ν q⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hunit : ∀ q : N, g.inner (U q) (ν q) (ν q) = 1)
    (hnormal : ∀ (q : N) (v : ℂ), g.inner (U q) (ν q)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : N => U p) q v) = 0)
    (φ : N → ℝ) (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ)
    (Wsec : ∀ q : ℂ, TangentSpace 𝓘(ℝ, E) (U q))
    (hW : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q : ℂ => (⟨U q, Wsec q⟩ : TangentBundle 𝓘(ℝ, E) M)) (N : Set ℂ))
    (hW_eq : ∀ q : N, (Wsec q : E) = φ q • (ν q : E))
    {F : ℝ × ℂ → M} {V : Set (ℝ × ℂ)} (hV : IsOpen V) (hVN : ∀ p ∈ V, p.2 ∈ N)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) ∞ F V)
    (h0V : ∀ z ∈ N, ((0 : ℝ), z) ∈ V) (hF0 : ∀ z ∈ N, F (0, z) = U z)
    (hvel : ∀ (z : ℂ) (hz : z ∈ N),
      (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) F (0, z) (1, 0) : E) = φ ⟨z, hz⟩ • (ν ⟨z, hz⟩ : E))
    (hacc : ∀ z ∈ N, covDerivAlong g (fun s : ℝ => F (s, z))
      (fun s => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => F (r, z)) s (1 : ℝ)) 0 = 0)
    (z : N) (b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) z))
    (hb : ∀ i j, (g.pullback (fun q : N => U q) hU hi).inner z (b i) (b j) =
      if i = j then 1 else 0)
    (hmean : ∑ i : Fin 2, secondFundamentalFormAmbientAt (g.pullback (fun q : N => U q) hU hi)
      g (fun q : N => U q) z (b i) (b i) = 0) :
    let gN := g.pullback (fun q : N => U q) hU hi
    let II := secondFundamentalFormAmbientAt gN g (fun q : N => U q) z
    deriv (deriv (fun t => riemannianAreaDensity g (fun y => F (t, y)) z)) 0 =
      riemannianAreaDensity g U z *
        (gN.inner z (gradFun gN φ z) (gradFun gN φ z) -
          φ z ^ 2 *
            ((∑ i : Fin 2, g.inner (U z) ((riemannOp (LeviCivita g) (U z)) (ν z)
                (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z (b i)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z (b i)))
                (ν z)) +
              ∑ i : Fin 2, ∑ j : Fin 2,
                g.inner (U z) (II (b i) (b j)) (II (b i) (b j)))) := by
  classical
  intro gN II
  exact DifferentialGeometry.Geometry.deriv_deriv_areaDensity_eq_jacobi hdim N g U hU hi ν hν
    hunit hnormal φ hφ Wsec hW hW_eq hV hVN hF h0V hF0 hvel hacc z b hb hmean

theorem stability_inequality_regular (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (W : Set M) (γ : freeLoop M)
    {u : C(closedDisk, M)} {U : ℂ → M} (hExt : SmoothDiskExtension (E := E) u U)
    (hW : Set.range u ⊆ W) (htr : DiskWeakJordanTrace γ u)
    (hmin : ∀ v : C(closedDisk, M), DiskSmoothUpToBoundary (E := E) v →
      DiskWeakJordanTrace γ v → Set.range v ⊆ W → riemannianDiskArea g u ≤ riemannianDiskArea g v)
    (N : TopologicalSpace.Opens ℂ) (hNball : (N : Set ℂ) ⊆ Metric.ball 0 1)
    (hUN : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun q : N => U q))
    (hiN : ∀ q : N, Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : N => U p) q))
    (hint : ∀ z ∈ N, U z ∈ interior W)
    (ν : ∀ q : N, TangentSpace 𝓘(ℝ, E) (U q))
    (hν : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, E).tangent) ∞
      (fun q : N => (⟨U q, ν q⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hunit : ∀ q : N, g.inner (U q) (ν q) (ν q) = 1)
    (hnormal : ∀ (q : N) (v : ℂ), g.inner (U q) (ν q)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : N => U p) q v) = 0)
    (hmean : ∀ (q : N) (b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) q)),
      (∀ i j, (g.pullback (fun p : N => U p) hUN hiN).inner q (b i) (b j) =
        if i = j then 1 else 0) →
      ∑ i : Fin 2, secondFundamentalFormAmbientAt (g.pullback (fun p : N => U p) hUN hiN)
        g (fun p : N => U p) q (b i) (b i) = 0)
    (φ : N → ℝ) (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (b : ∀ q : N, Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) q))
    (hb : ∀ (q : N) (i j : Fin 2),
      (g.pullback (fun p : N => U p) hUN hiN).inner q (b q i) (b q j) = if i = j then 1 else 0) :
    let gN := g.pullback (fun p : N => U p) hUN hiN
    let μ := riemannianVolumeMeasure (I := 𝓘(ℝ, ℂ)) (M := N) gN
    let J : N → ℝ := fun q =>
      let II := secondFundamentalFormAmbientAt gN g (fun p : N => U p) q
      gN.inner q (gradFun gN φ q) (gradFun gN φ q) -
        φ q ^ 2 * ((∑ i : Fin 2, g.inner (U q) ((riemannOp (LeviCivita g) (U q)) (ν q)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U q (b q i)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U q (b q i)))
            (ν q)) +
          ∑ i : Fin 2, ∑ j : Fin 2, g.inner (U q) (II (b q i) (b q j)) (II (b q i) (b q j)))
    Integrable J μ ∧ 0 ≤ ∫ q : N, J q ∂μ := DifferentialGeometry.Geometry.integral_stability_inequality_of_stable hdim g W γ hExt hW htr
    hmin N hNball hUN hiN hint ν hν hunit hnormal hmean φ hφ hφc b hb
end DifferentialGeometry.Geometry
