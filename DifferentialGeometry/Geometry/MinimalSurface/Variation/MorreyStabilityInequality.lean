module

public import DifferentialGeometry.Geometry.MinimalSurface.MorreyLeastAreaSmooth
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDiskExtension
public import DifferentialGeometry.Geometry.MinimalSurface.Variation.RegularStabilityInequality

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Topology
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold _root_.Topology BigOperators RealInnerProductSpace

namespace DifferentialGeometry.Geometry

open Riemannian Riemannian.CovariantDerivativeAlong

private local instance (N : TopologicalSpace.Opens ℂ) : MeasurableSpace N := borel N
private local instance (N : TopologicalSpace.Opens ℂ) : BorelSpace N := ⟨rfl⟩
private local instance (N : TopologicalSpace.Opens ℂ) : LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
local instance MorreyStabilityInequality.instSigmaCompactSpaceSubtypeComplexMemOpens_differentialGeometry (N : TopologicalSpace.Opens ℂ) : SigmaCompactSpace N := by infer_instance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem sum_secondFundamentalForm_orthonormal_eq_zero (N : TopologicalSpace.Opens ℂ)
    (gN : SmoothRiemannianMetric 𝓘(ℝ, ℂ) N)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M)
    (hU : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun q : N => U q))
    (hmetric : ∀ (z : N) (v w : ℂ),
      g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z w) = gN.inner z v w)
    (z : N) (hconf : DiskMapConformalAt g U z) (htension : diskMapTension g U z = 0)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) z))
    (hb : ∀ i j, gN.inner z (b i) (b j) = if i = j then 1 else 0) :
    ∑ i : Fin 2, secondFundamentalFormAmbientAt gN g (fun q : N => U q) z (b i) (b i) = 0 :=
  DifferentialGeometry.Geometry.sum_secondFundamentalForm_orthonormal_eq_zero_of_harmonic_conformal
    N gN g U hU hmetric z hconf htension b hb

theorem IsMorreyDisk.stability_inequality_regular [T3Space M] (hdim : Module.finrank ℝ E = 3)
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ : freeLoop M}
    (hγ : IsSmoothEmbeddedLoop (E := E) γ) {u : C(closedDisk, M)} (hu : IsMorreyDisk g γ u)
    {U : ℂ → M} (hExt : SmoothDiskExtension (E := E) u U) (W : Set M) (hW : Set.range u ⊆ W)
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
    Integrable J μ ∧ 0 ≤ ∫ q : N, J q ∂μ := by
  intro gN μ J
  have hmin : ∀ v : C(closedDisk, M), DiskSmoothUpToBoundary (E := E) v →
      DiskWeakJordanTrace γ v → Set.range v ⊆ W →
        riemannianDiskArea g u ≤ riemannianDiskArea g v := by
    intro v hv hw hWv
    rw [hu.area_eq_morreyLeastAreaS hdim hγ hW]
    exact morreyLeastAreaS_le g hv hw hWv
  have hmetric : ∀ (z : N) (v w : ℂ),
      g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z w) =
        gN.inner z v w := by
    intro z v w
    have hdf := DifferentialGeometry.mfderiv_restrict_open (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, E)) U N z
    exact (congrArg (fun L : ℂ →L[ℝ] E => g.inner (U z) (L v) (L w)) hdf).symm
  have hmean : ∀ (q : N) (b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) q)),
      (∀ i j, gN.inner q (b i) (b j) = if i = j then 1 else 0) →
      ∑ i : Fin 2, secondFundamentalFormAmbientAt gN g (fun p : N => U p) q (b i) (b i) = 0 :=
    fun q b' hb' => sum_secondFundamentalForm_orthonormal_eq_zero N gN g U hUN hmetric q
      (hu.conformal_of_extension hExt q (hNball q.property))
      (hu.tension_eq_zero_of_extension hExt q (hNball q.property)) b' hb'
  exact DifferentialGeometry.Geometry.stability_inequality_regular hdim g W γ hExt hW hu.trace
    hmin N hNball hUN hiN hint ν hν hunit hnormal hmean φ hφ hφc b hb

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem SmoothDiskExtension.contMDiff_unitBall {u : C(closedDisk, M)} {U : ℂ → M}
    (hExt : SmoothDiskExtension (E := E) u U) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞
      (fun q : (TopologicalSpace.Opens.mk (Metric.ball (0 : ℂ) 1) Metric.isOpen_ball) => U q) := by
  obtain ⟨_, s, _, hDs, hUs⟩ := hExt
  exact hUs.comp_contMDiff contMDiff_subtype_val
    (fun q => hDs (Metric.ball_subset_closedBall q.property))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem injective_mfderiv_unitBall {U : ℂ → M}
    (hinj : ∀ z ∈ Metric.ball (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)) :
    ∀ q : (TopologicalSpace.Opens.mk (Metric.ball (0 : ℂ) 1) Metric.isOpen_ball),
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : (TopologicalSpace.Opens.mk
        (Metric.ball (0 : ℂ) 1) Metric.isOpen_ball) => U p) q) := by
  intro q
  rw [DifferentialGeometry.mfderiv_restrict_open (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, E)) U _ q]
  exact hinj q q.property

end DifferentialGeometry.Geometry
