import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.HamiltonIvey
import DifferentialGeometry.Analysis.Spectral.BundleLowerKyFan
import DifferentialGeometry.Geometry.Bundle.Hom.Trace
import DifferentialGeometry.Geometry.Metric.Family.Basic

noncomputable section

open Bundle CovariantDerivative Filter Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem hamilton_ivey_inequality_of_complete_endomorphism_evolution
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (R : ℝ → M → ℝ)
    {T : ℝ} (hT : 0 < T)
    (hconn : ∀ t ∈ Ioc 0 T, G.connection t = LeviCivita (I := I) (G.metric t))
    (hscalar : ∀ t ∈ Ioc 0 T, ∀ x, -3 ≤ t * R t x)
    (O : M)
    (χ : ℝ → M → ℝ) {K : Set M} (hK : IsCompact K)
    (hχcont : ContinuousOn (fun p : ℝ × M => χ p.1 p.2) (Icc 0 T ×ˢ K))
    (hχrange : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ χ t x ∧ χ t x ≤ 1)
    (hχsupport : ∀ t ∈ Icc 0 T, ∀ x, x ∉ K → χ t x = 0)
    (hχone : χ T O = 1)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (herror : T * (δ + 2 * ε) < 1)
    (hcutoff : ∀ t ∈ Ioc 0 T, ∀ x, 0 < χ t x → ∃ φ : ℝ → M → ℝ,
      (∀ᶠ p in 𝓝[Icc 0 t ×ˢ (Set.univ : Set M)] (t, x), φ p.1 p.2 ≤ χ p.1 p.2) ∧
      φ t x = χ t x ∧
      DifferentiableWithinAt ℝ (fun s => φ s x) (Icc 0 t) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y) ∧
      MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (φ t) y) x ∧
      parabolicOperatorWithDrift (I := I) G t (fun _ _ => 0) φ t x ≤ δ ∧
      (G.metric t).inner x (gradientAt (I := I) G t (φ t) x)
        (gradientAt (I := I) G t (φ t) x) ≤ ε * φ t x)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞] (hcov : ∀ t, (cov t).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    (hPDE : ∀ t ∈ Ioc 0 T, ∀ x,
      letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
      HasDerivWithinAt (fun s => A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t) (fun y => A t y) x +
          (curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap)
        (Icc 0 t) t)
    (hA : ∀ t ∈ Icc 0 T, ∀ x, (A t x).toLinearMap.IsSymmetric)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      (⟨p.2, A p.1 p.2⟩ : TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x)))
      (Icc 0 T ×ˢ (univ : Set M)))
    (hdim : ∀ x, Module.finrank ℝ (V x) = 3)
    (htrace : ∀ t ∈ Icc 0 T, ∀ x,
      LinearMap.trace ℝ (V x) (A t x).toLinearMap = R t x)
    (hneg : (⨅ v : {v : V O // v ≠ 0}, (A T O).rayleighQuotient v) < 0) :
    (-(⨅ v : {v : V O // v ≠ 0}, (A T O).rayleighQuotient v)) *
      (Real.log (T * (-(⨅ v : {v : V O // v ≠ 0}, (A T O).rayleighQuotient v))) - 3) ≤
      R T O := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let : IsContinuousRiemannianBundle F V := by
    obtain ⟨g, hg, hinner⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := ∞) (F := F) (E := V)
    exact ⟨g, hg.continuous, hinner⟩
  have htraceK : ContinuousOn (fun p : ℝ × M =>
      LinearMap.trace ℝ (V p.2) (A p.1 p.2).toLinearMap) (Icc 0 T ×ˢ K) :=
    hAcont.trace_bundle.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ K))
  have hQK : ContinuousOn (fun p : ℝ × M =>
      max (-(⨅ w : {w : V p.2 // w ≠ 0}, (A p.1 p.2).rayleighQuotient w)) 0)
      (Icc 0 T ×ˢ K) :=
    (hAcont.iInf_rayleighQuotient_bundle.neg.sup (continuousOn_const (c := (0 : ℝ)))).mono
      (Set.prod_mono Set.Subset.rfl (Set.subset_univ K))
  have hscalarTrace : ∀ t ∈ Ioc 0 T, ∀ x,
      -3 ≤ t * LinearMap.trace ℝ (V x) (A t x).toLinearMap := by
    intro t ht x
    rw [htrace t ⟨ht.1.le, ht.2⟩ x]
    exact hscalar t ht x
  have h := hamilton_ivey_inequality_of_compactly_supported_cutoff
    (I := I) (M := M) (F := F) (V := V) G cov hcov A
    (fun _ _ => 0) hconn hdim
    (fun t ht x => by
      simpa only [map_zero, zero_apply, add_zero] using hPDE t ht x)
    hA χ hK hχcont htraceK hQK hχrange hχsupport hscalarTrace hδ hε herror hcutoff
    ⟨hT, le_rfl⟩ O hχone hneg
  exact h.trans_eq (htrace T ⟨hT.le, le_rfl⟩ O)

end DifferentialGeometry.Analysis.Parabolic
