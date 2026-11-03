module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Compactness
public import DifferentialGeometry.Analysis.Calculus.Derivative.UniformLimit

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff _root_.Topology BigOperators

open DifferentialGeometry.Tensor0SBundle
open Filter _root_.Topology Asymptotics

theorem hasDerivWithinAt_lim
    {s : Set Real} (hs : Convex Real s) {t : Real} (ht : t ∈ s)
    (f f' : Nat → Real → Real) (g h : Real → Real)
    (hderiv : ∀ k : Nat, ∀ u ∈ s, HasDerivWithinAt (f k) (f' k u) s u)
    (hfg : ∀ u ∈ s, Filter.Tendsto (fun k => f k u) Filter.atTop (nhds (g u)))
    (huniform : ∀ ε : Real, 0 < ε → ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k →
      ∀ u ∈ s, |f' k u - h u| < ε) :
    HasDerivWithinAt g (h t) s t := by
  refine DifferentialGeometry.Analysis.hasDerivWithinAt_of_tendsto_of_tendstoUniformlyOn_deriv
    hs ht (f := f) (f' := f') (g := g) (h := h) ⟨0, fun k _ => hderiv k⟩ hfg ?_
  intro ε hε
  obtain ⟨k0, hk0⟩ := huniform ε hε
  exact ⟨k0, fun k hk u hu => by simpa only [Real.norm_eq_abs] using hk0 k hk u hu⟩

theorem hasDeriv_lim_tail
    {s : Set Real} (hs : Convex Real s) {t : Real} (ht : t ∈ s)
    (f f' : Nat → Real → Real) (g h : Real → Real)
    (hderiv : ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k →
      ∀ u ∈ s, HasDerivWithinAt (f k) (f' k u) s u)
    (hfg : ∀ u ∈ s, Filter.Tendsto (fun k => f k u) Filter.atTop (nhds (g u)))
    (huniform : ∀ ε : Real, 0 < ε → ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k →
      ∀ u ∈ s, |f' k u - h u| < ε) :
    HasDerivWithinAt g (h t) s t := by
  refine DifferentialGeometry.Analysis.hasDerivWithinAt_of_tendsto_of_tendstoUniformlyOn_deriv
    hs ht (f := f) (f' := f') (g := g) (h := h) hderiv hfg ?_
  intro ε hε
  obtain ⟨k0, hk0⟩ := huniform ε hε
  exact ⟨k0, fun k hk u hu => by simpa only [Real.norm_eq_abs] using hk0 k hk u hu⟩

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem metricInner_tendsto
    [Module.Finite ℝ E]
    (gk : Nat → SmoothRiemannianMetric I M)
    (gLim gRef : SmoothRiemannianMetric I M) (x : M)
    (hconv : ∀ ε : Real, 0 < ε → ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k →
      metricDerivNorm (I := I) 0 (gk k) gLim gRef x < ε)
    (v w : TangentSpace I x) :
    Filter.Tendsto (fun k => (gk k).inner x v w) Filter.atTop
      (nhds (gLim.inner x v w)) := by
  have hmd0 : Filter.Tendsto
      (fun k => metricDerivNorm (I := I) 0 (gk k) gLim gRef x)
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k0, hk0⟩ := hconv ε hε
    refine ⟨k0, fun k hk => ?_⟩
    have hnn : (0 : Real) ≤ metricDerivNorm (I := I) 0 (gk k) gLim gRef x :=
      Real.sqrt_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hk0 k hk
  have hbound : ∀ k : Nat,
      dist ((gk k).inner x v w) (gLim.inner x v w)
        ≤ (Module.finrank Real (TangentSpace I x) : Real)
            * metricDerivNorm (I := I) 0 (gk k) gLim gRef x
            * (gRef.inner x (v + w) (v + w) + gRef.inner x v v
                + gRef.inner x w w) := by
    intro k
    rw [Real.dist_eq]
    exact metricInnerApply_diff_le (I := I) (gk k) gLim gRef x v w
  have hb : Filter.Tendsto (fun k =>
      (Module.finrank Real (TangentSpace I x) : Real)
        * metricDerivNorm (I := I) 0 (gk k) gLim gRef x
        * (gRef.inner x (v + w) (v + w) + gRef.inner x v v
            + gRef.inner x w w)) Filter.atTop (nhds 0) := by
    have hb0 := (hmd0.const_mul
      ((Module.finrank Real (TangentSpace I x) : Real))).mul_const
      (gRef.inner x (v + w) (v + w) + gRef.inner x v v + gRef.inner x w w)
    simpa using hb0
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun k => dist_nonneg) hbound hb

omit [CompleteSpace E] [SigmaCompactSpace M] [IsManifold I 1 M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
theorem metric_limit_pde_of_metric_sequence
    (gSeq : Nat → Real → SmoothRiemannianMetric I M)
    (β ψ : Real)
    (gInf : Real → SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x)
    (hderiv : ∃ kd : Nat, ∀ k : Nat, kd ≤ k → ∀ u ∈ Set.Icc β ψ,
      HasDerivWithinAt (fun s : Real => (gSeq k s).inner x v w)
        (-2 * ricciTensor (I := I) (gSeq k u) x v w) (Set.Icc β ψ) u)
    (hinner : ∀ u ∈ Set.Icc β ψ,
      Filter.Tendsto (fun k => (gSeq k u).inner x v w)
        Filter.atTop (nhds ((gInf u).inner x v w)))
    (hRicConvergence : ∀ ε : Real, 0 < ε → ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k →
      ∀ u ∈ Set.Icc β ψ,
        |ricciTensor (I := I) (gSeq k u) x v w
          - ricciTensor (I := I) (gInf u) x v w| < ε)
    {t : Real} (ht : t ∈ Set.Icc β ψ) :
    HasDerivWithinAt (fun s : Real => (gInf s).inner x v w)
      (-2 * ricciTensor (I := I) (gInf t) x v w) (Set.Icc β ψ) t := by
  refine DifferentialGeometry.Analysis.hasDerivWithinAt_of_tendsto_of_tendstoUniformlyOn_deriv
    (convex_Icc β ψ) ht
    (f := fun k s => (gSeq k s).inner x v w)
    (f' := fun k u => -2 * ricciTensor (I := I) (gSeq k u) x v w)
    (g := fun s => (gInf s).inner x v w)
    (h := fun u => -2 * ricciTensor (I := I) (gInf u) x v w)
    hderiv hinner ?_
  intro ε hε
  obtain ⟨k0, hk0⟩ := hRicConvergence (ε / 2) (by positivity)
  refine ⟨k0, fun k hk u hu => ?_⟩
  have h1 := hk0 k hk u hu
  rw [Real.norm_eq_abs]
  have hfactor : -2 * ricciTensor (I := I) (gSeq k u) x v w
      - -2 * ricciTensor (I := I) (gInf u) x v w
      = -2 * (ricciTensor (I := I) (gSeq k u) x v w
          - ricciTensor (I := I) (gInf u) x v w) := by ring
  rw [hfactor, abs_mul, show |(-2 : Real)| = 2 by norm_num]
  linarith

omit [Module.Finite ℝ E] [IsManifold I 2 M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem metric_limit_pde
    [Module.Finite ℝ E]
    {D : Nat → RealTimeInterval}
    (S : (k : Nat) → SolutionOn (I := I) (M := M) (D k))
    (hS : ∀ k, IsSolutionOn (I := I) (S k))
    (β ψ : Real)
    (hreg : ∀ k, Set.Icc β ψ ⊆ (D k).regular)
    (gInf : Real → SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x)
    (hinner : ∀ u ∈ Set.Icc β ψ,
      Filter.Tendsto (fun k => ((S k).family.metric u).inner x v w)
        Filter.atTop (nhds ((gInf u).inner x v w)))
    (hRicConvergence : ∀ ε : Real, 0 < ε → ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k →
      ∀ u ∈ Set.Icc β ψ,
        |ricciTensor (I := I) ((S k).family.metric u) x v w
          - ricciTensor (I := I) (gInf u) x v w| < ε)
    {t : Real} (ht : t ∈ Set.Icc β ψ) :
    HasDerivWithinAt (fun s : Real => (gInf s).inner x v w)
      (-2 * ricciTensor (I := I) (gInf t) x v w) (Set.Icc β ψ) t := by
  have hkder : ∀ k : Nat, ∀ u ∈ Set.Icc β ψ,
      HasDerivWithinAt (fun s : Real => ((S k).family.metric s).inner x v w)
        (-2 * ricciTensor (I := I) ((S k).family.metric u) x v w)
        (Set.Icc β ψ) u := by
    intro k u hu
    have h0 := metric_derivWithin_eq_neg_two_ricci (I := I) (S k) (hS k)
      ⟨u, hreg k hu⟩ x v w
    have h0' : HasDerivWithinAt
        (fun s : Real => ((S k).family.metric s).inner x v w)
        ((-2 : Real) * (S k).ricciAt u x (vec2 v w)) (D k).carrier u := h0
    have hval : (S k).ricciAt u x (vec2 v w)
        = ricciTensor (I := I) ((S k).family.metric u) x v w :=
      metricRicciAt_apply_eq_ricciTensor (I := I) ((S k).family.metric u) x v w
    rw [hval] at h0'
    exact h0'.mono (fun r hr => (D k).regular_subset (hreg k hr))
  refine metric_limit_pde_of_metric_sequence (fun k s => (S k).family.metric s) β ψ gInf x v w
    ?_ hinner hRicConvergence ht
  exact ⟨0, fun k _ => hkder k⟩

omit [Module.Finite ℝ E] in
omit [IsManifold I 2 M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem metric_limit_pde_on
    [Module.Finite ℝ E]
    [NeZero (Module.finrank Real E)]
    {D : Nat → RealTimeInterval}
    (S : (k : Nat) → SolutionOn (I := I) (M := M) (D k))
    (hS : ∀ k, IsSolutionOn (I := I) (S k))
    (β ψ : Real)
    (hreg : ∀ k, Set.Icc β ψ ⊆ (D k).regular)
    (gInf : Real → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) (K : Set M)
    (hconv : ∀ p : Nat, ∀ ε : Real, 0 < ε → ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k →
      ∀ u ∈ Set.Icc β ψ, ∀ a : Nat, a ≤ p → ∀ z ∈ K,
        metricDerivNorm (I := I) a ((S k).family.metric u) (gInf u) gRef z < ε)
    (x : M) (hx : x ∈ K) (v w : TangentSpace I x)
    (hRicConvergence : ∀ ε : Real, 0 < ε → ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k →
      ∀ u ∈ Set.Icc β ψ,
        |ricciTensor (I := I) ((S k).family.metric u) x v w
          - ricciTensor (I := I) (gInf u) x v w| < ε)
    {t : Real} (ht : t ∈ Set.Icc β ψ) :
    HasDerivWithinAt (fun s : Real => (gInf s).inner x v w)
      (-2 * ricciTensor (I := I) (gInf t) x v w) (Set.Icc β ψ) t := by
  let _ := (inferInstance : (NeZero (Module.finrank ℝ E)))
  refine metric_limit_pde S hS β ψ hreg gInf x v w ?_ hRicConvergence ht
  intro u hu
  refine metricInner_tendsto (fun k => (S k).family.metric u) (gInf u) gRef x
    ?_ v w
  intro ε hε
  obtain ⟨k0, hk0⟩ := hconv 0 ε hε
  exact ⟨k0, fun k hk => hk0 k hk u hu 0 le_rfl x hx⟩

end CheegerGromovCompactness
end DifferentialGeometry
