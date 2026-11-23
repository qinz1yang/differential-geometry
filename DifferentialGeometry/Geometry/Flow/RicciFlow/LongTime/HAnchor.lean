module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeamImage
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitInterface
public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricError
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RiemannianEDistIsometry
public import DifferentialGeometry.Geometry.Metric.Pullback.EmbeddingPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExteriorDiskFlow
public import DifferentialGeometry.Analysis.Asymptotics.DiagonalAccuracy
public import DifferentialGeometry.Analysis.Calculus.Limits.DiagonalAccuracy
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime
open TopologicalSpace Filter
open scoped Manifold ContDiff ENNReal Topology

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

section AnchorCore

theorem good_transport (H H' : FiniteVolumeHyperbolicModel.{u})
    (e : H.Carrier ≃ H'.Carrier) (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (he' : ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm)
    (hiso : ∀ p, localPullInner H'.metric e p = H.metric.inner p)
    {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (gN : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (hc : 0 < c)
    (ψ : H'.Carrier → N) (U : Opens H'.Carrier) (z : H'.Carrier) (r δ : ℝ) (K : ℕ)
    (hU : riemannianBallOf H'.metric z r ⊆ U) (hψ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ U)
    (hemb : IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => ψ x))
    (herr : ∀ k : ℕ, k ≤ K → ∀ p ∈ riemannianBallOf H'.metric z r,
      Geometry.Hyperbolic.ckErr H' gN c ψ k p < δ) :
    ∃ U' : Opens H.Carrier, riemannianBallOf H.metric (e.symm z) r ⊆ U' ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => ψ (e x)) U' ∧
      IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U' => ψ (e x)) ∧
      ∀ k : ℕ, k ≤ K → ∀ p ∈ riemannianBallOf H.metric (e.symm z) r,
        Geometry.Hyperbolic.ckErr H gN c (fun x => ψ (e x)) k p < δ := by
  let U' : Opens H.Carrier := ⟨e ⁻¹' U, U.isOpen.preimage he.continuous⟩
  have hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) ψ y) :=
    Geometry.Metric.Pullback.injective_mfderiv_of_isSmoothEmbedding ψ U hψ hemb
  have hball : ∀ p ∈ riemannianBallOf H.metric (e.symm z) r,
      e p ∈ riemannianBallOf H'.metric z r := by
    intro p hp
    have h := riemannianEDistOf_isometry H H' e he he' hiso (e.symm z) p
    rw [e.apply_symm_apply] at h
    change riemannianEDistOf H'.metric z (e p) < ENNReal.ofReal r
    rw [h]
    exact hp
  refine ⟨U', fun p hp => hU (hball p hp), ?_, ?_, fun k hk p hp => ?_⟩
  · exact hψ.comp he.contMDiffOn (fun x hx => hx)
  · let Φ := (isoDiffeo e he he').toPartialDiffeomorph
    have hUΦ : (U' : Set H.Carrier) ⊆ Φ.source := fun x _ => mem_univ x
    have hW : (⟨(Φ : H.Carrier → H'.Carrier) '' (U' : Set H.Carrier),
        image_opens_isOpen Φ hUΦ⟩ : Opens H'.Carrier) = U := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨e.symm y, by simpa [U'] using hy, e.apply_symm_apply y⟩
    have hemb' : IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
        (fun x : (⟨(Φ : H.Carrier → H'.Carrier) '' (U' : Set H.Carrier),
          image_opens_isOpen Φ hUΦ⟩ : Opens H'.Carrier) => ψ x) := by
      rw [hW]; exact hemb
    exact hemb'.comp_diffeomorph (PartialDiffeomorph.toOpensDiffeo Φ hUΦ)
  · have hep : e p ∈ U := hU (hball p hp)
    change Geometry.Hyperbolic.ckErr H gN c (fun q => ψ (e q)) k p < δ
    rw [ckErr_comp_isometry_source H H' e he he' hiso gN U ψ hψ hinj c hc k p hep]
    exact herr k hk (e p) (hball p hp)

theorem core_anchor (H H₀ : FiniteVolumeHyperbolicModel.{u})
    (e : H.Carrier ≃ H₀.Carrier) (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (he' : ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm)
    (hiso : ∀ p, localPullInner H₀.metric e p = H.metric.inner p)
    {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (gN : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (hc : 0 < c)
    (m : H₀.Carrier → N) (α β ρ : ℝ) (hα : 0 < α) (hρ : 0 ≤ ρ) (hαβ : α ≤ β)
    (hrad : ρ + 4 * β⁻¹ ≤ 2 * α⁻¹)
    (hgood : ∃ U : Opens H₀.Carrier,
      riemannianBallOf H₀.metric H₀.basepoint (2 * α⁻¹) ⊆ U ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ m U ∧
      IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => m x) ∧
      ∀ k : ℕ, k ≤ ⌈α⁻¹⌉₊ → ∀ p ∈ riemannianBallOf H₀.metric H₀.basepoint (2 * α⁻¹),
        Geometry.Hyperbolic.ckErr H₀ gN c m k p < α)
    (z : H₀.Carrier) (hz : z ∈ riemannianBallOf H₀.metric H₀.basepoint ρ) :
    ∃ (φ : H.Carrier → N) (U' : Opens H.Carrier) (y₀ : H.Carrier),
      riemannianBallOf H.metric y₀ (4 * β⁻¹) ⊆ U' ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U' ∧
      IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U' => φ x) ∧
      (∀ k : ℕ, k ≤ ⌈β⁻¹⌉₊ → ∀ p ∈ riemannianBallOf H.metric y₀ (4 * β⁻¹),
        Geometry.Hyperbolic.ckErr H gN c φ k p < β) ∧
      φ y₀ = m z := by
  obtain ⟨U, hU, hm, hemb, herr⟩ := hgood
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hsub : riemannianBallOf H₀.metric z (4 * β⁻¹) ⊆
      riemannianBallOf H₀.metric H₀.basepoint (2 * α⁻¹) := by
    intro p hp
    change riemannianEDistOf H₀.metric H₀.basepoint p < ENNReal.ofReal (2 * α⁻¹)
    calc riemannianEDistOf H₀.metric H₀.basepoint p
        ≤ riemannianEDistOf H₀.metric H₀.basepoint z + riemannianEDistOf H₀.metric z p :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal ρ + ENNReal.ofReal (4 * β⁻¹) := ENNReal.add_lt_add hz hp
      _ = ENNReal.ofReal (ρ + 4 * β⁻¹) := (ENNReal.ofReal_add hρ (by positivity)).symm
      _ ≤ ENNReal.ofReal (2 * α⁻¹) := ENNReal.ofReal_le_ofReal hrad
  have hK : ⌈β⁻¹⌉₊ ≤ ⌈α⁻¹⌉₊ := Nat.ceil_mono (inv_anti₀ hα hαβ)
  obtain ⟨U', hU', hφ, hemb', herr'⟩ := good_transport H H₀ e he he' hiso gN c hc m U z
    (4 * β⁻¹) β ⌈β⁻¹⌉₊ (hsub.trans hU) hm hemb
    (fun k hk p hp => (herr k (hk.trans hK) p (hsub hp)).trans_le hαβ)
  exact ⟨fun x => m (e x), U', e.symm z, hU', hφ, hemb', herr', by simp⟩

theorem anchor_of_levels {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (H : FiniteVolumeHyperbolicModel.{u})
    (ε₁ R₁ : ℝ) (k₁ : ℕ) (hε₁ : 0 < ε₁) (hR₁ : 0 < R₁)
    (hlev : ∀ n : ℕ, ∃ T : ℝ, ∀ t₂ : ℝ, T ≤ t₂ →
      ∀ (q : H.Carrier → (postStage F.observation t₂).Carrier) (R'' : ℝ), R₁ ≤ R'' →
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
      Set.InjOn q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
      (∀ k'' : ℕ, k'' ≤ k₁ → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R''),
        Geometry.Hyperbolic.ckErr H (postMetric F.observation t₂) t₂⁻¹ q k'' p < ε₁) →
      ∃ (φ : H.Carrier → (postStage F.observation t₂).Carrier)
        (U' : TopologicalSpace.Opens H.Carrier) (y₀ : H.Carrier),
        riemannianBallOf H.metric y₀ (4 * (1 / ((n : ℝ) + 1))⁻¹) ⊆ U' ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U' ∧
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U' => φ x) ∧
        (∀ k : ℕ, k ≤ ⌈(1 / ((n : ℝ) + 1))⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf H.metric y₀ (4 * (1 / ((n : ℝ) + 1))⁻¹),
          Geometry.Hyperbolic.ckErr H (postMetric F.observation t₂) t₂⁻¹ φ k p < 1 / ((n : ℝ) + 1)) ∧
        φ y₀ = q H.basepoint) :
  ∃ βw : ℝ → ℝ, (∀ t, 0 < βw t) ∧ Filter.Tendsto βw Filter.atTop (nhds 0) ∧
    ∃ (ε₁ R₁ : ℝ) (k₁ : ℕ), 0 < ε₁ ∧ 0 < R₁ ∧ ∃ T₁ : ℝ, ∀ t₂ : ℝ, T₁ ≤ t₂ →
      ∀ (q : H.Carrier → (postStage F.observation t₂).Carrier) (R'' : ℝ), R₁ ≤ R'' →
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
      Set.InjOn q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
      (∀ k'' : ℕ, k'' ≤ k₁ → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R''),
        Geometry.Hyperbolic.ckErr H (postMetric F.observation t₂) t₂⁻¹ q k'' p < ε₁) →
      ∃ (φ : H.Carrier → (postStage F.observation t₂).Carrier)
        (U' : TopologicalSpace.Opens H.Carrier) (y₀ : H.Carrier),
        riemannianBallOf H.metric y₀ (4 * (βw t₂)⁻¹) ⊆ U' ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U' ∧
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U' => φ x) ∧
        (∀ k : ℕ, k ≤ ⌈(βw t₂)⁻¹⌉₊ → ∀ p ∈ riemannianBallOf H.metric y₀ (4 * (βw t₂)⁻¹),
          Geometry.Hyperbolic.ckErr H (postMetric F.observation t₂) t₂⁻¹ φ k p < βw t₂) ∧
        φ y₀ = q H.basepoint := by
  classical
  choose T hT using hlev
  let Tm : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (n + 1), |T i|
  have hTm : ∀ n, T n ≤ Tm n := fun n =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |T i|)
      (fun i _ => abs_nonneg _) (Finset.self_mem_range_succ n))
  obtain ⟨start, acc, hstart, haccpos, _haccanti, hacctend, haccpass⟩ :=
    DifferentialGeometry.Analysis.exists_antitone_tendsto_zero_le (fun w => Tm ⌊1 / w⌋₊)
  let m : ℝ → ℕ := fun t => ⌊1 / acc t⌋₊
  let βw : ℝ → ℝ := fun t => 1 / ((m t : ℝ) + 1)
  have hβpos : ∀ t, 0 < βw t := fun t => by
    change (0 : ℝ) < 1 / ((m t : ℝ) + 1)
    positivity
  have hβle : ∀ t, start ≤ t → βw t ≤ acc t := by
    intro t ht
    have ha := haccpos t ht
    have hlt : 1 / acc t < (m t : ℝ) + 1 := Nat.lt_floor_add_one _
    change 1 / ((m t : ℝ) + 1) ≤ acc t
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ ha] at hlt
    linarith
  have hβtend : Filter.Tendsto βw Filter.atTop (nhds 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨T', hT'⟩ := Metric.tendsto_atTop.1 hacctend ε hε
    refine ⟨max T' start, fun t ht => ?_⟩
    have hst : start ≤ t := (le_max_right _ _).trans ht
    have hle : βw t ≤ acc t := hβle t hst
    have hlt : acc t < ε := by
      have hsmall := hT' t ((le_max_left _ _).trans ht)
      rwa [Real.dist_eq, sub_zero, abs_of_pos (haccpos t hst)] at hsmall
    rw [Real.dist_eq, sub_zero, abs_of_pos (hβpos t)]
    exact lt_of_le_of_lt hle hlt
  refine ⟨βw, hβpos, hβtend, ε₁, R₁, k₁, hε₁, hR₁, start,
    fun t₂ ht₂ q R'' hR hq hinj herr => ?_⟩
  simpa only [βw] using hT (m t₂) t₂ ((hTm _).trans (haccpass t₂ ht₂)) q R'' hR hq hinj herr

theorem old_case_levels {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (H : FiniteVolumeHyperbolicModel.{u})
    (old : ℕ) (Hold : Fin old → FiniteVolumeHyperbolicModel.{u}) (sold : Fin old → ℝ)
    (mold : ∀ i (t : ℝ), sold i ≤ t → (Hold i).Carrier → (postStage F.observation t).Carrier)
    (α : Fin old → ℝ → ℝ) (hαpos : ∀ i t, 0 < α i t)
    (hα0 : ∀ i, Filter.Tendsto (α i) Filter.atTop (nhds 0))
    (hgood : ∀ i t (hi : sold i ≤ t), ∃ U : TopologicalSpace.Opens (Hold i).Carrier,
      riemannianBallOf (Hold i).metric (Hold i).basepoint (2 * (α i t)⁻¹) ⊆ U ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mold i t hi) U ∧
      IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => mold i t hi x) ∧
      ∀ k : ℕ, k ≤ ⌈(α i t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf (Hold i).metric (Hold i).basepoint (2 * (α i t)⁻¹),
        Geometry.Hyperbolic.ckErr (Hold i) (postMetric F.observation t) t⁻¹ (mold i t hi) k p < α i t)
    (hrig : ∃ (ε R : ℝ) (k : ℕ), 0 < ε ∧ 0 < R ∧ ∃ T : ℝ,
      ∀ (i : Fin old) (t : ℝ) (hi : sold i ≤ t), T ≤ t →
      ∀ (q : H.Carrier → (postStage F.observation t).Carrier) (R'' : ℝ), R ≤ R'' →
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
      Set.InjOn q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
      (∀ k'' : ℕ, k'' ≤ k → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R''),
        Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ q k'' p < ε) →
      ∀ z ∈ riemannianBallOf (Hold i).metric (Hold i).basepoint ((α i t)⁻¹ / 2),
        mold i t hi z = q H.basepoint →
      ∃ e : H.Carrier ≃ (Hold i).Carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
        ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm ∧
        ∀ p, localPullInner (Hold i).metric e p = H.metric.inner p) :
    ∃ (ε R : ℝ) (k : ℕ), 0 < ε ∧ 0 < R ∧ ∀ n : ℕ, ∃ T : ℝ, 1 ≤ T ∧ ∀ t₂ : ℝ, T ≤ t₂ →
      ∀ (q : H.Carrier → (postStage F.observation t₂).Carrier) (R'' : ℝ), R ≤ R'' →
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
      Set.InjOn q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
      (∀ k'' : ℕ, k'' ≤ k → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R''),
        Geometry.Hyperbolic.ckErr H (postMetric F.observation t₂) t₂⁻¹ q k'' p < ε) →
      ∀ (i : Fin old) (hi : sold i ≤ t₂),
      ∀ z ∈ riemannianBallOf (Hold i).metric (Hold i).basepoint ((α i t₂)⁻¹ / 2),
        mold i t₂ hi z = q H.basepoint →
      ∃ (φ : H.Carrier → (postStage F.observation t₂).Carrier)
        (U' : TopologicalSpace.Opens H.Carrier) (y₀ : H.Carrier),
        riemannianBallOf H.metric y₀ (4 * (1 / ((n : ℝ) + 1))⁻¹) ⊆ U' ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U' ∧
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U' => φ x) ∧
        (∀ k : ℕ, k ≤ ⌈(1 / ((n : ℝ) + 1))⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf H.metric y₀ (4 * (1 / ((n : ℝ) + 1))⁻¹),
          Geometry.Hyperbolic.ckErr H (postMetric F.observation t₂) t₂⁻¹ φ k p < 1 / ((n : ℝ) + 1)) ∧
        φ y₀ = q H.basepoint := by
  obtain ⟨ε, R, k, hε, hR, T, hT⟩ := hrig
  refine ⟨ε, R, k, hε, hR, fun n => ?_⟩
  have hβ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hev : ∀ᶠ t in atTop, ∀ i, α i t < 3 / 8 * (1 / ((n : ℝ) + 1)) := by
    rw [Filter.eventually_all]
    intro i
    exact (hα0 i).eventually (gt_mem_nhds (by positivity))
  obtain ⟨T', hT'⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max (max T T') 1, le_max_right _ _,
    fun t₂ ht₂ q R'' hR'' hq hinj herr i hi z hz hzq => ?_⟩
  have ht₂T : T ≤ t₂ := (le_max_left _ _).trans ((le_max_left _ _).trans ht₂)
  have ht₂T' : T' ≤ t₂ := (le_max_right _ _).trans ((le_max_left _ _).trans ht₂)
  have ht₂pos : 0 < t₂ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ht₂)
  obtain ⟨e, he, he', hiso⟩ := hT i t₂ hi ht₂T q R'' hR'' hq hinj herr z hz hzq
  have hαi := hT' t₂ ht₂T' i
  have hαp := hαpos i t₂
  have hrad : (α i t₂)⁻¹ / 2 + 4 * (1 / ((n : ℝ) + 1))⁻¹ ≤ 2 * (α i t₂)⁻¹ := by
    have key : 4 * (1 / ((n : ℝ) + 1))⁻¹ ≤ 3 / 2 * (α i t₂)⁻¹ := by
      rw [show 4 * (1 / ((n : ℝ) + 1))⁻¹ = 4 / (1 / ((n : ℝ) + 1)) by ring,
        show 3 / 2 * (α i t₂)⁻¹ = (3 / 2) / α i t₂ by ring, div_le_div_iff₀ hβ hαp]
      linarith
    linarith
  obtain ⟨φ, U', y₀, h1, h2, h3, h4, h5⟩ := core_anchor H (Hold i) e he he' hiso
    (postMetric F.observation t₂) t₂⁻¹ (inv_pos.2 ht₂pos) (mold i t₂ hi) (α i t₂)
    (1 / ((n : ℝ) + 1)) ((α i t₂)⁻¹ / 2) hαp (by positivity) (by linarith) hrad
    (hgood i t₂ hi) z hz
  exact ⟨φ, U', y₀, h1, h2, h3, h4, h5.trans hzq⟩

end AnchorCore

theorem hanchor {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (H : FiniteVolumeHyperbolicModel.{u}) (wstar : ℝ)
    (old : ℕ) (Hold : Fin old → FiniteVolumeHyperbolicModel.{u}) (sold : Fin old → ℝ)
    (mold : ∀ i (t : ℝ), sold i ≤ t → (Hold i).Carrier → (postStage F.observation t).Carrier)
    (hHG03 : ∀ H : FiniteVolumeHyperbolicModel.{u}, Nonempty (HyperbolicTruncation H))
    (hHG06 : ∀ (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier) (η : ℝ), 0 < η →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ n : ℕ, ξ = 1 / ((n : ℝ) + 1) ∧ η⁻¹ < ξ⁻¹ ∧
        ∀ (H' : FiniteVolumeHyperbolicModel.{u}) (Tr : HyperbolicTruncation H)
          (Tr' : HyperbolicTruncation H'), Tr.count ≤ Tr'.count →
        ∀ (U : TopologicalSpace.Opens H.Carrier) (f : H.Carrier → H'.Carrier),
          riemannianClosedBallOf H.metric o ξ⁻¹ ⊆ U →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
          IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
          (∀ k : ℕ, k ≤ n + 1 → ∀ p ∈ riemannianClosedBallOf H.metric o ξ⁻¹,
            Geometry.Hyperbolic.ckErr H H'.metric 1 f k p < ξ / 3) →
          ∃ e : H.Carrier ≃ H'.Carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
            ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm ∧
            (∀ p, localPullInner H'.metric e p = H.metric.inner p) ∧
            ∀ p ∈ riemannianClosedBallOf H.metric o η⁻¹,
              riemannianEDistOf H'.metric (e p) (f p) < ENNReal.ofReal η)
    (hMIN : ∀ (H' : FiniteVolumeHyperbolicModel.{u}) (S' : LatePointSequence F),
      IsWThickSequence S' wstar → PointedSmoothConverges S' H' →
      (∀ (i : Fin old) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : sold i ≤ (S'.slices j).time,
        S'.point j ∉ sliceCast (S'.slices j) ''
          (mold i _ hj '' riemannianBallOf (Hold i).metric (Hold i).basepoint R)) →
      ∀ Tr' : HyperbolicTruncation H', ∃ Tr : HyperbolicTruncation H, Tr.count ≤ Tr'.count)
    (hold : ∃ α : Fin old → ℝ → ℝ, (∀ i t, 0 < α i t) ∧
      (∀ i, Filter.Tendsto (α i) Filter.atTop (nhds 0)) ∧
      (∀ i t (hi : sold i ≤ t), ∃ U : TopologicalSpace.Opens (Hold i).Carrier,
        riemannianBallOf (Hold i).metric (Hold i).basepoint (2 * (α i t)⁻¹) ⊆ U ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mold i t hi) U ∧
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => mold i t hi x) ∧
        ∀ k : ℕ, k ≤ ⌈(α i t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf (Hold i).metric (Hold i).basepoint (2 * (α i t)⁻¹),
          Geometry.Hyperbolic.ckErr (Hold i) (postMetric F.observation t) t⁻¹ (mold i t hi) k p < α i t) ∧
      ∃ (ε R : ℝ) (k : ℕ), 0 < ε ∧ 0 < R ∧ ∃ T : ℝ,
        ∀ (i : Fin old) (t : ℝ) (hi : sold i ≤ t), T ≤ t →
        ∀ (q : H.Carrier → (postStage F.observation t).Carrier) (R'' : ℝ), R ≤ R'' →
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
        Set.InjOn q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
        (∀ k'' : ℕ, k'' ≤ k → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R''),
          Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ q k'' p < ε) →
        ∀ z ∈ riemannianBallOf (Hold i).metric (Hold i).basepoint ((α i t)⁻¹ / 2),
          mold i t hi z = q H.basepoint →
        ∃ e : H.Carrier ≃ (Hold i).Carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
          ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm ∧
          ∀ p, localPullInner (Hold i).metric e p = H.metric.inner p)
    (exists_thick_limit_with_ck_close_embedding : ∀ (ξ : ℝ) (n' : ℕ), 0 < ξ → ∃ (ε R : ℝ) (k : ℕ), 0 < ε ∧ 0 < R ∧
      ∀ (t : ℕ → ℝ), Filter.Tendsto t Filter.atTop Filter.atTop →
      ∀ (q : (m : ℕ) → H.Carrier → (postStage F.observation (t m)).Carrier),
      (∀ m, ∃ R'' : ℝ, R ≤ R'' ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ (q m) (riemannianBallOf H.metric H.basepoint (4 * R'')) ∧
        Set.InjOn (q m) (riemannianBallOf H.metric H.basepoint (4 * R'')) ∧
        ∀ k'' : ℕ, k'' ≤ k → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R''),
          Geometry.Hyperbolic.ckErr H (postMetric F.observation (t m)) (t m)⁻¹ (q m) k'' p < ε) →
      (∀ (i : Fin old) (ρ : ℝ), ∃ M : ℕ, ∀ m, M ≤ m → ∀ hi : sold i ≤ t m,
        q m H.basepoint ∉ mold i (t m) hi '' riemannianBallOf (Hold i).metric (Hold i).basepoint ρ) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ (H' : FiniteVolumeHyperbolicModel.{u}) (S' : LatePointSequence F),
        IsWThickSequence S' wstar ∧ PointedSmoothConverges S' H' ∧
        (∀ (i : Fin old) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : sold i ≤ (S'.slices j).time,
          S'.point j ∉ sliceCast (S'.slices j) ''
            (mold i _ hj '' riemannianBallOf (Hold i).metric (Hold i).basepoint R)) ∧
        ∃ ψ : (m : ℕ) → H'.Carrier → (postStage F.observation (t (σ m))).Carrier,
          (∀ m, ψ m H'.basepoint = q (σ m) H.basepoint) ∧
          (∀ (δ r : ℝ) (m' : ℕ), 0 < δ → 0 < r → ∃ I : ℕ, ∀ m, I ≤ m →
            ∃ U : TopologicalSpace.Opens H'.Carrier,
              riemannianBallOf H'.metric H'.basepoint r ⊆ U ∧
              ContMDiffOn (𝓡 3) (𝓡 3) ∞ (ψ m) U ∧
              IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => ψ m x) ∧
              ∀ k : ℕ, k ≤ m' → ∀ p ∈ riemannianBallOf H'.metric H'.basepoint r,
                Geometry.Hyperbolic.ckErr H' (postMetric F.observation (t (σ m))) (t (σ m))⁻¹ (ψ m) k p < δ) ∧
          ∃ (U : TopologicalSpace.Opens H.Carrier) (f : H.Carrier → H'.Carrier),
            riemannianClosedBallOf H.metric H.basepoint ξ⁻¹ ⊆ U ∧
            ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U ∧
            IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) ∧
            ∀ k : ℕ, k ≤ n' + 1 → ∀ p ∈ riemannianClosedBallOf H.metric H.basepoint ξ⁻¹,
              Geometry.Hyperbolic.ckErr H H'.metric 1 f k p < ξ / 3) :
  ∃ βw : ℝ → ℝ, (∀ t, 0 < βw t) ∧ Filter.Tendsto βw Filter.atTop (nhds 0) ∧
    ∃ (ε₁ R₁ : ℝ) (k₁ : ℕ), 0 < ε₁ ∧ 0 < R₁ ∧ ∃ T₁ : ℝ, ∀ t₂ : ℝ, T₁ ≤ t₂ →
      ∀ (q : H.Carrier → (postStage F.observation t₂).Carrier) (R'' : ℝ), R₁ ≤ R'' →
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
      Set.InjOn q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
      (∀ k'' : ℕ, k'' ≤ k₁ → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R''),
        Geometry.Hyperbolic.ckErr H (postMetric F.observation t₂) t₂⁻¹ q k'' p < ε₁) →
      ∃ (φ : H.Carrier → (postStage F.observation t₂).Carrier)
        (U' : TopologicalSpace.Opens H.Carrier) (y₀ : H.Carrier),
        riemannianBallOf H.metric y₀ (4 * (βw t₂)⁻¹) ⊆ U' ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U' ∧
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U' => φ x) ∧
        (∀ k : ℕ, k ≤ ⌈(βw t₂)⁻¹⌉₊ → ∀ p ∈ riemannianBallOf H.metric y₀ (4 * (βw t₂)⁻¹),
          Geometry.Hyperbolic.ckErr H (postMetric F.observation t₂) t₂⁻¹ φ k p < βw t₂) ∧
        φ y₀ = q H.basepoint := by
  obtain ⟨α, hαpos, hα0, hgood, hrig⟩ := hold
  obtain ⟨εO, RO, kO, hεO, hRO, hOld⟩ :=
    old_case_levels F H old Hold sold mold α hαpos hα0 hgood hrig
  obtain ⟨ξ, hξ, n, -, -, hG⟩ := hHG06 H H.basepoint 1 one_pos
  obtain ⟨εN, RN, kN, hεN, -, hNew⟩ := exists_thick_limit_with_ck_close_embedding ξ n hξ
  refine anchor_of_levels F H (min εO εN) (max RO RN) (max kO kN) (lt_min hεO hεN)
    (lt_of_lt_of_le hRO (le_max_left _ _)) (fun n₀ => ?_)
  obtain ⟨TO, hTO1, hTO⟩ := hOld n₀
  by_contra hfail
  have hbad : ∀ m : ℕ, ∃ t₂ : ℝ, max TO (m : ℝ) ≤ t₂ ∧
      ∃ (q : H.Carrier → (postStage F.observation t₂).Carrier) (R'' : ℝ), max RO RN ≤ R'' ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ q (riemannianBallOf H.metric H.basepoint (4 * R'')) ∧
      Set.InjOn q (riemannianBallOf H.metric H.basepoint (4 * R'')) ∧
      (∀ k'' : ℕ, k'' ≤ max kO kN → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R''),
        Geometry.Hyperbolic.ckErr H (postMetric F.observation t₂) t₂⁻¹ q k'' p < min εO εN) ∧
      ¬ ∃ (φ : H.Carrier → (postStage F.observation t₂).Carrier)
        (U' : TopologicalSpace.Opens H.Carrier) (y₀ : H.Carrier),
        riemannianBallOf H.metric y₀ (4 * (1 / ((n₀ : ℝ) + 1))⁻¹) ⊆ U' ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U' ∧
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U' => φ x) ∧
        (∀ k : ℕ, k ≤ ⌈(1 / ((n₀ : ℝ) + 1))⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf H.metric y₀ (4 * (1 / ((n₀ : ℝ) + 1))⁻¹),
          Geometry.Hyperbolic.ckErr H (postMetric F.observation t₂) t₂⁻¹ φ k p < 1 / ((n₀ : ℝ) + 1)) ∧
        φ y₀ = q H.basepoint := by
    intro m
    by_contra hm
    apply hfail
    refine ⟨max TO (m : ℝ), fun t₂ ht₂ q R'' hR hq hinj herr => ?_⟩
    by_contra hq'
    exact hm ⟨t₂, ht₂, q, R'', hR, hq, hinj, herr, hq'⟩
  choose t ht q R hR hq hinj herr hno using hbad
  have hnotold : ∀ m (i : Fin old) (hi : sold i ≤ t m), q m H.basepoint ∉
      mold i (t m) hi '' riemannianBallOf (Hold i).metric (Hold i).basepoint ((α i (t m))⁻¹ / 2) := by
    rintro m i hi ⟨z, hz, hzq⟩
    exact hno m (hTO (t m) ((le_max_left _ _).trans (ht m)) (q m) (R m)
      ((le_max_left _ _).trans (hR m)) (hq m) (hinj m)
      (fun k'' hk p hp => (herr m k'' (hk.trans (le_max_left _ _)) p hp).trans_le
        (min_le_left _ _)) i hi z hz hzq)
  have htend : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun m => (le_max_right _ _).trans (ht m)) tendsto_natCast_atTop_atTop
  have hesc : ∀ (i : Fin old) (ρ : ℝ), ∃ M : ℕ, ∀ m, M ≤ m → ∀ hi : sold i ≤ t m,
      q m H.basepoint ∉ mold i (t m) hi '' riemannianBallOf (Hold i).metric (Hold i).basepoint ρ := by
    intro i ρ
    have hlim : Tendsto (fun m => α i (t m)) atTop (𝓝 0) := (hα0 i).comp htend
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
      (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * (|ρ| + 1)) by positivity)))
    refine ⟨M, fun m hm hi hmem => hnotold m i hi ?_⟩
    obtain ⟨z, hz, hzq⟩ := hmem
    refine ⟨z, riemannianBallOf_mono _ _ ?_ hz, hzq⟩
    have h2 : 2 * (|ρ| + 1) < (α i (t m))⁻¹ := by
      have := inv_strictAnti₀ (hαpos i (t m)) (hM m hm)
      rwa [one_div, inv_inv] at this
    have := le_abs_self ρ
    linarith
  obtain ⟨σ, -, H', S', hW', hconv', hESC', ψ, hψbp, hψconv, U, f, hball, hfs, hfemb, hferr⟩ :=
    hNew t htend q (fun m => ⟨R m, (le_max_right _ _).trans (hR m), hq m, hinj m,
      fun k'' hk p hp => (herr m k'' (hk.trans (le_max_right _ _)) p hp).trans_le
        (min_le_right _ _)⟩) hesc
  obtain ⟨Tr, hTr⟩ := hMIN H' S' hW' hconv' hESC' (hHG03 H').some
  obtain ⟨e, he, he', hiso, -⟩ := hG H' Tr (hHG03 H').some hTr U f hball hfs hfemb hferr
  have hβ : (0 : ℝ) < 1 / ((n₀ : ℝ) + 1) := by positivity
  obtain ⟨I, hI⟩ := hψconv (1 / ((n₀ : ℝ) + 1)) (4 * (1 / ((n₀ : ℝ) + 1))⁻¹)
    ⌈(1 / ((n₀ : ℝ) + 1))⁻¹⌉₊ hβ (by positivity)
  obtain ⟨Uψ, hUψ, hψs, hψemb, hψerr⟩ := hI I le_rfl
  have htpos : 0 < t (σ I) :=
    lt_of_lt_of_le one_pos (hTO1.trans ((le_max_left _ _).trans (ht (σ I))))
  obtain ⟨U', hU', hφs, hφemb, hφerr⟩ := good_transport H H' e he he' hiso
    (postMetric F.observation (t (σ I))) (t (σ I))⁻¹ (inv_pos.2 htpos) (ψ I) Uψ H'.basepoint
    (4 * (1 / ((n₀ : ℝ) + 1))⁻¹) (1 / ((n₀ : ℝ) + 1)) ⌈(1 / ((n₀ : ℝ) + 1))⁻¹⌉₊
    hUψ hψs hψemb hψerr
  exact hno (σ I) ⟨fun x => ψ I (e x), U', e.symm H'.basepoint, hU', hφs, hφemb, hφerr,
    by simp [hψbp I]⟩

end DifferentialGeometry.RicciFlow.LongTime
