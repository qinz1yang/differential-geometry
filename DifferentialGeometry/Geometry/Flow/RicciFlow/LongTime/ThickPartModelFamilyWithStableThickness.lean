module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceApproximationFamilyOfCompactness
public import DifferentialGeometry.Analysis.Calculus.DyadicSmoothing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ExteriorWindowStage
public import DifferentialGeometry.Geometry.Manifold.SliceInverseFunction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WindowMetricExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OpenStep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MetricPullbackErrorCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HoldGood
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HoneSlack
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickPartModelFamily
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StepModelSlack
public import DifferentialGeometry.Analysis.Asymptotics.Thresholds

open DifferentialGeometry.Geometry.Curvature.CurvatureRadius

public section

section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime
open TopologicalSpace
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

section Patch

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {Hold : FiniteVolumeHyperbolicModel.{u}} {start : ℝ} {α : ℝ → ℝ}
  {Ω : TopologicalSpace.Opens (ℝ × Hold.Carrier)}
  {mold : ∀ t : ℝ, start ≤ t → Hold.Carrier → (postStage F.observation t).Carrier}

theorem patch_rr {t : ℝ} {z₀ : Hold.Carrier}
    (p : PersistentModelPatch F Hold start α (sourceSlice Ω) mold t z₀) (hi : start ≤ t)
    (hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (fun x' => p.map (t, x')) z₀))
    {V : Set Hold.Carrier} (hV : V ∈ 𝓝 z₀) :
    ∀ᶠ q : ℝ × Hold.Carrier in 𝓝 (t, z₀), t ≤ q.1 → ∀ (hs : start ≤ q.1)
      (x : (postStage F.observation t).Carrier), HEq x (mold q.1 hs q.2) →
        x ∈ mold t hi '' V := by
  classical
  have ht0 : 0 ≤ t := p.a_nonneg.trans p.before.le
  have hth : t ≤ (F.tower.history p.n).horizon := p.after.le.trans p.horizon
  let τt : Icc (0 : ℝ) (F.tower.history p.n).horizon := ⟨t, ht0, hth⟩
  have hτt : (τt : ℝ) ∈ Ioo p.a p.b := ⟨p.before, p.after⟩
  let U : Opens (ℝ × Hold.Carrier) := ⟨Ioo p.a p.b ×ˢ (p.neighborhood : Set Hold.Carrier),
    isOpen_Ioo.prod p.neighborhood.isOpen⟩
  have hU : ((t, z₀) : ℝ × Hold.Carrier) ∈ U := ⟨hτt, p.mem_neighborhood⟩
  have hVN : V ∩ p.neighborhood ∈ 𝓝 z₀ :=
    Filter.inter_mem hV (p.neighborhood.isOpen.mem_nhds p.mem_neighborhood)
  obtain ⟨δr, hδr, hconst⟩ :=
    exists_right_const_activeStage (F.tower.history p.n).toHistory ht0 hth
  have himg := DifferentialGeometry.Geometry.exists_mem_slice_image_of_injective_mfderiv
    (I := 𝓡 3) p.map U p.smooth hU hinj hVN
  have hUn : (U : Set (ℝ × Hold.Carrier)) ∈ 𝓝 (t, z₀) := U.isOpen.mem_nhds hU
  have hδn : {q : ℝ × Hold.Carrier | q.1 < t + δr} ∈ 𝓝 (t, z₀) :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds (show t < t + δr by linarith)
  filter_upwards [himg, hUn, hδn] with q hq hqU hqδ
  intro htq hs x hx
  obtain ⟨x'', ⟨hx''V, hx''N⟩, -, hmap⟩ := hq
  have hq0 : 0 ≤ q.1 := ht0.trans htq
  have hqh : q.1 ≤ (F.tower.history p.n).horizon := hqU.1.2.le.trans p.horizon
  let τs : Icc (0 : ℝ) (F.tower.history p.n).horizon := ⟨q.1, hq0, hqh⟩
  have hτs : (τs : ℝ) ∈ Ioo p.a p.b := hqU.1
  have hact : (F.tower.history p.n).toHistory.activeStage τs =
      (F.tower.history p.n).toHistory.activeStage τt :=
    hconst q.1 hq0 hqh htq hqδ
  have h1 := p.agrees τs hτs hs q.2 hqU.2
  have h2 := p.agrees τt hτt hi x'' hx''N
  have h3 := DifferentialGeometry.RicciFlow.LongTime.survivorMap_heq_of_eq (F.tower.history p.n).toHistory p.first p.last p.ordered hact
    (p.stages τs hτs).1 (p.stages τs hτs).2 (p.stages τt hτt).1 (p.stages τt hτt).2 (p.map q)
  have hmap' : p.map ((τt : ℝ), x'') = p.map q := hmap
  rw [hmap'] at h2
  exact ⟨x'', hx''V, eq_of_heq (h2.symm.trans (h3.symm.trans (h1.trans hx.symm)))⟩

end Patch

end DifferentialGeometry.RicciFlow.LongTime
end
end

section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem eventually_ball_image_subset_ball_add_one_of_persistent_model_patch {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) :
    ∀ (H₀ : FiniteVolumeHyperbolicModel.{u}) (s₀ : ℝ) (K : ℕ) (α : ℝ → ℝ)
      (Ω : TopologicalSpace.Opens (ℝ × H₀.Carrier))
      (m₀ : ∀ t : ℝ, s₀ ≤ t → H₀.Carrier → (postStage F.observation t).Carrier),
      ((∀ t, s₀ ≤ t → 0 < α t) ∧ AntitoneOn α (Ici s₀) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α t < ε) ∧
      (∀ t (ht : s₀ ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (m₀ t ht) (sourceSlice Ω t)) ∧
      (∀ t (ht : s₀ ≤ t),
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice Ω t => m₀ t ht x)) ∧
      (∀ t, s₀ ≤ t →
        riemannianBallOf H₀.metric H₀.basepoint (2 * (α t)⁻¹) ⊆ sourceSlice Ω t) ∧
      (∀ t (ht : s₀ ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf H₀.metric H₀.basepoint (2 * (α t)⁻¹),
          Geometry.Hyperbolic.ckErr H₀ (postMetric F.observation t) t⁻¹ (m₀ t ht) k p < α t) ∧
      (∀ t (_ht : s₀ ≤ t), ∀ x ∈ sourceSlice Ω t,
        Nonempty (PersistentModelPatch F H₀ s₀ α (sourceSlice Ω) m₀ t x))) →
      ∀ ρ : ℝ, ∃ T : ℝ, ∀ (t : ℝ) (hi : s₀ ≤ t), T ≤ t → ∃ δ : ℝ, 0 < δ ∧
        ∀ (s : ℝ) (hs : s₀ ≤ s), t ≤ s → s < t + δ →
        postStage F.observation t = postStage F.observation s →
        ∀ (x : (postStage F.observation t).Carrier) (y : (postStage F.observation s).Carrier),
          HEq x y →
          y ∈ m₀ s hs '' riemannianBallOf H₀.metric H₀.basepoint ρ →
          x ∈ m₀ t hi '' riemannianBallOf H₀.metric H₀.basepoint (ρ + 1) := by
  intro H₀ s₀ K α Ω m₀ hb ρ
  obtain ⟨hαpos, -, hαlim, -, -, hball, hck, hpat⟩ := hb
  by_cases hρ : ρ ≤ 0
  · refine ⟨0, fun t _ _ => ⟨1, one_pos, ?_⟩⟩
    intro s hs _ _ _ x y _ hy
    exfalso
    obtain ⟨z, hz, -⟩ := hy
    have hz' : riemannianEDistOf H₀.metric H₀.basepoint z < ENNReal.ofReal ρ := hz
    rw [ENNReal.ofReal_of_nonpos hρ] at hz'
    exact ENNReal.not_lt_zero hz'
  push Not at hρ
  obtain ⟨T, hT⟩ := hαlim (1 / (ρ + 2)) (by positivity)
  refine ⟨T, fun t hi hTt => ?_⟩
  have hαt := hT t hTt
  have hαp := hαpos t hi
  have hρ2 : 1 / (ρ + 2) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hα1 : α t < 1 := hαt.trans hρ2
  have hinv : ρ + 2 < (α t)⁻¹ := by
    rw [lt_inv_comm₀ (by linarith) hαp]
    simpa [one_div] using hαt
  have hrad : ρ + 1 ≤ 2 * (α t)⁻¹ := by linarith
  have hck0 : ∀ t' (ht' : s₀ ≤ t'), ∀ q ∈ riemannianBallOf H₀.metric H₀.basepoint (2 * (α t')⁻¹),
      Geometry.Hyperbolic.ckErr H₀ (postMetric F.observation t') t'⁻¹ (m₀ t' ht') 0 q < α t' :=
    fun t' ht' q hq => hck t' ht' 0 (Nat.zero_le _) q hq
  have hKc : IsCompact (riemannianClosedBallOf H₀.metric H₀.basepoint ρ) :=
    H₀.complete.closedEBall_isCompact _ ρ
  have hlt : ENNReal.ofReal ρ < ENNReal.ofReal (ρ + 1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hKB : ∀ z ∈ riemannianClosedBallOf H₀.metric H₀.basepoint ρ,
      z ∈ riemannianBallOf H₀.metric H₀.basepoint (ρ + 1) := fun z hz =>
    lt_of_le_of_lt (show riemannianEDistOf H₀.metric H₀.basepoint z ≤ ENNReal.ofReal ρ from hz) hlt
  have hB2 : riemannianBallOf H₀.metric H₀.basepoint (ρ + 1) ⊆
      riemannianBallOf H₀.metric H₀.basepoint (2 * (α t)⁻¹) :=
    riemannianBallOf_mono _ _ hrad
  have hev : ∀ z₀ ∈ riemannianClosedBallOf H₀.metric H₀.basepoint ρ,
      ∀ᶠ q : ℝ × H₀.Carrier in 𝓝 (t, z₀), t ≤ q.1 → ∀ (hs : s₀ ≤ q.1)
        (x : (postStage F.observation t).Carrier), HEq x (m₀ q.1 hs q.2) →
          x ∈ m₀ t hi '' riemannianBallOf H₀.metric H₀.basepoint (ρ + 1) := by
    intro z₀ hz₀
    have hzB : z₀ ∈ riemannianBallOf H₀.metric H₀.basepoint (2 * (α t)⁻¹) := hB2 (hKB z₀ hz₀)
    obtain ⟨p⟩ := hpat t hi z₀ (hball t hi hzB)
    have hinj := patch_inj p ⟨t, p.a_nonneg.trans p.before.le, p.after.le.trans p.horizon⟩
      ⟨p.before, p.after⟩ hi p.mem_neighborhood hα1
      (fun w => hlow F H₀ s₀ m₀ α hck0 hi hzB w)
    exact patch_rr p hi hinj
      ((Geometry.Metric.isOpen_riemannianBallOf H₀.metric H₀.basepoint (ρ + 1)).mem_nhds (hKB z₀ hz₀))
  have hall := hKc.eventually_forall_of_forall_eventually
    (P := fun s z => t ≤ s → ∀ (hs : s₀ ≤ s) (x : (postStage F.observation t).Carrier),
      HEq x (m₀ s hs z) → x ∈ m₀ t hi '' riemannianBallOf H₀.metric H₀.basepoint (ρ + 1)) hev
  obtain ⟨δ, hδ, hδall⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨δ, hδ, fun s hs hts hsδ _ x y hxy hy => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hy
  have hds : dist s t < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hzK : z ∈ riemannianClosedBallOf H₀.metric H₀.basepoint ρ :=
    le_of_lt (show riemannianEDistOf H₀.metric H₀.basepoint z < ENNReal.ofReal ρ from hz)
  exact hδall hds z hzK hts hs x hxy

end DifferentialGeometry.RicciFlow.LongTime
end
end

open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.Analysis.ParameterSelection

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology Set MeasureTheory
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence Function
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem exists_disjoint_family_of_steps_with_stableThickness {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (Kth : ℝ) (hKth : 1 ≤ Kth)
    {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hHG03 : ∀ H : FiniteVolumeHyperbolicModel.{u}, Nonempty (HyperbolicTruncation H))
    (hone : ∀ wstar : ℝ, 0 < wstar →
    ∀ (old : ℕ) (Hold : Fin old → FiniteVolumeHyperbolicModel.{u}) (sold : Fin old → ℝ)
      (mold : ∀ i (t : ℝ), sold i ≤ t → (Hold i).Carrier → (postStage F.observation t).Carrier)
      (Rold : Fin old → ℝ) (H : FiniteVolumeHyperbolicModel.{u}) (S : LatePointSequence F),
      (∃ α : Fin old → ℝ → ℝ, (∀ i t, 0 < α i t) ∧
      (∀ i, Filter.Tendsto (α i) Filter.atTop (nhds 0)) ∧
      (∀ i t (hi : sold i ≤ t), ∃ U : TopologicalSpace.Opens (Hold i).Carrier,
        riemannianBallOf (Hold i).metric (Hold i).basepoint (2 * (α i t)⁻¹) ⊆ U ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mold i t hi) U ∧
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => mold i t hi x) ∧
        ∀ k : ℕ, k ≤ ⌈(α i t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf (Hold i).metric (Hold i).basepoint (2 * (α i t)⁻¹),
          Geometry.Hyperbolic.ckErr (Hold i) (postMetric F.observation t) t⁻¹ (mold i t hi) k p < α i t)) →
      (∀ (i : Fin old) (ρ : ℝ), ∃ T : ℝ, ∀ (t : ℝ) (hi : sold i ≤ t), T ≤ t → ∃ δ : ℝ, 0 < δ ∧
          ∀ (s : ℝ) (hs : sold i ≤ s), t ≤ s → s < t + δ →
          postStage F.observation t = postStage F.observation s →
          ∀ (x : (postStage F.observation t).Carrier) (y : (postStage F.observation s).Carrier),
            HEq x y →
            y ∈ mold i s hs '' riemannianBallOf (Hold i).metric (Hold i).basepoint ρ →
            x ∈ mold i t hi '' riemannianBallOf (Hold i).metric (Hold i).basepoint (ρ + 1)) →
      IsWThickSequence S (Kth * wstar) → PointedSmoothConverges S H → (∀ (i : Fin old) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : sold i ≤ (S.slices j).time,
        S.point j ∉ sliceCast (S.slices j) ''
          (mold i _ hj '' riemannianBallOf (Hold i).metric (Hold i).basepoint R)) → (∀ (H' : FiniteVolumeHyperbolicModel.{u}) (S' : LatePointSequence F),
        IsWThickSequence S' wstar → PointedSmoothConverges S' H' →
        (∀ (i : Fin old) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : sold i ≤ (S'.slices j).time,
        S'.point j ∉ sliceCast (S'.slices j) ''
          (mold i _ hj '' riemannianBallOf (Hold i).metric (Hold i).basepoint R)) →
        ∀ Tr' : HyperbolicTruncation H', ∃ Tr : HyperbolicTruncation H, Tr.count ≤ Tr'.count) →
    (∃ L : Fin old → ℝ, (∀ i', 0 < L i') ∧ ∃ Tb : ℝ,
      ∀ (i' : Fin old) (t : ℝ) (ht0 : 0 < t) (hi : sold i' ≤ t), Tb ≤ t →
        ∀ q ∈ riemannianBallOf (Hold i').metric (Hold i').basepoint (Rold i') \
            riemannianBallOf (Hold i').metric (Hold i').basepoint (Rold i' - L i'),
          ∀ r : ℝ, 0 < r →
            curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr ht0) (postMetric F.observation t)) (mold i' t hi q) =
              ENNReal.ofReal r →
            DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr ht0) (postMetric F.observation t)) (mold i' t hi q) r <
              ENNReal.ofReal (wstar * r ^ 3)) →
    (∀ (Φ : PointedRiemannianConvergenceMaps S.pointedSeq (modelPointed H) id),
      ∀ (L : Fin old → ℝ), (∀ i', 0 < L i') → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ J0 : ℕ, ∀ i : ℕ, J0 ≤ i → ∀ T : ℝ, T = (S.slices i).time → ∀ hT : 0 < T,
        ∀ θ : ℝ → ℝ, (∀ s, θ s ∈ Icc (0 : ℝ) 1) → (∀ s, s ≤ 7 / 4 → θ s = 0) →
        (∀ s, 15 / 8 ≤ s → θ s = 1) →
        ∀ (f : (j : ℕ) → (t : ℝ) → t ∈ Icc (2 ^ j * T) (2 ^ (j + 1) * T) →
          H.Carrier → (postStage F.observation t).Carrier)
        (E : ℕ → ℝ × H.Carrier → H.Carrier) (η ρ : ℕ → ℝ) (ν : ℕ → ℕ),
                  ((∀ j, η j ≤ ε₀) ∧ (∀ j, 0 ≤ η j) ∧ Filter.Tendsto η Filter.atTop (nhds 0) ∧ Monotone ρ ∧
        Filter.Tendsto ρ Filter.atTop Filter.atTop ∧ (∀ j, 0 < ρ j) ∧
        Monotone ν ∧ Filter.Tendsto ν Filter.atTop Filter.atTop ∧
        (∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (E j)) ∧
        (∀ j μ, ContMDiff (𝓡 3) (𝓡 3) ∞ (fun p => E j (μ, p)) ∧
          Function.Bijective (fun p => E j (μ, p))) ∧
        (∀ j p, E j (0, p) = p) ∧
        (∀ j μ p, p ∉ riemannianBallOf H.metric H.basepoint (4 * ρ j) → E j (μ, p) = p) ∧
        (∀ j, ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p : H.Carrier,
          let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => E j (r, p)) μ
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) μ).symm (1 : ℝ));
          H.metric.inner (E j (μ, p)) v v ≤ η j ^ 2) ∧
        (∀ j, ∀ μ ∈ Icc (0 : ℝ) 1, ∀ k : ℕ, k ≤ ν j → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
          Geometry.Hyperbolic.ckErr H H.metric 1 (fun x => E j (μ, x)) k p ≤ η j) ∧
        (∀ j (h1 : 2 ^ (j + 1) * T ∈ Icc (2 ^ j * T) (2 ^ (j + 1) * T))
            (h2 : 2 ^ (j + 1) * T ∈ Icc (2 ^ (j + 1) * T) (2 ^ (j + 1 + 1) * T)),
          ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * ρ j),
            f j _ h1 (E j (1, p)) = f (j + 1) _ h2 p) ∧
        (∀ j t (ht : t ∈ Icc (2 ^ j * T) (2 ^ (j + 1) * T)),
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ (f j t ht) (riemannianBallOf H.metric H.basepoint (4 * ρ j)) ∧
          Set.InjOn (f j t ht) (riemannianBallOf H.metric H.basepoint (4 * ρ j)) ∧
          ∀ k : ℕ, k ≤ ν j → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
            Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (f j t ht) k p < η j) ∧
        (∀ j (s : ℝ), s ∈ Icc (2 ^ j * T) (2 ^ (j + 1) * T) →
        ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
          (ordered : first ≤ last) (a b : ℝ) (_ : a < s) (_ : s < b)
          (_ : b ≤ (F.tower.history n).horizon)
          (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ioo a b →
            first ≤ (F.tower.history n).toHistory.activeStage r ∧
              (F.tower.history n).toHistory.activeStage r ≤ last)
          (φ : H.Carrier →
            (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (riemannianBallOf H.metric H.basepoint (4 * ρ j)) ∧
          ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ioo a b)
            (hrs : (r : ℝ) ∈ Icc (2 ^ j * T) (2 ^ (j + 1) * T)),
            ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
              HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                (φ p)) (f j r hrs p)) ∧
        (∀ j t (ht : t ∈ Icc (2 ^ j * T) (2 ^ (j + 1) * T)) (μ : ℝ),
          ∀ y ∈ riemannianBallOf H.metric H.basepoint 1, ∃ r : ℝ, 0 < r ∧
          curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr (lt_of_lt_of_le (by positivity) ht.1))
            (postMetric F.observation t)) (f j t ht (E j (μ, y))) = ENNReal.ofReal r ∧
          ENNReal.ofReal (wstar * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹
            (inv_pos.mpr (lt_of_lt_of_le (by positivity) ht.1)) (postMetric F.observation t))
            (f j t ht (E j (μ, y))) r)) →
          (∀ (h0 : 2 ^ 0 * T ∈ Icc (2 ^ 0 * T) (2 ^ (0 + 1) * T)),
          ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ 0), HEq (f 0 _ h0 p) (sliceApprox S H Φ i p)) →
          ∀ (i' : Fin old) (r t : ℝ) (hr : T ≤ r) (ht : T ≤ t) (hri : sold i' ≤ r) (hti : sold i' ≤ t), r ≤ t → t ≤ 2 * r →
              smoothedPhysicalMap H T hT θ f E t ht H.basepoint ∈
                mold i' t hti '' riemannianBallOf (Hold i').metric (Hold i').basepoint (Rold i' - L i') →
              smoothedPhysicalMap H T hT θ f E r hr H.basepoint ∈
                mold i' r hri '' riemannianBallOf (Hold i').metric (Hold i').basepoint (Rold i')) →
    ∃ (start : ℝ) (hstart : 0 < start) (α : ℝ → ℝ) (Ω : TopologicalSpace.Opens (ℝ × H.Carrier))
      (map : (t : ℝ) → start ≤ t → H.Carrier → (postStage F.observation t).Carrier),
      (∀ t, start ≤ t → 0 < α t) ∧ AntitoneOn α (Ici start) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α t < ε) ∧
      (∀ t (ht : start ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (map t ht) (sourceSlice Ω t)) ∧
      (∀ t (ht : start ≤ t),
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice Ω t => map t ht x)) ∧
      (∀ t, start ≤ t →
        riemannianBallOf H.metric H.basepoint (2 * (α t)⁻¹) ⊆ sourceSlice Ω t) ∧
      (∀ t (ht : start ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * (α t)⁻¹),
          Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (map t ht) k p < α t) ∧
      (∀ Ω' : TopologicalSpace.Opens (ℝ × H.Carrier), Ω' ≤ Ω →
        ∀ t (_ht : start ≤ t), ∀ x ∈ sourceSlice Ω' t,
          Nonempty (PersistentModelPatch F H start α (sourceSlice Ω') map t x)) ∧
      (∀ t (ht : start ≤ t), ∀ y ∈ riemannianBallOf H.metric H.basepoint 1, ∃ r : ℝ, 0 < r ∧
        curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr (hstart.trans_le ht))
          (postMetric F.observation t)) (map t ht y) = ENNReal.ofReal r ∧
        ENNReal.ofReal (wstar * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹
          (inv_pos.mpr (hstart.trans_le ht)) (postMetric F.observation t)) (map t ht y) r) ∧
      (∀ i : Fin old, ∃ T : ℝ, ∀ t (hn : start ≤ t) (hi : sold i ≤ t), T ≤ t →
        map t hn H.basepoint ∉
          mold i t hi '' riemannianBallOf (Hold i).metric (Hold i).basepoint (Rold i)))
    (hDold : ∀ wstar : ℝ, 0 < wstar →
      ∀ (count : ℕ) (model : Fin count → FiniteVolumeHyperbolicModel.{u})
        (start : Fin count → ℝ) (α : Fin count → ℝ → ℝ)
        (Ω : ∀ i, TopologicalSpace.Opens (ℝ × (model i).Carrier))
        (map : ∀ i (t : ℝ), start i ≤ t → (model i).Carrier → (postStage F.observation t).Carrier),
        (      (∀ i, 0 < start i) ∧
      (∀ i t, start i ≤ t → 0 < α i t) ∧ (∀ i, AntitoneOn (α i) (Ici (start i))) ∧
      (∀ i (ε : ℝ), 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α i t < ε) ∧
      (∀ i t (ht : start i ≤ t),
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ (map i t ht) (sourceSlice (Ω i) t)) ∧
      (∀ i t (ht : start i ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
        (fun x : sourceSlice (Ω i) t => map i t ht x)) ∧
      (∀ i t, start i ≤ t → riemannianBallOf (model i).metric (model i).basepoint
        (2 * (α i t)⁻¹) ⊆ sourceSlice (Ω i) t) ∧
      (∀ i t (ht : start i ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α i t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf (model i).metric (model i).basepoint (2 * (α i t)⁻¹),
          Geometry.Hyperbolic.ckErr (model i) (postMetric F.observation t) t⁻¹ (map i t ht) k p < α i t) ∧
      (∀ i t (_ht : start i ≤ t), ∀ x ∈ sourceSlice (Ω i) t,
        Nonempty (PersistentModelPatch F (model i) (start i) (α i)
          (sourceSlice (Ω i)) (map i) t x))) →
        ∀ (Rold : Fin count → ℝ) (H : FiniteVolumeHyperbolicModel.{u}) (S : LatePointSequence F),
          IsWThickSequence S wstar →
    (∀ (Φ : PointedRiemannianConvergenceMaps S.pointedSeq (modelPointed H) id),
      ∀ (L : Fin count → ℝ), (∀ i', 0 < L i') → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ J0 : ℕ, ∀ i : ℕ, J0 ≤ i → ∀ T : ℝ, T = (S.slices i).time → ∀ hT : 0 < T,
        ∀ θ : ℝ → ℝ, (∀ s, θ s ∈ Icc (0 : ℝ) 1) → (∀ s, s ≤ 7 / 4 → θ s = 0) →
        (∀ s, 15 / 8 ≤ s → θ s = 1) →
        ∀ (f : (j : ℕ) → (t : ℝ) → t ∈ Icc (2 ^ j * T) (2 ^ (j + 1) * T) →
          H.Carrier → (postStage F.observation t).Carrier)
        (E : ℕ → ℝ × H.Carrier → H.Carrier) (η ρ : ℕ → ℝ) (ν : ℕ → ℕ),
                  ((∀ j, η j ≤ ε₀) ∧ (∀ j, 0 ≤ η j) ∧ Filter.Tendsto η Filter.atTop (nhds 0) ∧ Monotone ρ ∧
        Filter.Tendsto ρ Filter.atTop Filter.atTop ∧ (∀ j, 0 < ρ j) ∧
        Monotone ν ∧ Filter.Tendsto ν Filter.atTop Filter.atTop ∧
        (∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (E j)) ∧
        (∀ j μ, ContMDiff (𝓡 3) (𝓡 3) ∞ (fun p => E j (μ, p)) ∧
          Function.Bijective (fun p => E j (μ, p))) ∧
        (∀ j p, E j (0, p) = p) ∧
        (∀ j μ p, p ∉ riemannianBallOf H.metric H.basepoint (4 * ρ j) → E j (μ, p) = p) ∧
        (∀ j, ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p : H.Carrier,
          let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => E j (r, p)) μ
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) μ).symm (1 : ℝ));
          H.metric.inner (E j (μ, p)) v v ≤ η j ^ 2) ∧
        (∀ j, ∀ μ ∈ Icc (0 : ℝ) 1, ∀ k : ℕ, k ≤ ν j → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
          Geometry.Hyperbolic.ckErr H H.metric 1 (fun x => E j (μ, x)) k p ≤ η j) ∧
        (∀ j (h1 : 2 ^ (j + 1) * T ∈ Icc (2 ^ j * T) (2 ^ (j + 1) * T))
            (h2 : 2 ^ (j + 1) * T ∈ Icc (2 ^ (j + 1) * T) (2 ^ (j + 1 + 1) * T)),
          ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * ρ j),
            f j _ h1 (E j (1, p)) = f (j + 1) _ h2 p) ∧
        (∀ j t (ht : t ∈ Icc (2 ^ j * T) (2 ^ (j + 1) * T)),
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ (f j t ht) (riemannianBallOf H.metric H.basepoint (4 * ρ j)) ∧
          Set.InjOn (f j t ht) (riemannianBallOf H.metric H.basepoint (4 * ρ j)) ∧
          ∀ k : ℕ, k ≤ ν j → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
            Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (f j t ht) k p < η j) ∧
        (∀ j (s : ℝ), s ∈ Icc (2 ^ j * T) (2 ^ (j + 1) * T) →
        ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
          (ordered : first ≤ last) (a b : ℝ) (_ : a < s) (_ : s < b)
          (_ : b ≤ (F.tower.history n).horizon)
          (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ioo a b →
            first ≤ (F.tower.history n).toHistory.activeStage r ∧
              (F.tower.history n).toHistory.activeStage r ≤ last)
          (φ : H.Carrier →
            (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (riemannianBallOf H.metric H.basepoint (4 * ρ j)) ∧
          ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ioo a b)
            (hrs : (r : ℝ) ∈ Icc (2 ^ j * T) (2 ^ (j + 1) * T)),
            ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
              HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
                ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2
                (φ p)) (f j r hrs p)) ∧
        (∀ j t (ht : t ∈ Icc (2 ^ j * T) (2 ^ (j + 1) * T)) (μ : ℝ),
          ∀ y ∈ riemannianBallOf H.metric H.basepoint 1, ∃ r : ℝ, 0 < r ∧
          curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr (lt_of_lt_of_le (by positivity) ht.1))
            (postMetric F.observation t)) (f j t ht (E j (μ, y))) = ENNReal.ofReal r ∧
          ENNReal.ofReal (wstar * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹
            (inv_pos.mpr (lt_of_lt_of_le (by positivity) ht.1)) (postMetric F.observation t))
            (f j t ht (E j (μ, y))) r)) →
          (∀ (h0 : 2 ^ 0 * T ∈ Icc (2 ^ 0 * T) (2 ^ (0 + 1) * T)),
          ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ 0), HEq (f 0 _ h0 p) (sliceApprox S H Φ i p)) →
          ∀ (i' : Fin count) (r t : ℝ) (hr : T ≤ r) (ht : T ≤ t) (hri : start i' ≤ r) (hti : start i' ≤ t), r ≤ t → t ≤ 2 * r →
              smoothedPhysicalMap H T hT θ f E t ht H.basepoint ∈
                map i' t hti '' riemannianBallOf (model i').metric (model i').basepoint (Rold i' - L i') →
              smoothedPhysicalMap H T hT θ f E r hr H.basepoint ∈
                map i' r hri '' riemannianBallOf (model i').metric (model i').basepoint (Rold i')))
    (hextract : ∀ w : ℝ, ThickSequenceHasHyperbolicSubsequence Hp hdec hneg w)
    (hstep : ∀ wstar : ℝ, 0 < wstar →
      ∀ (count : ℕ) (model : Fin count → FiniteVolumeHyperbolicModel.{u})
        (start : Fin count → ℝ) (α : Fin count → ℝ → ℝ)
        (Ω : ∀ i, TopologicalSpace.Opens (ℝ × (model i).Carrier))
        (map : ∀ i (t : ℝ), start i ≤ t → (model i).Carrier → (postStage F.observation t).Carrier),
        (      (∀ i, 0 < start i) ∧
      (∀ i t, start i ≤ t → 0 < α i t) ∧ (∀ i, AntitoneOn (α i) (Ici (start i))) ∧
      (∀ i (ε : ℝ), 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α i t < ε) ∧
      (∀ i t (ht : start i ≤ t),
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ (map i t ht) (sourceSlice (Ω i) t)) ∧
      (∀ i t (ht : start i ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
        (fun x : sourceSlice (Ω i) t => map i t ht x)) ∧
      (∀ i t, start i ≤ t → riemannianBallOf (model i).metric (model i).basepoint
        (2 * (α i t)⁻¹) ⊆ sourceSlice (Ω i) t) ∧
      (∀ i t (ht : start i ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α i t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf (model i).metric (model i).basepoint (2 * (α i t)⁻¹),
          Geometry.Hyperbolic.ckErr (model i) (postMetric F.observation t) t⁻¹ (map i t ht) k p < α i t) ∧
      (∀ i t (_ht : start i ≤ t), ∀ x ∈ sourceSlice (Ω i) t,
        Nonempty (PersistentModelPatch F (model i) (start i) (α i)
          (sourceSlice (Ω i)) (map i) t x))) →
        (∀ i, (∃ (β : ℝ → ℝ) (Ω' : TopologicalSpace.Opens (ℝ × (model i).Carrier)),
      (∀ t, start i ≤ t → 0 < β t) ∧ (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → β t < ε) ∧
      (∀ t (ht : start i ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (map i t ht) (sourceSlice Ω' t)) ∧
      (∀ t (ht : start i ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
        (fun x : sourceSlice Ω' t => map i t ht x)) ∧
      (∀ t, start i ≤ t → riemannianBallOf (model i).metric (model i).basepoint (2 * (β t)⁻¹) ⊆
        sourceSlice Ω' t) ∧
      (∀ t (ht : start i ≤ t), ∀ k : ℕ, k ≤ max K ⌈(β t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf (model i).metric (model i).basepoint (2 * (β t)⁻¹),
          Geometry.Hyperbolic.ckErr (model i) (postMetric F.observation t) t⁻¹ (map i t ht) k p < β t) ∧
      (∀ t, start i ≤ t → (sourceSlice (Ω i) t : Set (model i).Carrier) ⊆
        riemannianBallOf (model i).metric (model i).basepoint (2 * β t)⁻¹))) →
              (∃ Td : ℝ, ∀ t (i j : Fin count) (hi : start i ≤ t) (hj : start j ≤ t), Td ≤ t → i ≠ j →
        Disjoint (map i t hi '' (sourceSlice (Ω i) t : Set (model i).Carrier))
          (map j t hj '' (sourceSlice (Ω j) t : Set (model j).Carrier))) →
        ∃ R0 : Fin count → ℝ, ∀ (H : FiniteVolumeHyperbolicModel.{u}) (sH : ℝ) (hsH : 0 < sH)
          (αH : ℝ → ℝ) (ΩH : TopologicalSpace.Opens (ℝ × H.Carrier))
          (mapH : (t : ℝ) → sH ≤ t → H.Carrier → (postStage F.observation t).Carrier),
          (        (∀ t, sH ≤ t → 0 < αH t) ∧ AntitoneOn αH (Ici sH) ∧
        (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → αH t < ε) ∧
        (∀ t (ht : sH ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mapH t ht) (sourceSlice ΩH t)) ∧
        (∀ t (ht : sH ≤ t),
          IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice ΩH t => mapH t ht x)) ∧
        (∀ t, sH ≤ t →
          riemannianBallOf H.metric H.basepoint (2 * (αH t)⁻¹) ⊆ sourceSlice ΩH t) ∧
        (∀ t (ht : sH ≤ t), ∀ k : ℕ, k ≤ max K ⌈(αH t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * (αH t)⁻¹),
            Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (mapH t ht) k p < αH t) ∧
        (∀ Ω' : TopologicalSpace.Opens (ℝ × H.Carrier), Ω' ≤ ΩH →
          ∀ t (_ht : sH ≤ t), ∀ x ∈ sourceSlice Ω' t,
            Nonempty (PersistentModelPatch F H sH αH (sourceSlice Ω') mapH t x)) ∧
        (∀ t (ht : sH ≤ t), ∀ y ∈ riemannianBallOf H.metric H.basepoint 1, ∃ r : ℝ, 0 < r ∧
          curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr (hsH.trans_le ht))
            (postMetric F.observation t)) (mapH t ht y) = ENNReal.ofReal r ∧
          ENNReal.ofReal (wstar * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹
            (inv_pos.mpr (hsH.trans_le ht)) (postMetric F.observation t)) (mapH t ht y) r)) →
          (∀ i : Fin count, ∃ T : ℝ, ∀ t (hn : sH ≤ t) (hi : start i ≤ t), T ≤ t →
            mapH t hn H.basepoint ∉
              map i t hi '' riemannianBallOf (model i).metric (model i).basepoint (R0 i)) →
          ∃ (αn : ℝ → ℝ) (Ωn : TopologicalSpace.Opens (ℝ × H.Carrier)),
            (∀ t, sH ≤ t → 0 < αn t) ∧ AntitoneOn αn (Ici sH) ∧
            (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → αn t < ε) ∧
            (∀ t (ht : sH ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mapH t ht) (sourceSlice Ωn t)) ∧
            (∀ t (ht : sH ≤ t),
              IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice Ωn t => mapH t ht x)) ∧
            (∀ t, sH ≤ t → riemannianBallOf H.metric H.basepoint (2 * (αn t)⁻¹) ⊆ sourceSlice Ωn t) ∧
            (∀ t (ht : sH ≤ t), ∀ k : ℕ, k ≤ max K ⌈(αn t)⁻¹⌉₊ →
              ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * (αn t)⁻¹),
                Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (mapH t ht) k p < αn t) ∧
            (∀ t (_ht : sH ≤ t), ∀ x ∈ sourceSlice Ωn t,
              Nonempty (PersistentModelPatch F H sH αn (sourceSlice Ωn) mapH t x)) ∧
            (∃ (β : ℝ → ℝ) (Ω' : TopologicalSpace.Opens (ℝ × (H).Carrier)),
      (∀ t, sH ≤ t → 0 < β t) ∧ (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → β t < ε) ∧
      (∀ t (ht : sH ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mapH t ht) (sourceSlice Ω' t)) ∧
      (∀ t (ht : sH ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
        (fun x : sourceSlice Ω' t => mapH t ht x)) ∧
      (∀ t, sH ≤ t → riemannianBallOf (H).metric (H).basepoint (2 * (β t)⁻¹) ⊆
        sourceSlice Ω' t) ∧
      (∀ t (ht : sH ≤ t), ∀ k : ℕ, k ≤ max K ⌈(β t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf (H).metric (H).basepoint (2 * (β t)⁻¹),
          Geometry.Hyperbolic.ckErr (H) (postMetric F.observation t) t⁻¹ (mapH t ht) k p < β t) ∧
      (∀ t, sH ≤ t → (sourceSlice Ωn t : Set (H).Carrier) ⊆
        riemannianBallOf (H).metric (H).basepoint (2 * β t)⁻¹)) ∧
            ∃ Td : ℝ, ∀ t (i : Fin count) (hi : start i ≤ t) (hn : sH ≤ t), Td ≤ t →
              Disjoint (map i t hi '' (sourceSlice (Ω i) t : Set (model i).Carrier))
                (mapH t hn '' (sourceSlice Ωn t : Set H.Carrier)))
    (hvolw : ∃ v V : ℝ, 0 < v ∧ 0 ≤ V ∧
      ∀ (count : ℕ) (model : Fin count → FiniteVolumeHyperbolicModel.{u})
        (start : Fin count → ℝ) (α : Fin count → ℝ → ℝ)
        (Ω : ∀ i, TopologicalSpace.Opens (ℝ × (model i).Carrier))
        (map : ∀ i (t : ℝ), start i ≤ t → (model i).Carrier → (postStage F.observation t).Carrier),
        (      (∀ i, 0 < start i) ∧
      (∀ i t, start i ≤ t → 0 < α i t) ∧ (∀ i, AntitoneOn (α i) (Ici (start i))) ∧
      (∀ i (ε : ℝ), 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α i t < ε) ∧
      (∀ i t (ht : start i ≤ t),
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ (map i t ht) (sourceSlice (Ω i) t)) ∧
      (∀ i t (ht : start i ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
        (fun x : sourceSlice (Ω i) t => map i t ht x)) ∧
      (∀ i t, start i ≤ t → riemannianBallOf (model i).metric (model i).basepoint
        (2 * (α i t)⁻¹) ⊆ sourceSlice (Ω i) t) ∧
      (∀ i t (ht : start i ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α i t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf (model i).metric (model i).basepoint (2 * (α i t)⁻¹),
          Geometry.Hyperbolic.ckErr (model i) (postMetric F.observation t) t⁻¹ (map i t ht) k p < α i t) ∧
      (∀ i t (_ht : start i ≤ t), ∀ x ∈ sourceSlice (Ω i) t,
        Nonempty (PersistentModelPatch F (model i) (start i) (α i)
          (sourceSlice (Ω i)) (map i) t x))) →       (∃ Td : ℝ, ∀ t (i j : Fin count) (hi : start i ≤ t) (hj : start j ≤ t), Td ≤ t → i ≠ j →
        Disjoint (map i t hi '' (sourceSlice (Ω i) t : Set (model i).Carrier))
          (map j t hj '' (sourceSlice (Ω j) t : Set (model j).Carrier))) →
        ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (A : Fin count → Set X),
          (∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧
          (∀ i, ENNReal.ofReal (v / 2) ≤ μ (A i)) ∧ μ univ ≤ ENNReal.ofReal V) :
  ∃ (count : ℕ) (model : Fin count → FiniteVolumeHyperbolicModel.{u})
      (start : Fin count → ℝ) (α : Fin count → ℝ → ℝ)
      (Ω : ∀ i, TopologicalSpace.Opens (ℝ × (model i).Carrier))
      (map : ∀ i (t : ℝ), start i ≤ t → (model i).Carrier → (postStage F.observation t).Carrier),
      (∀ i, 0 < start i) ∧
      (∀ i t, start i ≤ t → 0 < α i t) ∧ (∀ i, AntitoneOn (α i) (Ici (start i))) ∧
      (∀ i (ε : ℝ), 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α i t < ε) ∧
      (∀ i t (ht : start i ≤ t),
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ (map i t ht) (sourceSlice (Ω i) t)) ∧
      (∀ i t (ht : start i ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
        (fun x : sourceSlice (Ω i) t => map i t ht x)) ∧
      (∀ i t, start i ≤ t → riemannianBallOf (model i).metric (model i).basepoint
        (2 * (α i t)⁻¹) ⊆ sourceSlice (Ω i) t) ∧
      (∀ i t (ht : start i ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α i t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf (model i).metric (model i).basepoint (2 * (α i t)⁻¹),
          Geometry.Hyperbolic.ckErr (model i) (postMetric F.observation t) t⁻¹ (map i t ht) k p < α i t) ∧
      (∀ i t (_ht : start i ≤ t), ∀ x ∈ sourceSlice (Ω i) t,
        Nonempty (PersistentModelPatch F (model i) (start i) (α i)
          (sourceSlice (Ω i)) (map i) t x)) ∧
      (∃ Td : ℝ, ∀ t (i j : Fin count) (hi : start i ≤ t) (hj : start j ≤ t), Td ≤ t → i ≠ j →
        Disjoint (map i t hi '' (sourceSlice (Ω i) t : Set (model i).Carrier))
          (map j t hj '' (sourceSlice (Ω j) t : Set (model j).Carrier))) ∧
      (∀ w : ℝ, 0 < w → ∀ S : LatePointSequence F, IsWThickSequence S w →
        ¬ ∀ (i : Fin count) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : start i ≤ (S.slices j).time,
          S.point j ∉ sliceCast (S.slices j) ''
            (map i _ hj '' riemannianBallOf (model i).metric (model i).basepoint R))
 := by
  classical
  obtain ⟨v, V, hv0, hV0, hvol⟩ := hvolw
  let Y := Σ H : FiniteVolumeHyperbolicModel.{u}, Σ s : ℝ, (ℝ → ℝ) × TopologicalSpace.Opens (ℝ × H.Carrier) ×
    ((t : ℝ) → s ≤ t → H.Carrier → (postStage F.observation t).Carrier)
  let Single : Y → Prop := fun y => 0 < y.2.1 ∧ (∀ t, y.2.1 ≤ t → 0 < y.2.2.1 t) ∧ AntitoneOn y.2.2.1 (Ici y.2.1) ∧
            (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → y.2.2.1 t < ε) ∧
            (∀ t (ht : y.2.1 ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (y.2.2.2.2 t ht) (sourceSlice y.2.2.2.1 t)) ∧
            (∀ t (ht : y.2.1 ≤ t),
              IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice y.2.2.2.1 t => y.2.2.2.2 t ht x)) ∧
            (∀ t, y.2.1 ≤ t → riemannianBallOf y.1.metric y.1.basepoint (2 * (y.2.2.1 t)⁻¹) ⊆ sourceSlice y.2.2.2.1 t) ∧
            (∀ t (ht : y.2.1 ≤ t), ∀ k : ℕ, k ≤ max K ⌈(y.2.2.1 t)⁻¹⌉₊ →
              ∀ p ∈ riemannianBallOf y.1.metric y.1.basepoint (2 * (y.2.2.1 t)⁻¹),
                Geometry.Hyperbolic.ckErr y.1 (postMetric F.observation t) t⁻¹ (y.2.2.2.2 t ht) k p < y.2.2.1 t) ∧
            (∀ t (_ht : y.2.1 ≤ t), ∀ x ∈ sourceSlice y.2.2.2.1 t,
              Nonempty (PersistentModelPatch F y.1 y.2.1 y.2.2.1 (sourceSlice y.2.2.2.1) y.2.2.2.2 t x)) ∧
            (∃ (β : ℝ → ℝ) (Ω' : TopologicalSpace.Opens (ℝ × (y.1).Carrier)),
      (∀ t, y.2.1 ≤ t → 0 < β t) ∧ (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → β t < ε) ∧
      (∀ t (ht : y.2.1 ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (y.2.2.2.2 t ht) (sourceSlice Ω' t)) ∧
      (∀ t (ht : y.2.1 ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
        (fun x : sourceSlice Ω' t => y.2.2.2.2 t ht x)) ∧
      (∀ t, y.2.1 ≤ t → riemannianBallOf (y.1).metric (y.1).basepoint (2 * (β t)⁻¹) ⊆
        sourceSlice Ω' t) ∧
      (∀ t (ht : y.2.1 ≤ t), ∀ k : ℕ, k ≤ max K ⌈(β t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf (y.1).metric (y.1).basepoint (2 * (β t)⁻¹),
          Geometry.Hyperbolic.ckErr (y.1) (postMetric F.observation t) t⁻¹ (y.2.2.2.2 t ht) k p < β t) ∧
      (∀ t, y.2.1 ≤ t → (sourceSlice y.2.2.2.1 t : Set (y.1).Carrier) ⊆
        riemannianBallOf (y.1).metric (y.1).basepoint (2 * β t)⁻¹))
  let PD : Y → Y → Prop := fun y y' => ∃ Td : ℝ, ∀ t (h : y.2.1 ≤ t) (h' : y'.2.1 ≤ t), Td ≤ t →
    Disjoint (y.2.2.2.2 t h '' (sourceSlice y.2.2.2.1 t : Set y.1.Carrier))
      (y'.2.2.2.2 t h' '' (sourceSlice y'.2.2.2.1 t : Set y'.1.Carrier))
  let good : ∀ n : ℕ, (Fin n → Y) → Prop := fun n fam =>
    (∀ i, Single (fam i)) ∧ ∀ i j, i ≠ j → PD (fam i) (fam j)
  let Done : ∀ n : ℕ, (Fin n → Y) → Prop := fun n fam => ∀ w : ℝ, 0 < w →
    ∀ S : LatePointSequence F, IsWThickSequence S w →
      ¬ ∀ (i : Fin n) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : (fam i).2.1 ≤ (S.slices j).time,
        S.point j ∉ sliceCast (S.slices j) ''
          ((fam i).2.2.2.2 _ hj '' riemannianBallOf (fam i).1.metric (fam i).1.basepoint R)
  have single_base : ∀ n (fam : Fin n → Y), (∀ i, Single (fam i)) →
      (∀ i, 0 < (fam i).2.1) ∧
      (∀ i t, (fam i).2.1 ≤ t → 0 < (fam i).2.2.1 t) ∧
      (∀ i, AntitoneOn (fam i).2.2.1 (Ici (fam i).2.1)) ∧
      (∀ i (ε : ℝ), 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → (fam i).2.2.1 t < ε) ∧
      (∀ i t (ht : (fam i).2.1 ≤ t),
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ ((fam i).2.2.2.2 t ht) (sourceSlice (fam i).2.2.2.1 t)) ∧
      (∀ i t (ht : (fam i).2.1 ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
        (fun x : sourceSlice (fam i).2.2.2.1 t => (fam i).2.2.2.2 t ht x)) ∧
      (∀ i t, (fam i).2.1 ≤ t → riemannianBallOf (fam i).1.metric (fam i).1.basepoint
        (2 * ((fam i).2.2.1 t)⁻¹) ⊆ sourceSlice (fam i).2.2.2.1 t) ∧
      (∀ i t (ht : (fam i).2.1 ≤ t), ∀ k : ℕ, k ≤ max K ⌈((fam i).2.2.1 t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf (fam i).1.metric (fam i).1.basepoint (2 * ((fam i).2.2.1 t)⁻¹),
          Geometry.Hyperbolic.ckErr (fam i).1 (postMetric F.observation t) t⁻¹ ((fam i).2.2.2.2 t ht) k p <
            (fam i).2.2.1 t) ∧
      (∀ i t (_ht : (fam i).2.1 ≤ t), ∀ x ∈ sourceSlice (fam i).2.2.2.1 t,
        Nonempty (PersistentModelPatch F (fam i).1 (fam i).2.1 (fam i).2.2.1
          (sourceSlice (fam i).2.2.2.1) (fam i).2.2.2.2 t x)) := by
    intro n fam h
    exact ⟨fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2.1,
      fun i => (h i).2.2.2.1, fun i => (h i).2.2.2.2.1, fun i => (h i).2.2.2.2.2.1,
      fun i => (h i).2.2.2.2.2.2.1, fun i => (h i).2.2.2.2.2.2.2.1,
      fun i => (h i).2.2.2.2.2.2.2.2.1⟩
  have snoc_good : ∀ (A : Type (u + 1)) (Single : A → Prop) (PD : A → A → Prop)
      {n : ℕ} (fam : Fin n → A) (y : A),
      ((∀ i, Single (fam i)) ∧ ∀ i j, i ≠ j → PD (fam i) (fam j)) →
      Single y → (∀ i, PD (fam i) y ∧ PD y (fam i)) →
      (∀ i, Single (Fin.snoc (α := fun _ => A) fam y i)) ∧
        ∀ i j, i ≠ j → PD (Fin.snoc (α := fun _ => A) fam y i)
          (Fin.snoc (α := fun _ => A) fam y j) := by
    intro A Single PD n fam y hg hy hnew
    constructor
    · intro i
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hy
      | cast j => rw [Fin.snoc_castSucc]; exact hg.1 j
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j =>
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact (hnew j).2
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact (hnew i).1
        | cast j =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hg.2 i j (fun h => hij (congrArg Fin.castSucc h))
  have disj : ∀ n (fam : Fin n → Y), good n fam → ∃ Td : ℝ, ∀ t (i j : Fin n)
      (hi : (fam i).2.1 ≤ t) (hj : (fam j).2.1 ≤ t), Td ≤ t → i ≠ j →
      Disjoint ((fam i).2.2.2.2 t hi '' (sourceSlice (fam i).2.2.2.1 t : Set (fam i).1.Carrier))
        ((fam j).2.2.2.2 t hj '' (sourceSlice (fam j).2.2.2.1 t : Set (fam j).1.Carrier)) := by
    intro n fam hg
    have hex : ∀ i j : Fin n, ∃ T : ℝ, i ≠ j → ∀ t (hi : (fam i).2.1 ≤ t) (hj : (fam j).2.1 ≤ t), T ≤ t →
        Disjoint ((fam i).2.2.2.2 t hi '' (sourceSlice (fam i).2.2.2.1 t : Set (fam i).1.Carrier))
          ((fam j).2.2.2.2 t hj '' (sourceSlice (fam j).2.2.2.1 t : Set (fam j).1.Carrier)) := by
      intro i j
      by_cases hij : i = j
      · exact ⟨0, fun h => absurd hij h⟩
      · obtain ⟨T, hT⟩ := hg.2 i j hij
        exact ⟨T, fun _ => hT⟩
    choose T hT using hex
    refine ⟨∑ i, ∑ j, |T i j|, fun t i j hi hj ht hij => hT i j hij t hi hj ?_⟩
    calc T i j ≤ |T i j| := le_abs_self _
      _ ≤ ∑ j', |T i j'| := Finset.single_le_sum (f := fun j' => |T i j'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', |T i' j'| := Finset.single_le_sum (f := fun i' => ∑ j', |T i' j'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      _ ≤ t := ht
  have hstep' : ∀ n (fam : Fin n → Y), good n fam →
      Done n fam ∨ ∃ y : Y, good (n + 1) (Fin.snoc (α := fun _ => Y) fam y) := by
    intro n fam hg
    have hb := single_base n fam hg.1
    by_cases hD : Done n fam
    · exact Or.inl hD
    right
    obtain ⟨w, hw, S, hS, hesc⟩ : ∃ w : ℝ, 0 < w ∧ ∃ S : LatePointSequence F,
        IsWThickSequence S w ∧
        ∀ (i : Fin n) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : (fam i).2.1 ≤ (S.slices j).time,
          S.point j ∉ sliceCast (S.slices j) ''
            ((fam i).2.2.2.2 _ hj '' riemannianBallOf (fam i).1.metric (fam i).1.basepoint R) := by
      by_contra hc
      exact hD fun w hw S hS he => hc ⟨w, hw, S, hS, he⟩
    obtain ⟨wstar, hwstar, hKw, hstab⟩ :=
      DifferentialGeometry.Analysis.exists_stable_level_of_anti_mono
      (fun ℓ m => ∃ (H' : FiniteVolumeHyperbolicModel.{u}) (S' : LatePointSequence F),
        IsWThickSequence S' ℓ ∧ PointedSmoothConverges S' H' ∧
        (∀ (i : Fin n) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : (fam i).2.1 ≤ (S'.slices j).time,
          S'.point j ∉ sliceCast (S'.slices j) ''
            ((fam i).2.2.2.2 _ hj '' riemannianBallOf (fam i).1.metric (fam i).1.basepoint R)) ∧
        ∃ Tr : HyperbolicTruncation H', Tr.count = m)
      (fun _ _ _ hab ⟨H', S', hS', h1, h2, h3⟩ => ⟨H', S', isWThick_mono hab hS', h1, h2, h3⟩)
      Kth w hKth hw (by
        obtain ⟨σ, hσ, M, hM⟩ := hextract w hw S hS
        obtain ⟨Tr⟩ := hHG03 M
        exact ⟨Tr.count, M, S.subsequence σ hσ, thick_subsequence hS σ hσ, hM,
          esc_subsequence (Hold := fun i => (fam i).1) (sold := fun i => (fam i).2.1)
            (mold := fun i => (fam i).2.2.2.2) S σ hσ hesc, Tr, rfl⟩)
    obtain ⟨R0, hR0⟩ := hstep wstar hwstar n (fun i => (fam i).1) (fun i => (fam i).2.1) (fun i => (fam i).2.2.1)
      (fun i => (fam i).2.2.2.1) (fun i => (fam i).2.2.2.2) hb
      (fun i => (hg.1 i).2.2.2.2.2.2.2.2.2) (disj n fam hg)
    obtain ⟨Rth, hRth⟩ := old_thin F K hHG03 wstar hwstar n (fun i => (fam i).1) (fun i => (fam i).2.1)
      (fun i => (fam i).2.2.1) (fun i => (fam i).2.2.2.1) (fun i => (fam i).2.2.2.2) hb
    have hthin := hRth (fun i => max (R0 i) (Rth i)) (fun i => le_max_right _ _)
    obtain ⟨H, sH, hsH, αH, ΩH, mapH, c1, c2, c3, c4, c5, c6, c7, c8, c9, cesc⟩ :=
      exists_new_model_at_level F K Hp hdec hneg hHG03 hextract Kth wstar
        (mul_pos (lt_of_lt_of_le one_pos hKth) hwstar) n (fun i => (fam i).1)
        (fun i => (fam i).2.1) (fun i => (fam i).2.2.2.2) (fun i => max (R0 i) (Rth i))
        (fun H S hW hPSC hESC hMIN => hone wstar hwstar n (fun i => (fam i).1) (fun i => (fam i).2.1)
          (fun i => (fam i).2.2.2.2) (fun i => max (R0 i) (Rth i)) H S
          (oldGood_of_single F K n (fun i => (fam i).1) (fun i => (fam i).2.1) (fun i => (fam i).2.2.2.2) (fun i => (fam i).2.2.1) (fun i => (fam i).2.2.2.1) (fun i => (hg.1 i).2.1) (fun i => (hg.1 i).2.2.2.1) (fun i => (hg.1 i).2.2.2.2.1) (fun i => (hg.1 i).2.2.2.2.2.1) (fun i => (hg.1 i).2.2.2.2.2.2.1) (fun i => (hg.1 i).2.2.2.2.2.2.2.1))
          (eventually_image_ball_subset_ball_add_one_of_sliceApproximationFamily F (eventually_ball_image_subset_ball_add_one_of_persistent_model_patch F) n (fun i => (fam i).1) (fun i => (fam i).2.1) (fun i => (fam i).2.2.2.2) K (fun i => (fam i).2.2.1) (fun i => (fam i).2.2.2.1) (fun i => ⟨(hg.1 i).2.1, (hg.1 i).2.2.1, (hg.1 i).2.2.2.1, (hg.1 i).2.2.2.2.1, (hg.1 i).2.2.2.2.2.1, (hg.1 i).2.2.2.2.2.2.1, (hg.1 i).2.2.2.2.2.2.2.1, (hg.1 i).2.2.2.2.2.2.2.2.1⟩))
          hW hPSC hESC hMIN hthin
          (hDold wstar hwstar n (fun i => (fam i).1) (fun i => (fam i).2.1) (fun i => (fam i).2.2.1)
            (fun i => (fam i).2.2.2.1) (fun i => (fam i).2.2.2.2) hb
            (fun i => max (R0 i) (Rth i)) H S (isWThick_mono (le_mul_of_one_le_left hwstar.le hKth) hW)))
        ⟨S, isWThick_mono hKw hS, hesc⟩ hstab
    obtain ⟨αn, Ωn, n1, n2, n3, n4, n5, n6, n7, n8, n9, Td, hTd⟩ :=
      hR0 H sH hsH αH ΩH mapH ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ (fun i => by
        obtain ⟨T', hT'⟩ := cesc i
        exact ⟨T', fun t hn hi hT hmem => hT' t hn hi hT
          (Set.image_mono (DifferentialGeometry.riemannianBallOf_mono _ _ (le_max_left _ _)) hmem)⟩)
    refine ⟨⟨H, sH, αn, Ωn, mapH⟩,
      snoc_good Y Single PD fam _ hg ⟨hsH, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ ?_⟩
    intro i
    exact ⟨⟨Td, fun t h h' hT => hTd t i h h' hT⟩,
      ⟨Td, fun t h h' hT => (hTd t i h' h hT).symm⟩⟩
  obtain ⟨n, fam, hg, hDn, -⟩ := greedy_select_card_le good Done hv0 hV0
    (fun n fam hg => hvol n (fun i => (fam i).1) (fun i => (fam i).2.1) (fun i => (fam i).2.2.1)
      (fun i => (fam i).2.2.2.1) (fun i => (fam i).2.2.2.2) (single_base n fam hg.1) (disj n fam hg))
    ⟨fun i => i.elim0, fun i => i.elim0⟩ hstep'
  exact ⟨n, fun i => (fam i).1, fun i => (fam i).2.1, fun i => (fam i).2.2.1, fun i => (fam i).2.2.2.1,
    fun i => (fam i).2.2.2.2, fun i => (hg.1 i).1, fun i => (hg.1 i).2.1, fun i => (hg.1 i).2.2.1,
    fun i => (hg.1 i).2.2.2.1, fun i => (hg.1 i).2.2.2.2.1, fun i => (hg.1 i).2.2.2.2.2.1,
    fun i => (hg.1 i).2.2.2.2.2.2.1, fun i => (hg.1 i).2.2.2.2.2.2.2.1, fun i => (hg.1 i).2.2.2.2.2.2.2.2.1,
    disj n fam hg, hDn⟩

end DifferentialGeometry.RicciFlow.LongTime
