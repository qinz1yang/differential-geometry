module

public import DifferentialGeometry.Analysis.Calculus.DyadicSmoothing
public import DifferentialGeometry.Analysis.Calculus.DyadicVelocity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PersistentHyperbolicCores

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u
variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

def smoothedPhysicalMap (H : FiniteVolumeHyperbolicModel.{u}) (T : ℝ) (hT : 0 < T) (θ : ℝ → ℝ)
    (f : (j : ℕ) → (t : ℝ) → t ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1)) →
      H.Carrier → (postStage F.observation t).Carrier)
    (E : ℕ → ℝ × H.Carrier → H.Carrier) (t : ℝ) (ht : T ≤ t) (p : H.Carrier) :
    (postStage F.observation t).Carrier :=
  let j := dyadicIndex T t
  f j t ⟨(dyadicIndex_mem hT ht).1, (dyadicIndex_mem hT ht).2.le⟩
    (E j (θ (t / dyadicTime T j), p))

theorem persistentModelPatch_of_dyadic_lifts
    (H : FiniteVolumeHyperbolicModel.{u}) {T start : ℝ} (hT : 0 < T) (hTstart : T ≤ start)
    (α θ : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hθ : ContDiff ℝ ∞ θ) (hθrange : ∀ s, θ s ∈ Icc (0 : ℝ) 1)
    (hθ0 : ∀ s, s ≤ 7 / 4 → θ s = 0) (hθ1 : ∀ s, 15 / 8 ≤ s → θ s = 1)
    (hθderiv : ∀ s, |deriv θ s| ≤ B)
    (f : (j : ℕ) → (t : ℝ) → t ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1)) →
      H.Carrier → (postStage F.observation t).Carrier)
    (E : ℕ → ℝ × H.Carrier → H.Carrier) (η : ℕ → ℝ) (hη : ∀ j, 0 ≤ η j)
    (Ω : TopologicalSpace.Opens (ℝ × H.Carrier)) (t₀ : ℝ) (p₀ : H.Carrier)
    (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1)) (ordered : first ≤ last)
    (a b : ℝ) (ha : T < a) (hbefore : a < t₀) (hafter : t₀ < b)
    (horizon : b ≤ (F.tower.history n).horizon) (U : TopologicalSpace.Opens H.Carrier)
    (hp₀ : p₀ ∈ U) (hbox : ∀ t ∈ Ioo a b, (U : Set H.Carrier) ⊆ sourceSlice Ω t)
    (stages : ∀ t : Icc (0 : ℝ) (F.tower.history n).horizon, (t : ℝ) ∈ Ioo a b →
      first ≤ (F.tower.history n).toHistory.activeStage t ∧
        (F.tower.history n).toHistory.activeStage t ≤ last)
    (A : ℕ → TopologicalSpace.Opens H.Carrier)
    (φ : ℕ → H.Carrier → (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered)
    (hφ : ∀ j, dyadicTime T j < b → a < dyadicTime T (j + 1) →
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (φ j) (A j))
    (hE : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (E j))
    (himage : ∀ j, dyadicTime T j < b → a < dyadicTime T (j + 1) →
      ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, E j (μ, p) ∈ A j)
    (hE0 : ∀ j, dyadicTime T j < b → a < dyadicTime T (j + 1) →
      ∀ p ∈ U, E j (0, p) = p)
    (hjoin : ∀ j, a < dyadicTime T (j + 1) → dyadicTime T (j + 1) < b →
      ∀ p ∈ U, φ j (E j (1, p)) = φ (j + 1) p)
    (hispeed : ∀ j, dyadicTime T j < b → a < dyadicTime T (j + 1) →
      ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p ∈ U,
      let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => E j (r, p)) μ (timeVector μ);
      H.metric.inner (E j (μ, p)) v v ≤ η j ^ 2)
    (hbudget : ∀ j (t : ℝ), t ∈ Ico (dyadicTime T j) (dyadicTime T (j + 1)) →
      t ∈ Ioo a b → start ≤ t → 4 * B * η j < α t)
    (hraw : ∀ (t : Icc (0 : ℝ) (F.tower.history n).horizon) (ht : (t : ℝ) ∈ Ioo a b),
      start ≤ t → ∀ j (hj : (t : ℝ) ∈ Ico (dyadicTime T j) (dyadicTime T (j + 1))),
      ∀ p ∈ A j,
        HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
          ((F.tower.history n).toHistory.activeStage t) (stages t ht).1 (stages t ht).2 (φ j p))
          (f j t ⟨hj.1, hj.2.le⟩ p))
    (hmetric : ∀ (t : Icc (0 : ℝ) (F.tower.history n).horizon) (ht : (t : ℝ) ∈ Ioo a b),
      ∀ j, (t : ℝ) ∈ Ico (dyadicTime T j) (dyadicTime T (j + 1)) →
      ∀ p ∈ A j, ∀ w : TangentSpace (𝓡 3) p,
        let history := (F.tower.history n).toHistory;
        let ψ := history.backwardSurvivorMap first last ordered (history.activeStage t)
          (stages t ht).1 (stages t ht).2 ∘ φ j;
        (history.stageMetric (history.activeStage t) t).inner (ψ p)
          (mfderiv (𝓡 3) (𝓡 3) ψ p w) (mfderiv (𝓡 3) (𝓡 3) ψ p w) ≤
            4 * (t : ℝ) * H.metric.inner p w w) :
    Nonempty (PersistentModelPatch F H start α (sourceSlice Ω)
      (fun t ht => smoothedPhysicalMap H T hT θ f E t (hTstart.trans ht)) t₀ p₀) := by
  let G := dyadicSmoothing T θ φ E
  have hG : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ G (Ioo a b ×ˢ (U : Set H.Carrier)) :=
    contMDiffOn_windowSmoothing hT ha.le hθ hθrange hθ0 hθ1 φ E U.isOpen
      (fun j => (A j : Set H.Carrier)) hφ hE himage hE0 hjoin
  refine ⟨{
    n := n
    first := first
    last := last
    ordered := ordered
    a := a
    b := b
    a_nonneg := (hT.trans ha).le
    before := hbefore
    after := hafter
    horizon := horizon
    neighborhood := U
    mem_neighborhood := hp₀
    in_domain := fun t ht _ => hbox t ht
    stages := stages
    map := G
    smooth := hG
    agrees := ?_
    speed := ?_
  }⟩
  · intro t ht hstart p hp
    have hj := dyadicIndex_mem hT (ha.trans ht.1).le
    have hjb : dyadicTime T (dyadicIndex T t) < b := hj.1.trans_lt ht.2
    have haj : a < dyadicTime T (dyadicIndex T t + 1) := ht.1.trans hj.2
    exact hraw t ht hstart (dyadicIndex T t) hj _
      (himage _ hjb haj _ (hθrange _) p hp)
  · intro t ht hstart p hp
    let history := (F.tower.history n).toHistory
    let π := history.backwardSurvivorMap first last ordered (history.activeStage t)
      (stages t ht).1 (stages t ht).2
    let ψ : ℕ → H.Carrier → (history.stage (history.activeStage t)).Carrier := fun j => π ∘ φ j
    let j := dyadicIndex T t
    have hj := dyadicIndex_mem hT (ha.trans ht.1).le
    have hjb : dyadicTime T j < b := hj.1.trans_lt ht.2
    have haj : a < dyadicTime T (j + 1) := ht.1.trans hj.2
    have hwindow : (t : ℝ) ∈ Icc (dyadicTime T j) (2 * dyadicTime T j) :=
      ⟨hj.1, by simpa only [dyadicTime_succ] using hj.2.le⟩
    have hproj : ContMDiff (𝓡 3) (𝓡 3) ∞ π :=
      (history.backwardSurvivorMap_isLocalDiffeomorph first last ordered
        (history.activeStage t) (stages t ht).1 (stages t ht).2).contMDiff
    have hψ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (ψ j) (A j) :=
      (show ContMDiffOn (𝓡 3) (𝓡 3) ∞ π univ from hproj.contMDiffOn).comp
        (hφ j hjb haj) (fun _ _ => mem_univ _)
    have hpoint := himage j hjb haj _ (hθrange ((t : ℝ) / dyadicTime T j)) p hp
    have hspeed := smoothingPiece_physical_speed H.metric
      (history.stageMetric (history.activeStage t) t)
      (dyadicTime_pos hT j) hwindow hB (hη j) (hbudget j t hj ht hstart) (hθderiv _)
      (hθ.differentiable (by simp) _)
      ((hE j).mdifferentiableAt (by simp))
      ((hψ.contMDiffAt ((A j).isOpen.mem_nhds hpoint)).mdifferentiableAt (by simp))
      (hmetric t ht j hj _ hpoint) (hispeed j hjb haj _ (hθrange _) p hp)
    have hjoin' : ∀ k, a < dyadicTime T (k + 1) → dyadicTime T (k + 1) < b →
        ∀ x ∈ U, ψ k (E k (1, x)) = ψ (k + 1) x :=
      fun k hka hkb x hx => congrArg π (hjoin k hka hkb x hx)
    have heq := dyadicSmoothing_eventuallyEq_localPiece hT ha.le θ hθ0 hθ1 ψ E U.isOpen hE0
      hjoin' (q := ((t : ℝ), p)) ⟨ht, hp⟩
    exact (energy_eq_of_eventuallyEq (history.stageMetric (history.activeStage t) t)
      heq (1, 0)).trans_lt hspeed

end DifferentialGeometry.RicciFlow.LongTime
