module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardScalarComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTrace.Scalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncoming
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Coordinates
open scoped Manifold ContDiff
open scoped TopologicalSpace.Opens
namespace DifferentialGeometry.RicciFlow

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]

private theorem exists_normalized_closed_localPullback
    {a b q : ℝ} (hab : a < b) (hq : 0 < q)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := Y))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed a b hab.le))
    (hgram : ∀ (y : Y) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
        (fun z : ℝ × Y => chartGramMatrix (S.metric z.1) y z.2 i j)
        (Icc a b ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) y).baseSet))
    (Φ : X → Y) (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ) :
    ∃ L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := X),
      IsSolutionOn L (Analysis.TimeInterval.RealTimeInterval.closed 0 (q * (b - a)) (by positivity)) ∧
      (∀ t, L.metric t = localPullMetric (scaleMetric q hq (S.metric (a + t / q))) Φ hΦ) ∧
      ∀ (x : X) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
          (fun z : ℝ × X => chartGramMatrix (L.metric z.1) x z.2 i j)
          (Icc 0 (q * (b - a)) ×ˢ
            (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x).baseSet) := by
  have ha : a ∈ (Analysis.TimeInterval.RealTimeInterval.closed a b hab.le).carrier := ⟨le_rfl, hab.le⟩
  let P := parabolicSolution S a q hq
  have htime : ∀ t ∈ Icc 0 (q * (b - a)), a + t / q ∈ Icc a b := by
    intro t ht
    refine ⟨by linarith [div_nonneg ht.1 hq.le], ?_⟩
    have hh : t / q ≤ b - a := (div_le_iff₀ hq).mpr (by nlinarith [ht.2])
    linarith
  let R := (P.localPullback Φ hΦ)
  have hsol : IsSolutionOn R (Analysis.TimeInterval.RealTimeInterval.closed 0 (q * (b - a)) (by positivity)) := by
    apply isSolutionOn_timeRestrict (IsSolutionOn.parabolic_localPullback hS a q hq ha Φ hΦ)
    · intro t ht
      exact htime t ht
    · intro t ht
      change a < a + t / q ∧ a + t / q < b
      constructor
      · linarith [div_pos ht.1 hq]
      · have hh : t / q < b - a := (div_lt_iff₀ hq).mpr (by nlinarith [ht.2])
        linarith
  have hpgram : ∀ (y : Y) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
        (fun z : ℝ × Y => chartGramMatrix (P.metric z.1) y z.2 i j)
        (Icc 0 (q * (b - a)) ×ˢ
          (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) y).baseSet) := by
    intro y i j
    have hmap : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun z : ℝ × Y => (a + z.1 / q, z.2)) :=
      (contMDiff_const.add (contMDiff_fst.div_const q)).prodMk contMDiff_snd
    have hmaps : MapsTo (fun z : ℝ × Y => (a + z.1 / q, z.2))
        (Icc 0 (q * (b - a)) ×ˢ
          (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) y).baseSet)
        (Icc a b ×ˢ
          (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) y).baseSet) :=
      fun z hz => ⟨htime z.1 hz.1, hz.2⟩
    have hh := (contMDiffOn_const (c := q)).mul ((hgram y i j).comp hmap.contMDiffOn hmaps)
    convert! hh using 1
  refine ⟨R, hsol, ?_, ?_⟩
  · intro t
    rfl
  · exact P.localPullback_chartGramMatrix_joint_contMDiffOn Φ hΦ
      (Icc 0 (q * (b - a))) hpgram

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
  (i : Fin H.eventCount) (hle : first ≤ i.castSucc)

open scoped TopologicalSpace.Opens
private local instance : SigmaCompactSpace (H.backwardSurvivorTerminalFace first i hle) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorTerminalFace first i hle).isOpen)

private theorem survivor_terminal_metric_initial
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorTerminalFace first i hle))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        G t = (H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
          (H.backwardSurvivorTerminalFace first i hle))
    (hlast : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      G t = H.backwardSurvivorTerminalFaceMetric first i hle t) :
    G (H.time first) =
      (H.backwardSurvivorInitialMetric first i.castSucc hle first le_rfl hle).restrictOpen
        (H.backwardSurvivorTerminalFace first i hle) := by
  rcases eq_or_lt_of_le hle with he | hlt
  · subst first
    rw [hlast _ ⟨le_rfl, (H.time_strictMono i.castSucc_lt_succ).le⟩,
      H.backwardSurvivorTerminalFaceMetric_initial]
  · let j : Fin H.eventCount := ⟨first.val, by omega⟩
    have hj : j.castSucc = first := Fin.ext rfl
    have hji : j.succ ≤ i.castSucc := by
      apply Fin.le_iff_val_le_val.mpr
      change first.val + 1 ≤ i.val
      exact Nat.succ_le_iff.mpr hlt
    have hf : first ≤ j.castSucc := by rw [hj]
    have hh := hslabs j hf hji (H.time j.castSucc)
      ⟨le_rfl, (H.time_strictMono j.castSucc_lt_succ).le⟩
    rw [H.backwardSurvivorSlabMetric_initial] at hh
    simpa only [hj] using hh

theorem exists_normalized_backwardSurvivor_chart_solution
    {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]
    (Ξ : X → H.backwardSurvivorTerminalFace first i hle)
    (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
    (J : X → (H.stage first).Carrier)
    (hbirth : ∀ x, H.backwardSurvivorMap first i.castSucc hle first le_rfl hle
      (Ξ x).val = J x)
    (q : ℝ) (hq : 0 < q) (g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X)
    (hzero : ∀ x (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      g₀.inner x v w = q * (H.initialMetric first).inner (J x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x w)) :
    ∃ G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorTerminalFace first i hle),
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          G t = (H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
            (H.backwardSurvivorTerminalFace first i hle)) ∧
      (∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
        G t = H.backwardSurvivorTerminalFaceMetric first i hle t) ∧
      ∃ L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X),
        IsSolutionOn L (Analysis.TimeInterval.RealTimeInterval.closed 0 (q * (H.time i.succ - H.time first))
            (by have ht := H.time_strictMono (hle.trans_lt i.castSucc_lt_succ); positivity)) ∧ L.metric 0 = g₀ ∧
        (∀ t, L.metric t =
          localPullMetric (scaleMetric q hq (G (H.time first + t / q))) Ξ hΞ) ∧
        ∀ (x : X) (k l : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ) ∞
            (fun z : ℝ × X => chartGramMatrix (L.metric z.1) x z.2 k l)
            (Icc 0 (q * (H.time i.succ - H.time first)) ×ˢ
              (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x).baseSet) := by
  have hcomp : (H.backwardSurvivorMap first i.castSucc hle first le_rfl hle) ∘
      (fun x => (Ξ x).val) = J := funext hbirth
  subst J
  obtain ⟨G, hslabs, hlast, hjoint, hG⟩ :=
    H.exists_backwardSurvivorTerminal_isSolutionOn first i hle
  have hab : H.time first < H.time i.succ := H.time_strictMono (hle.trans_lt i.castSucc_lt_succ)
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorTerminalFace first i hle) :=
    { metric := G }
  obtain ⟨L, hL, hmetric, hgram⟩ := exists_normalized_closed_localPullback hab hq S hG
    (DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn G _ hjoint) Ξ hΞ
  refine ⟨G, hslabs, hlast, L, hL, ?_, hmetric, hgram⟩
  rw [hmetric 0, zero_div, add_zero]
  change localPullMetric (scaleMetric q hq (G (H.time first))) Ξ hΞ = g₀
  rw [H.survivor_terminal_metric_initial first i hle G hslabs hlast]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [localPullMetric_inner, scaleMetric_inner,
    SmoothRiemannianMetric.restrictOpen_inner, backwardSurvivorInitialMetric]
  erw [localPullMetric_inner]
  have hmap : ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun x => (Ξ x).val) :=
    contMDiff_subtype_val.comp hΞ.contMDiff
  have hder := mfderiv_comp x
    ((H.backwardSurvivorMap_isLocalDiffeomorph first i.castSucc hle first le_rfl hle).contMDiff.mdifferentiableAt (by simp))
    (hmap.mdifferentiableAt (by simp))
  have hinc := mfderiv_subtypeVal_comp (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Ξ x
  rw [hinc] at hder
  rw [hzero x v w, hder]
  rfl

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)

private theorem survivor_incoming_metric_initial
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G))
    (hlast : ∀ t ∈ Icc (H.time last) s,
      gflow t = H.backwardSurvivorIncomingMetric first last hle G L t) :
    gflow (H.time first) =
      (H.backwardSurvivorInitialMetric first last hle first le_rfl hle).restrictOpen
        (H.backwardSurvivorIncomingDomain first last hle G) := by
  rcases eq_or_lt_of_le hle with he | hlt
  · subst first
    rw [hlast _ ⟨le_rfl, G.lt.le⟩, H.backwardSurvivorIncomingMetric_initial _ _ _ G L hinit]
  · let j : Fin H.eventCount := ⟨first.val, by have hh := last.isLt; omega⟩
    have hj : j.castSucc = first := Fin.ext rfl
    have hjlast : j.succ ≤ last := by
      apply Fin.le_iff_val_le_val.mpr
      change first.val + 1 ≤ last.val
      exact Nat.succ_le_iff.mpr hlt
    have hf : first ≤ j.castSucc := by rw [hj]
    have hh := hslabs j hf hjlast (H.time j.castSucc)
      ⟨le_rfl, (H.time_strictMono j.castSucc_lt_succ).le⟩
    rw [H.backwardSurvivorSlabMetric_initial] at hh
    simpa only [hj] using hh

theorem exists_normalized_backwardSurvivorIncoming_chart_solution
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]
    (Ξ : X → H.backwardSurvivorIncomingDomain first last hle G)
    (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
    (J : X → (H.stage first).Carrier)
    (hbirth : ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ x).val = J x)
    (q : ℝ) (hq : 0 < q) (g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X)
    (hzero : ∀ x (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      g₀.inner x v w = q * (H.initialMetric first).inner (J x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x w)) :
    ∃ gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G),
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
            (H.backwardSurvivorIncomingDomain first last hle G)) ∧
      (∀ t ∈ Icc (H.time last) s,
        gflow t = H.backwardSurvivorIncomingMetric first last hle G L t) ∧
      ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X),
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 (q * (s - H.time first))
            (by have ht := (H.time_strictMono.monotone hle).trans_lt G.lt; positivity)) ∧ S.metric 0 = g₀ ∧
        (∀ t, S.metric t =
          localPullMetric (scaleMetric q hq (gflow (H.time first + t / q))) Ξ hΞ) ∧
        ∀ (x : X) (k l : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ) ∞
            (fun z : ℝ × X => chartGramMatrix (S.metric z.1) x z.2 k l)
            (Icc 0 (q * (s - H.time first)) ×ˢ
              (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x).baseSet) := by
  obtain ⟨gflow, hslabs, hlast, hjoint, hG⟩ :=
    H.exists_backwardSurvivorIncoming_isSolutionOn first last hle G L hinit
  have hab : H.time first < s := (H.time_strictMono.monotone hle).trans_lt G.lt
  let : LocallyCompactSpace (H.backwardSurvivorDomain first last hle) :=
    ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
      (H.backwardSurvivorDomain first last hle)
  let : SecondCountableTopology (H.backwardSurvivorDomain first last hle) :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
      (H.backwardSurvivorDomain first last hle)
  let R : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorIncomingDomain first last hle G) :=
    { metric := gflow }
  obtain ⟨S, hS, hmetric, hgram⟩ := exists_normalized_closed_localPullback hab hq R hG
    (DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn gflow _ hjoint) Ξ hΞ
  refine ⟨gflow, hslabs, hlast, S, hS, ?_, hmetric, hgram⟩
  rw [hmetric, zero_div, add_zero]
  change localPullMetric (scaleMetric q hq (gflow (H.time first))) Ξ hΞ = g₀
  rw [H.survivor_incoming_metric_initial first last hle G L hinit gflow hslabs hlast]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner, scaleMetric_inner, SmoothRiemannianMetric.restrictOpen_inner]
  unfold backwardSurvivorInitialMetric
  erw [localPullMetric_inner]
  rw [hzero]
  have hcomp : (H.backwardSurvivorMap first last hle first le_rfl hle) ∘
      (fun x => (Ξ x).val) = J := funext hbirth
  have hmap : ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun x => (Ξ x).val) :=
    contMDiff_subtype_val.comp hΞ.contMDiff
  have hder := mfderiv_comp x
    ((H.backwardSurvivorMap_isLocalDiffeomorph first last hle first le_rfl hle).contMDiff.mdifferentiableAt (by simp))
    (hmap.mdifferentiableAt (by simp))
  rw [hcomp] at hder
  have hinc := mfderiv_subtypeVal_comp (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Ξ x
  rw [hinc] at hder
  rw [hbirth x, hder]
  rfl

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end

set_option autoImplicit false
noncomputable section
open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Coordinates
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s)
  {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]

omit [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X] in
theorem exists_backwardSurvivorIncoming_chart_of_scalar_bound_at_time
    (Ψ : X → H.backwardSurvivorDomain first last hle)
    (hΨ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ)
    {q A τ : ℝ} {C : ℝ≥0} (hA : 0 < A) (hqA : q ≤ A)
    (hτ : τ ∈ Ico (H.time last) s)
    (hbound : ∀ x, ∀ t ∈ Ioo τ s, q < G.flow.scalar t (Ψ x).val →
      |derivWithin (fun v => G.flow.scalar v (Ψ x).val) (Iic t) t| ≤
        C * G.flow.scalar t (Ψ x).val ^ 2)
    (hscalar : ∀ x, G.flow.scalar τ (Ψ x).val ≤ A)
    (htime : 2 * C * A * (s - τ) ≤ 1) :
    ∃ Ξ : X → H.backwardSurvivorIncomingDomain first last hle G,
      IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ ∧ ∀ x, (Ξ x).val = Ψ x := by
  let f : X → (H.stage last).Carrier := fun x => (Ψ x).val
  have hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val _) hΨ
  have hregular : ∀ x, Ψ x ∈ H.backwardSurvivorIncomingDomain first last hle G := by
    have hsub := G.subset_terminalRegularRegion_of_scalar_bound_at_time hA hqA
      hf.isOpen_range
      (fun y hy => by obtain ⟨x, rfl⟩ := hy; exact hbound x)
      hτ (fun y hy => by obtain ⟨x, rfl⟩ := hy; exact hscalar x) htime
    intro x
    exact hsub (mem_range_self x)
  refine ⟨fun x => ⟨Ψ x, hregular x⟩, ?_, fun _ => rfl⟩
  exact fun x => isLocalDiffeomorphAt_subtypeCodRestrict hregular (hΨ x)

theorem exists_normalized_backwardSurvivorIncoming_chart_solution_of_scalar_bound_at_time
    (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (Ψ : X → H.backwardSurvivorDomain first last hle)
    (hΨ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ)
    {r A τ : ℝ} {C : ℝ≥0} (hA : 0 < A) (hrA : r ≤ A)
    (hτ : τ ∈ Ico (H.time last) s)
    (hbound : ∀ x, ∀ t ∈ Ioo τ s, r < G.flow.scalar t (Ψ x).val →
      |derivWithin (fun v => G.flow.scalar v (Ψ x).val) (Iic t) t| ≤
        C * G.flow.scalar t (Ψ x).val ^ 2)
    (hscalar : ∀ x, G.flow.scalar τ (Ψ x).val ≤ A)
    (htime : 2 * C * A * (s - τ) ≤ 1)
    (J : X → (H.stage first).Carrier)
    (hbirth : ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ψ x) = J x)
    (q : ℝ) (hq : 0 < q) (g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X)
    (hzero : ∀ x (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      g₀.inner x v w = q * (H.initialMetric first).inner (J x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x w)) :
    ∃ (Ξ : X → H.backwardSurvivorIncomingDomain first last hle G)
      (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ),
      (∀ x, (Ξ x).val = Ψ x) ∧
      (∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ x).val = J x) ∧
    ∃ gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G),
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          gflow t = (H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
            (H.backwardSurvivorIncomingDomain first last hle G)) ∧
      (∀ t ∈ Icc (H.time last) s,
        gflow t = H.backwardSurvivorIncomingMetric first last hle G L t) ∧
      ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X),
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 (q * (s - H.time first))
            (by have ht := (H.time_strictMono.monotone hle).trans_lt G.lt; positivity)) ∧ S.metric 0 = g₀ ∧
        (∀ t, S.metric t =
          localPullMetric (scaleMetric q hq (gflow (H.time first + t / q))) Ξ hΞ) ∧
        ∀ (x : X) (k l : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ) ∞
            (fun z : ℝ × X => chartGramMatrix (S.metric z.1) x z.2 k l)
            (Icc 0 (q * (s - H.time first)) ×ˢ
              (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x).baseSet) := by
  obtain ⟨Ξ, hΞ, hproj⟩ :=
    H.exists_backwardSurvivorIncoming_chart_of_scalar_bound_at_time first last hle G
      Ψ hΨ hA hrA hτ hbound hscalar htime
  have hbirth' : ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ x).val = J x := by
    intro x
    rw [hproj x]
    exact hbirth x
  exact ⟨Ξ, hΞ, hproj, hbirth',
    H.exists_normalized_backwardSurvivorIncoming_chart_solution first last hle G L
      hinit Ξ hΞ J hbirth' q hq g₀ hzero⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end

noncomputable section
open Set
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem exists_backwardSurvivorIncoming_chart_of_earlier_scalar_bound_at_time
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s)
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    {E Y X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] {I : ModelWithCorners ℝ E Y}
    [TopologicalSpace X] [ChartedSpace Y X]
    (Ψ : X → H.backwardSurvivorDomain first last hle)
    (hΨ : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ)
    (j₀ : Fin H.eventCount) (hfirst : first ≤ j₀.castSucc) (hj₀ : j₀.succ ≤ last)
    {q Q τ : ℝ} {C : ℝ≥0} (hQ : 0 < Q) (hqQ : q ≤ Q)
    (hbound : ∀ x : X, ∀ j : Fin H.eventCount,
      ∀ hf : j₀.castSucc ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t
        (H.backwardSurvivorMap first last hle j.castSucc (hfirst.trans hf)
          (j.castSucc_lt_succ.le.trans hl) (Ψ x)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (H.backwardSurvivorMap first last hle j.castSucc (hfirst.trans hf)
          (j.castSucc_lt_succ.le.trans hl) (Ψ x))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (H.backwardSurvivorMap first last hle j.castSucc (hfirst.trans hf)
            (j.castSucc_lt_succ.le.trans hl) (Ψ x)) ^ 2)
    (hfinal : ∀ x : X, ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t (Ψ x).val →
      |derivWithin (fun v => G.flow.scalar v (Ψ x).val) (Iic t) t| ≤
        C * G.flow.scalar t (Ψ x).val ^ 2)
    (hτ : τ ∈ Ico (H.time j₀.castSucc) (H.time j₀.succ))
    (hscalar : ∀ x, (H.event j₀).incoming.flow.scalar τ
      (H.backwardSurvivorMap first last hle j₀.castSucc hfirst
        (j₀.castSucc_lt_succ.le.trans hj₀) (Ψ x)) ≤ Q)
    (htime : 2 * C * (s - τ) * Q ≤ 1) :
    ∃ Ξ : X → H.backwardSurvivorIncomingDomain first last hle G,
      IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ ∧ ∀ x, (Ξ x).val = Ψ x := by
  let f : X → (H.stage last).Carrier := fun x => (Ψ x).val
  have hf : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val _) hΨ
  have hs (x : X) (t : ℝ) (ht : t ∈ Ico (H.time last) s) :
      G.flow.scalar t (f x) ≤ 2 * Q := by
    let A : Surgery.Topology.BackwardPointTrace H first last hle (Ψ x).val := Classical.choice (Ψ x).property
    have heq (j : Fin (H.eventCount + 1)) (hf : first ≤ j) (hl : j ≤ last) :
        H.backwardSurvivorMap first last hle j hf hl (Ψ x) = A.point j hf hl :=
      H.backwardSurvivorMap_eq_point first last hle j hf hl (Ψ x) A
    apply Surgery.Topology.BackwardPointTrace.scalar_incoming_le_two_mul_of_scalar_bound_at_time G hinit
      (Ψ x).val A j₀ hfirst hj₀ hQ hqQ
    · intro j hf hl
      simpa only [heq] using hbound x j hf hl
    · exact hfinal x
    · exact hτ
    · simpa only [heq] using hscalar x
    · exact ht
    · exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le τ)
          (by positivity : 0 ≤ 2 * (C : ℝ))) hQ.le).trans htime
  obtain ⟨Phi, hPhi, hpinch⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      G.lt G.flow G.equation (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  obtain ⟨C3, hC3, hbridge⟩ := exists_rmNormLeOfCurvatureOperatorBounds.{u} DifferentialGeometry.Topology.Manifold.Background.ThreeModel
  let B : ℝ := 2 * C3 * (Q + Phi (4 * Q) + Phi 0)
  have hB : 0 ≤ B := by
    have := hPhi.pos (4 * Q)
    have := hPhi.pos 0
    dsimp only [B]
    positivity
  have hregular : ∀ x, Ψ x ∈ H.backwardSurvivorIncomingDomain first last hle G := by
    intro x
    refine ⟨range f, hf.isOpen_range, mem_range_self x, H.time last, ⟨le_rfl, G.lt⟩,
      B, hB, ?_⟩
    rintro y ⟨z, rfl⟩ t ht
    exact sqrt_rmNormSq_le_of_scalar_le hC3 (hbridge (H.stage last).Carrier G.flow)
      hPhi hpinch (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) ht (f z) hQ (by linarith [hs z t ht])
  refine ⟨fun x => ⟨Ψ x, hregular x⟩, ?_, fun _ => rfl⟩
  exact fun x => isLocalDiffeomorphAt_subtypeCodRestrict hregular (hΨ x)

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end

section IncomingComparisonStepMerge

set_option autoImplicit false
noncomputable section
open Set Manifold TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.Metric.Coordinates
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem exists_uniform_incoming_chart_extension_step_of_standard_metric_close
    (theta : ℝ) (htheta : 0 ≤ theta) (htheta1 : theta < 1) (C : ℝ≥0) :
    ∃ epsilon A delta : ℝ, 0 < epsilon ∧ 0 < A ∧ 0 < delta ∧
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s)
        (U : Opens E3) (Psi : U → H.backwardSurvivorDomain first last hle)
        (q : ℝ) (hq : 0 < q) (tau : ℝ),
      ∀ hPsi : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Psi,
      tau ∈ Ico (H.time last) s →
      let f := fun x : U => (Psi x).val
      let hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f :=
        isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val _) hPsi
      ∀ S : StandardSolution, q * (tau - H.time first) ∈ Icc 0 theta →
      (∀ x : U, ∀ j ≤ 2,
        metricDerivNorm j (localPullMetric (scaleMetric q hq (G.flow.metric tau)) f hf)
          ((S.val.metric (q * (tau - H.time first))).restrictOpen U)
          (DifferentialGeometry.Geometry.Neck.metric.restrictOpen U) x ≤ epsilon) →
      (∀ x : U, ∀ t ∈ Ioo tau s, A * q < G.flow.scalar t (f x) →
        |derivWithin (fun v => G.flow.scalar v (f x)) (Iic t) t| ≤ C * G.flow.scalar t (f x) ^ 2) →
      q * (s - tau) ≤ delta →
      ∃ Xi : U → H.backwardSurvivorIncomingDomain first last hle G,
        IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Xi ∧
        (∀ x, (Xi x).val = Psi x) ∧
        ∀ x : U, G.flow.scalar tau (f x) ≤ A * q := by
  obtain ⟨epsilon, A, hepsilon, hA, hscalar⟩ :=
    Perelman.StandardSolution.exists_uniform_scalar_bound_of_standard_metric_close_on_opens theta htheta htheta1
  let delta := (2 * ((C : ℝ) + 1) * A)⁻¹
  have hdelta : 0 < delta := inv_pos.mpr (by positivity)
  refine ⟨epsilon, A, delta, hepsilon, hA, hdelta, ?_⟩
  intro H first last hle s G U Psi q hq tau hPsi htau f hf S htime hclose hbound hstep
  have hanchor (x : U) : G.flow.scalar tau (f x) ≤ A * q := by
    have hh := hscalar U (localPullMetric (scaleMetric q hq (G.flow.metric tau)) f hf)
      S (q * (tau - H.time first)) htime x (hclose x)
    rw [metricScalarAt_localPull, metricScalarAt_scaleMetric] at hh
    change |q⁻¹ * G.flow.scalar tau (f x)| ≤ A at hh
    have hlo := (le_abs_self _).trans hh
    rw [← div_eq_inv_mul, div_le_iff₀ hq] at hlo
    exact hlo
  have hbudget : 2 * (C : ℝ) * (A * q) * (s - tau) ≤ 1 := by
    have hfac : 0 ≤ 2 * (C : ℝ) * A := by positivity
    have hh := mul_le_mul_of_nonneg_left hstep hfac
    have heq : (2 * ((C : ℝ) + 1) * A) * delta = 1 := mul_inv_cancel₀ (by positivity)
    have hc : 2 * (C : ℝ) * A * delta ≤ 1 := by nlinarith [hdelta]
    nlinarith only [hh, hc]
  obtain ⟨Xi, hXi, hproj⟩ := H.exists_backwardSurvivorIncoming_chart_of_scalar_bound_at_time
    first last hle G Psi hPsi (mul_pos hA hq) le_rfl htau hbound hanchor hbudget
  exact ⟨Xi, hXi, hproj, hanchor⟩

theorem exists_uniform_normalized_incoming_chart_step_of_standard_metric_close
    (theta : ℝ) (htheta : 0 ≤ theta) (htheta1 : theta < 1) (C : ℝ≥0) :
    ∃ epsilon A delta : ℝ, 0 < epsilon ∧ 0 < A ∧ 0 < delta ∧
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
      G.flow.metric (H.time last) = H.initialMetric last →
      ∀ (U : Opens E3) (Psi : U → H.backwardSurvivorDomain first last hle)
        (q : ℝ) (hq : 0 < q) (tau : ℝ)
        (hPsi : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Psi), tau ∈ Ico (H.time last) s →
      let f := fun x : U => (Psi x).val
      let hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f :=
        isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val _) hPsi
      ∀ S : StandardSolution, q * (tau - H.time first) ∈ Icc 0 theta →
      (∀ x : U, ∀ j ≤ 2,
        metricDerivNorm j (localPullMetric (scaleMetric q hq (G.flow.metric tau)) f hf)
          ((S.val.metric (q * (tau - H.time first))).restrictOpen U)
          (DifferentialGeometry.Geometry.Neck.metric.restrictOpen U) x ≤ epsilon) →
      (∀ x : U, ∀ t ∈ Ioo tau s, A * q < G.flow.scalar t (f x) →
        |derivWithin (fun v => G.flow.scalar v (f x)) (Iic t) t| ≤ C * G.flow.scalar t (f x) ^ 2) →
      q * (s - tau) ≤ delta →
      ∀ (J : U → (H.stage first).Carrier),
        (∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Psi x) = J x) →
      ∀ g0 : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U,
        (∀ x (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
          g0.inner x v w = q * (H.initialMetric first).inner (J x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x w)) →
      ∃ (Xi : U → H.backwardSurvivorIncomingDomain first last hle G)
        (hXi : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Xi),
        (∀ x, (Xi x).val = Psi x) ∧
        (∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Xi x).val = J x) ∧
      ∃ gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingDomain first last hle G),
        (∀ (j : Fin H.eventCount) (hj : first ≤ j.castSucc) (hjl : j.succ ≤ last),
          ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
            gflow t = (H.backwardSurvivorSlabMetric first last hle j hj hjl t).restrictOpen
              (H.backwardSurvivorIncomingDomain first last hle G)) ∧
        (∀ t ∈ Icc (H.time last) s, gflow t = H.backwardSurvivorIncomingMetric first last hle G L t) ∧
        ∃ Q : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U),
          IsSolutionOn Q (Analysis.TimeInterval.RealTimeInterval.closed 0 (q * (s - H.time first))
              (by have ht := (H.time_strictMono.monotone hle).trans_lt G.lt; positivity)) ∧ Q.metric 0 = g0 ∧
          (∀ t, Q.metric t =
            localPullMetric (scaleMetric q hq (gflow (H.time first + t / q))) Xi hXi) ∧
          ∀ (x : U) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
            ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ) ∞
              (fun z : ℝ × U => chartGramMatrix (Q.metric z.1) x z.2 i j)
              (Icc 0 (q * (s - H.time first)) ×ˢ
                (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x).baseSet) := by
  obtain ⟨epsilon, A, delta, hepsilon, hA, hdelta, hstep⟩ :=
    exists_uniform_incoming_chart_extension_step_of_standard_metric_close theta htheta htheta1 C
  refine ⟨epsilon, A, delta, hepsilon, hA, hdelta, ?_⟩
  intro H first last hle s G L hinit U Psi q hq tau hPsi htau f hf S htime hclose hbound hremaining J hbirth g0 hzero
  obtain ⟨Xi, hXi, hproj, _hanchor⟩ := hstep H first last hle s G U Psi q hq tau hPsi htau
    S htime hclose hbound hremaining
  have hbirth' : ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Xi x).val = J x := by
    intro x
    rw [hproj x]
    exact hbirth x
  exact ⟨Xi, hXi, hproj, hbirth',
    H.exists_normalized_backwardSurvivorIncoming_chart_solution first last hle G L hinit
      Xi hXi J hbirth' q hq g0 hzero⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end IncomingComparisonStepMerge
