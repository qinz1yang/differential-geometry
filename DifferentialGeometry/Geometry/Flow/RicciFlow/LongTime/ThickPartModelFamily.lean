module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HEndInitial
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CoverRegular
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EmptyThickCores
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CoverEvent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ExteriorWindowStage
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WindowMetricExtension
public import DifferentialGeometry.Analysis.ParameterSelection.GreedySelection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StepModelInst
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TimeSmoothingPatch

open DifferentialGeometry.Geometry.Curvature.CurvatureRadius

public section

section HfamPackaging

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem hfam {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (hHG03 : ∀ H : FiniteVolumeHyperbolicModel.{u}, Nonempty (HyperbolicTruncation H))
    (hR3 : EventuallyNegativeScalar F → ∃ (count : ℕ) (model : Fin count → FiniteVolumeHyperbolicModel.{u})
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
            (map i _ hj '' riemannianBallOf (model i).metric (model i).basepoint R)))
    (hR4e : ∀ (count : ℕ) (model : Fin count → FiniteVolumeHyperbolicModel.{u})
      (_Tr : ∀ i, HyperbolicTruncation (model i)) (start : Fin count → ℝ) (α : Fin count → ℝ → ℝ)
      (Ω : ∀ i, TopologicalSpace.Opens (ℝ × (model i).Carrier))
      (map : ∀ i (t : ℝ), start i ≤ t → (model i).Carrier → (postStage F.observation t).Carrier),
      (∀ i, 0 < start i) → (∀ i t, start i ≤ t → 0 < α i t) →
      (∀ i (ε : ℝ), 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α i t < ε) →
      (∀ i t (ht : start i ≤ t),
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ (map i t ht) (sourceSlice (Ω i) t)) →
      (∀ i t (ht : start i ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
        (fun x : sourceSlice (Ω i) t => map i t ht x)) →
      (∀ i t, start i ≤ t → riemannianBallOf (model i).metric (model i).basepoint
        (2 * (α i t)⁻¹) ⊆ sourceSlice (Ω i) t) →
      (∀ i t (ht : start i ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α i t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf (model i).metric (model i).basepoint (2 * (α i t)⁻¹),
          Geometry.Hyperbolic.ckErr (model i) (postMetric F.observation t) t⁻¹ (map i t ht) k p < α i t) →
      (∀ i t (_ht : start i ≤ t), ∀ x ∈ sourceSlice (Ω i) t,
        Nonempty (PersistentModelPatch F (model i) (start i) (α i)
          (sourceSlice (Ω i)) (map i) t x)) →
      (∀ w : ℝ, 0 < w → ∀ S : LatePointSequence F, IsWThickSequence S w →
        ¬ ∀ (i : Fin count) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : start i ≤ (S.slices j).time,
          S.point j ∉ sliceCast (S.slices j) ''
            (map i _ hj '' riemannianBallOf (model i).metric (model i).basepoint R)) →
      ∃ w0 : ℝ, 0 < w0 ∧ ∀ w : ℝ, 0 < w → ∃ T : ℝ, ∀ (t : ℝ) (ht0 : 0 < t), T ≤ t →
        t ∈ F.observation.eventTimes → ∀ w' : ℝ, w ≤ w' → w' ≤ w0 →
          ∀ (p : (postStage F.observation t).Carrier) (r : ℝ), 0 < r →
            curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr ht0) (postMetric F.observation t)) p =
              ENNReal.ofReal r →
            ENNReal.ofReal (w' * r ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr ht0) (postMetric F.observation t)) p r →
            ∃ (i : Fin count) (hi : start i ≤ t),
              p ∈ map i t hi '' riemannianBallOf (model i).metric (model i).basepoint w'⁻¹) :
    EventuallyNegativeScalar F → ∃ (count : ℕ) (model : Fin count → FiniteVolumeHyperbolicModel.{u})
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
      (∃ w0 : ℝ, 0 < w0 ∧ ∀ w : ℝ, 0 < w → ∃ T : ℝ, ∀ t, T ≤ t → ∀ (ht0 : 0 < t) (w' : ℝ),
        w ≤ w' → w' ≤ w0 →
          ∀ (p : (postStage F.observation t).Carrier) (r : ℝ), 0 < r →
            curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr ht0) (postMetric F.observation t)) p =
              ENNReal.ofReal r →
            ENNReal.ofReal (w' * r ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr ht0) (postMetric F.observation t)) p r →
            ∃ (i : Fin count) (hi : start i ≤ t),
              p ∈ map i t hi '' riemannianBallOf (model i).metric (model i).basepoint w'⁻¹) := by
  intro hneg
  obtain ⟨count, model, start, α, Ω, map, hstart, hpos, hanti, hdecay, hsmooth, hemb, hball, hck,
    hpatch, hdisj, hDone⟩ := hR3 hneg
  let Tr : ∀ i, HyperbolicTruncation (model i) := fun i => Classical.choice (hHG03 (model i))
  obtain ⟨w1, hw1, hreg⟩ := cover_regular F K count model Tr start α Ω map hstart hpos hdecay
    hsmooth hemb hball hck hDone
  obtain ⟨w2, hw2, hev⟩ := hR4e count model Tr start α Ω map hstart hpos hdecay hsmooth hemb hball
    hck hpatch hDone
  refine ⟨count, model, start, α, Ω, map, hstart, hpos, hanti, hdecay, hsmooth, hemb, hball, hck,
    hpatch, hdisj, min w1 w2, lt_min hw1 hw2, fun w hw => ?_⟩
  obtain ⟨T1, hT1⟩ := hreg w hw
  obtain ⟨T2, hT2⟩ := hev w hw
  refine ⟨max T1 T2, fun t hT ht0 w' hww' hw'0 p r hr hcr hth => ?_⟩
  by_cases hevt : t ∈ F.observation.eventTimes
  · exact hT2 t ht0 ((le_max_right _ _).trans hT) hevt w' hww' (hw'0.trans (min_le_right _ _))
      p r hr hcr hth
  · obtain ⟨s, rfl⟩ := regularSlice_exists_of_not_eventTime F.observation t ht0 hevt
    exact hT1 s ((le_max_left _ _).trans hT) w' hww' (hw'0.trans (min_le_left _ _)) p r hr hcr hth

end DifferentialGeometry.RicciFlow.LongTime
end
end HfamPackaging

section HlimEvent

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology Set Filter Topology
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem patch_right_limit {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {H : FiniteVolumeHyperbolicModel.{u}} {T₀ : ℝ}
    {α : ℝ → ℝ} {domain : ℝ → TopologicalSpace.Opens H.Carrier}
    {f : (t : ℝ) → T₀ ≤ t → H.Carrier → (postStage F.observation t).Carrier} {a : ℝ}
    {y : H.Carrier} (p : PersistentModelPatch F H T₀ α domain f a y) (hTa : T₀ ≤ a)
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (hQa : postStage F.observation a = Q) (q : Q.Carrier)
    (ts : ℕ → ℝ) (xs : ℕ → H.Carrier) (hts : Tendsto ts atTop (𝓝 a))
    (hxs : Tendsto xs atTop (𝓝 y)) (hta : ∀ n, a ≤ ts n) (hT : ∀ n, T₀ ≤ ts n)
    (hQ : ∀ n, postStage F.observation (ts n) = Q)
    (heq : ∀ n, cast (congrArg (fun Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} => Q.Carrier) (hQ n))
      (f (ts n) (hT n) (xs n)) = q) :
    cast (congrArg (fun Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} => Q.Carrier) hQa) (f a hTa y) = q := by
  set Hn := (F.tower.history p.n).toHistory with hHn
  have haI : a ∈ Ioo p.a p.b := ⟨p.before, p.after⟩
  set ta := patchTime p haI with hta_def
  set k := Hn.activeStage ta with hk
  obtain ⟨δ, hδ, hconst⟩ := exists_right_const_activeStage Hn ta.2.1 ta.2.2
  have hk1 : p.first ≤ k := (p.stages ta haI).1
  have hk2 : k ≤ p.last := (p.stages ta haI).2
  let Φ : ℝ × H.Carrier → (Hn.stage k).Carrier := fun z =>
    backwardSurvivorContinuousMap Hn p.first p.last p.ordered k hk1 hk2 (p.map z)
  have hΦ : ∀ (t : ℝ) (ht : t ∈ Ioo p.a p.b) (hTt : T₀ ≤ t), a ≤ t → t < a + δ →
      ∀ x ∈ p.neighborhood, HEq (Φ (t, x)) (f t hTt x) := by
    intro t ht hTt hat htδ x hx
    have hact : Hn.activeStage (patchTime p ht) = k :=
      hconst t (patchTime p ht).2.1 (patchTime p ht).2.2 hat htδ
    exact (DifferentialGeometry.RicciFlow.LongTime.survivorMap_heq_of_eq Hn p.first p.last p.ordered hact.symm hk1 hk2 _ _ _).trans
      (p.agrees (patchTime p ht) ht hTt x hx)
  have hU : Ioo p.a p.b ×ˢ (p.neighborhood : Set H.Carrier) ∈ 𝓝 (a, y) :=
    prod_mem_nhds (Ioo_mem_nhds p.before p.after)
      (p.neighborhood.isOpen.mem_nhds p.mem_neighborhood)
  have hmapc : ContinuousAt p.map (a, y) := p.smooth.continuousOn.continuousAt hU
  have hΦc : ContinuousAt Φ (a, y) :=
    (backwardSurvivorContinuousMap Hn p.first p.last p.ordered k hk1 hk2).continuous.continuousAt.comp hmapc
  have hlimΦ : Tendsto (fun n => Φ (ts n, xs n)) atTop (𝓝 (Φ (a, y))) :=
    hΦc.tendsto.comp (hts.prodMk_nhds hxs)
  have hstage : Hn.stage k = Q :=
    (postStage_eq_stage_active F.observation p.n ta).symm.trans hQa
  set q' : (Hn.stage k).Carrier :=
    cast (congrArg (fun Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} => Q.Carrier) hstage.symm) q with hq'
  have hev : ∀ᶠ n in atTop, q' = Φ (ts n, xs n) := by
    have h1 : ∀ᶠ n in atTop, ts n ∈ Ioo p.a p.b := hts (Ioo_mem_nhds p.before p.after)
    have h2 : ∀ᶠ n in atTop, ts n < a + δ := hts (Iio_mem_nhds (by linarith))
    have h3 : ∀ᶠ n in atTop, xs n ∈ p.neighborhood :=
      hxs (p.neighborhood.isOpen.mem_nhds p.mem_neighborhood)
    filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
    apply eq_of_heq
    refine (cast_heq _ q).trans ?_
    refine (heq_of_eq (heq n)).symm.trans ?_
    exact (cast_heq _ _).trans (hΦ (ts n) hn1 (hT n) (hta n) hn2 (xs n) hn3).symm
  have hfin : Φ (a, y) = q' :=
    tendsto_nhds_unique hlimΦ ((tendsto_const_nhds (x := q')).congr' hev)
  have hΦa := hΦ a haI hTa le_rfl (by linarith) y p.mem_neighborhood
  apply eq_of_heq
  exact (cast_heq _ _).trans (hΦa.symm.trans ((heq_of_eq hfin).trans (cast_heq _ q)))

theorem hlim {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (count : ℕ)
    (model : Fin count → FiniteVolumeHyperbolicModel.{u})
    (start : Fin count → ℝ) (α : Fin count → ℝ → ℝ)
    (Ω : ∀ i, TopologicalSpace.Opens (ℝ × (model i).Carrier))
    (map : ∀ i (t : ℝ), start i ≤ t → (model i).Carrier → (postStage F.observation t).Carrier)
    (hpos : ∀ i t, start i ≤ t → 0 < α i t)
    (hball : ∀ i t, start i ≤ t → riemannianBallOf (model i).metric (model i).basepoint
      (2 * (α i t)⁻¹) ⊆ sourceSlice (Ω i) t)
    (hpatch : ∀ i t (_ht : start i ≤ t), ∀ x ∈ sourceSlice (Ω i) t,
      Nonempty (PersistentModelPatch F (model i) (start i) (α i)
        (sourceSlice (Ω i)) (map i) t x)) :
    ∀ (i : Fin count) (a : ℝ) (ha : start i ≤ a) (Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
      (hQa : postStage F.observation a = Q) (N : ℝ), N + 1 < (α i a)⁻¹ → ∀ q : Q.Carrier,
      (∀ δ : ℝ, 0 < δ → ∃ (t : ℝ) (ht : start i ≤ t) (hQt : postStage F.observation t = Q),
        a < t ∧ t ≤ a + δ ∧ ∃ y ∈ riemannianBallOf (model i).metric (model i).basepoint N,
          cast (congrArg (fun Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} => Q.Carrier) hQt) (map i t ht y) = q) →
      ∃ y ∈ riemannianBallOf (model i).metric (model i).basepoint (N + 1),
        cast (congrArg (fun Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} => Q.Carrier) hQa) (map i a ha y) = q := by
  intro i a ha Q hQa N hN q hseq
  choose t ht hQt hat htδ y hy hyq using
    fun n : ℕ => hseq (1 / ((n : ℝ) + 1)) (by positivity)
  have hK := RiemannianMetricComplete.closedEBall_isCompact (I := 𝓡 3) (model i).complete
    (model i).basepoint N
  have hyK : ∀ n, y n ∈ {x : (model i).Carrier |
      riemannianEDistOf (I := 𝓡 3) (model i).metric (model i).basepoint x ≤ ENNReal.ofReal N} :=
    fun n => show riemannianEDistOf (I := 𝓡 3) (model i).metric (model i).basepoint (y n) ≤
        ENNReal.ofReal N from le_of_lt (hy n : riemannianEDistOf (I := 𝓡 3) (model i).metric
          (model i).basepoint (y n) < ENNReal.ofReal N)
  obtain ⟨z, hzK, φ, hφ, hlimz⟩ := hK.tendsto_subseq hyK
  have hN0 : 0 < N := by
    have h0 : (0 : ℝ≥0∞) < ENNReal.ofReal N := lt_of_le_of_lt zero_le
      (hy 0 : riemannianEDistOf (I := 𝓡 3) (model i).metric (model i).basepoint
        (y 0) < ENNReal.ofReal N)
    exact ENNReal.ofReal_pos.mp h0
  have hz1 : z ∈ riemannianBallOf (model i).metric (model i).basepoint (N + 1) :=
    lt_of_le_of_lt (hzK : riemannianEDistOf (I := 𝓡 3) (model i).metric (model i).basepoint z ≤
      ENNReal.ofReal N) ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  have hαpos := hpos i a ha
  have hzS : z ∈ sourceSlice (Ω i) a := hball i a ha
    (DifferentialGeometry.riemannianBallOf_mono _ _ (by have := inv_pos.mpr hαpos; linarith) hz1)
  have hδ0 : Tendsto (fun n => a + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 a) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    simpa using (tendsto_const_nhds (x := a)).add h
  have hts : Tendsto (fun n => t (φ n)) atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ0
      (fun n => (hat (φ n)).le) (fun n => htδ (φ n))
  exact ⟨z, hz1, patch_right_limit (hpatch i a ha z hzS).some ha hQa q
    (fun n => t (φ n)) (fun n => y (φ n)) hts hlimz (fun n => (hat (φ n)).le)
    (fun n => ht (φ n)) (fun n => hQt (φ n)) (fun n => hyq (φ n))⟩

theorem cover_event {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K count : ℕ)
    (model : Fin count → FiniteVolumeHyperbolicModel.{u}) (Tr : ∀ i, HyperbolicTruncation (model i))
    (start : Fin count → ℝ) (α : Fin count → ℝ → ℝ)
    (Ω : ∀ i, TopologicalSpace.Opens (ℝ × (model i).Carrier))
    (map : ∀ i (t : ℝ), start i ≤ t → (model i).Carrier → (postStage F.observation t).Carrier)
    (hstart : ∀ i, 0 < start i) (hpos : ∀ i t, start i ≤ t → 0 < α i t)
    (hdecay : ∀ i (ε : ℝ), 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α i t < ε)
    (hsmooth : ∀ i t (ht : start i ≤ t),
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (map i t ht) (sourceSlice (Ω i) t))
    (hemb : ∀ i t (ht : start i ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
      (fun x : sourceSlice (Ω i) t => map i t ht x))
    (hball : ∀ i t, start i ≤ t → riemannianBallOf (model i).metric (model i).basepoint
      (2 * (α i t)⁻¹) ⊆ sourceSlice (Ω i) t)
    (hck : ∀ i t (ht : start i ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α i t)⁻¹⌉₊ →
      ∀ p ∈ riemannianBallOf (model i).metric (model i).basepoint (2 * (α i t)⁻¹),
        Geometry.Hyperbolic.ckErr (model i) (postMetric F.observation t) t⁻¹ (map i t ht) k p < α i t)
    (hpatch : ∀ i t (_ht : start i ≤ t), ∀ x ∈ sourceSlice (Ω i) t,
      Nonempty (PersistentModelPatch F (model i) (start i) (α i)
        (sourceSlice (Ω i)) (map i) t x))
    (hDone : ∀ w : ℝ, 0 < w → ∀ S : LatePointSequence F, IsWThickSequence S w →
      ¬ ∀ (i : Fin count) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : start i ≤ (S.slices j).time,
        S.point j ∉ sliceCast (S.slices j) ''
          (map i _ hj '' riemannianBallOf (model i).metric (model i).basepoint R)) :
    ∃ w0 : ℝ, 0 < w0 ∧ ∀ w : ℝ, 0 < w → ∃ T : ℝ, ∀ (t : ℝ) (ht0 : 0 < t), T ≤ t →
      t ∈ F.observation.eventTimes → ∀ w' : ℝ, w ≤ w' → w' ≤ w0 →
        ∀ (p : (postStage F.observation t).Carrier) (r : ℝ), 0 < r →
          curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr ht0) (postMetric F.observation t)) p =
            ENNReal.ofReal r →
          ENNReal.ofReal (w' * r ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr ht0) (postMetric F.observation t)) p r →
          ∃ (i : Fin count) (hi : start i ≤ t),
            p ∈ map i t hi '' riemannianBallOf (model i).metric (model i).basepoint w'⁻¹ :=
  cover_event_of_lim F K count model Tr start α Ω map hstart hpos hdecay hsmooth hemb hball
    hck hDone (hlim F count model start α Ω map hpos hball hpatch)

end DifferentialGeometry.RicciFlow.LongTime
end
end HlimEvent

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

theorem old_thin {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (hHG03 : ∀ H : FiniteVolumeHyperbolicModel.{u}, Nonempty (HyperbolicTruncation H))
    (wstar : ℝ) (hw : 0 < wstar)
    (count : ℕ) (model : Fin count → FiniteVolumeHyperbolicModel.{u})
    (start : Fin count → ℝ) (α : Fin count → ℝ → ℝ)
    (Ω : ∀ i, TopologicalSpace.Opens (ℝ × (model i).Carrier))
    (map : ∀ i (t : ℝ), start i ≤ t → (model i).Carrier → (postStage F.observation t).Carrier)
    (h9 :       (∀ i, 0 < start i) ∧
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
          (sourceSlice (Ω i)) (map i) t x))) :
    ∃ R0 : Fin count → ℝ, ∀ Rold : Fin count → ℝ, (∀ i, R0 i ≤ Rold i) →
        (∃ L : Fin count → ℝ, (∀ i', 0 < L i') ∧ ∃ Tb : ℝ,
      ∀ (i' : Fin count) (t : ℝ) (ht0 : 0 < t) (hi : start i' ≤ t), Tb ≤ t →
        ∀ q ∈ riemannianBallOf (model i').metric (model i').basepoint (Rold i') \
            riemannianBallOf (model i').metric (model i').basepoint (Rold i' - L i'),
          ∀ r : ℝ, 0 < r →
            curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr ht0) (postMetric F.observation t)) (map i' t hi q) =
              ENNReal.ofReal r →
            DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr ht0) (postMetric F.observation t)) (map i' t hi q) r <
              ENNReal.ofReal (wstar * r ^ 3)) := by
  obtain ⟨hst, hpos, -, hdecay, hsmooth, hemb, hball, hck, -⟩ := h9
  have key := fun i => thick_transfer F K (model i) (Classical.choice (hHG03 (model i)))
    (start i) (hst i) (α i) (Ω i) (map i) (hpos i) (hdecay i) (hemb i) (hsmooth i) (hball i) (hck i)
  choose w0 hw0 T hT using key
  obtain ⟨w', hw'0, hw'le, hw'w⟩ : ∃ w' : Fin count → ℝ, (∀ i, 0 < w' i) ∧ (∀ i, w' i ≤ w0 i) ∧
      ∀ i, w' i ≤ wstar :=
    ⟨fun i => min wstar (w0 i), fun i => lt_min hw (hw0 i), fun i => min_le_right _ _,
      fun i => min_le_left _ _⟩
  refine ⟨fun i => (w' i)⁻¹ + 1, fun Rold hR => ?_⟩
  have hRi : ∀ i, (w' i)⁻¹ + 1 ≤ Rold i := hR
  have hRpos : ∀ i, 0 < Rold i := fun i => by
    have := inv_pos.mpr (hw'0 i); linarith [hRi i]
  choose Ta hTa using fun i => hdecay i (Rold i)⁻¹ (inv_pos.mpr (hRpos i))
  refine ⟨fun _ => 1, fun _ => one_pos, ∑ i, max (|T i|) (|Ta i|), ?_⟩
  intro i t ht0 hi hTb q hq r hr hcr
  have hle : max (|T i|) (|Ta i|) ≤ t :=
    (Finset.single_le_sum (f := fun j => max (|T j|) (|Ta j|))
      (fun j _ => (abs_nonneg (T j)).trans (le_max_left _ _))
      (Finset.mem_univ i)).trans hTb
  have hTi : T i ≤ t := ((le_abs_self _).trans (le_max_left _ _)).trans hle
  have hTai : Ta i ≤ t := ((le_abs_self _).trans (le_max_right _ _)).trans hle
  have hRα : Rold i < (α i t)⁻¹ := (lt_inv_comm₀ (hpos i t hi) (hRpos i)).mp (hTa i t hTai)
  have hq1 : q ∈ riemannianBallOf (model i).metric (model i).basepoint (α i t)⁻¹ :=
    DifferentialGeometry.riemannianBallOf_mono _ _ hRα.le hq.1
  by_contra hcon
  have hth := (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hw'w i)
    (by positivity : (0 : ℝ) ≤ r ^ 3))).trans (not_lt.mp hcon)
  have hmem := hT i t hi hTi (w' i) (hw'0 i) (hw'le i) q hq1 r hr hcr hth
  have hle2 : (w' i)⁻¹ ≤ Rold i - 1 := by linarith [hRi i]
  exact hq.2 (DifferentialGeometry.riemannianBallOf_mono _ _ hle2 hmem)

theorem exists_disjoint_family_of_steps {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hHG03 : ∀ H : FiniteVolumeHyperbolicModel.{u}, Nonempty (HyperbolicTruncation H))
    (hone : ∀ wstar : ℝ, 0 < wstar →
    ∀ (old : ℕ) (Hold : Fin old → FiniteVolumeHyperbolicModel.{u}) (sold : Fin old → ℝ)
      (mold : ∀ i (t : ℝ), sold i ≤ t → (Hold i).Carrier → (postStage F.observation t).Carrier)
      (Rold : Fin old → ℝ) (H : FiniteVolumeHyperbolicModel.{u}) (S : LatePointSequence F),
      IsWThickSequence S wstar → PointedSmoothConverges S H → (∀ (i : Fin old) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : sold i ≤ (S.slices j).time,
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
      ∀ (L : Fin old → ℝ), (∀ i', 0 < L i') → ∃ J0 : ℕ, ∀ i : ℕ, J0 ≤ i → ∀ T : ℝ, T = (S.slices i).time → ∀ hT : 0 < T,
        ∀ θ : ℝ → ℝ, (∀ s, θ s ∈ Icc (0 : ℝ) 1) → (∀ s, s ≤ 7 / 4 → θ s = 0) →
        (∀ s, 15 / 8 ≤ s → θ s = 1) →
        ∀ (f : (j : ℕ) → (t : ℝ) → t ∈ Icc (2 ^ j * T) (2 ^ (j + 1) * T) →
          H.Carrier → (postStage F.observation t).Carrier)
        (E : ℕ → ℝ × H.Carrier → H.Carrier) (η ρ : ℕ → ℝ) (ν : ℕ → ℕ),
                  ((∀ j, 0 ≤ η j) ∧ Filter.Tendsto η Filter.atTop (nhds 0) ∧ Monotone ρ ∧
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
      ∀ (L : Fin count → ℝ), (∀ i', 0 < L i') → ∃ J0 : ℕ, ∀ i : ℕ, J0 ≤ i → ∀ T : ℝ, T = (S.slices i).time → ∀ hT : 0 < T,
        ∀ θ : ℝ → ℝ, (∀ s, θ s ∈ Icc (0 : ℝ) 1) → (∀ s, s ≤ 7 / 4 → θ s = 0) →
        (∀ s, 15 / 8 ≤ s → θ s = 1) →
        ∀ (f : (j : ℕ) → (t : ℝ) → t ∈ Icc (2 ^ j * T) (2 ^ (j + 1) * T) →
          H.Carrier → (postStage F.observation t).Carrier)
        (E : ℕ → ℝ × H.Carrier → H.Carrier) (η ρ : ℕ → ℝ) (ν : ℕ → ℕ),
                  ((∀ j, 0 ≤ η j) ∧ Filter.Tendsto η Filter.atTop (nhds 0) ∧ Monotone ρ ∧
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
        (∀ i t, start i ≤ t → (sourceSlice (Ω i) t : Set (model i).Carrier) ⊆
          riemannianBallOf (model i).metric (model i).basepoint (2 * (α i t)⁻¹)) →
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
            (∀ t, sH ≤ t → (sourceSlice Ωn t : Set H.Carrier) ⊆
              riemannianBallOf H.metric H.basepoint (2 * (αn t)⁻¹)) ∧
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
            (∀ t, y.2.1 ≤ t → (sourceSlice y.2.2.2.1 t : Set y.1.Carrier) ⊆
              riemannianBallOf y.1.metric y.1.basepoint (2 * (y.2.2.1 t)⁻¹))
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
  have family_properties (n : ℕ) (fam : Fin n → Y) (hg : good n fam) :
      (∀ i, 0 < (fam i).2.1) ∧
      (∀ i t, (fam i).2.1 ≤ t → 0 < (fam i).2.2.1 t) ∧
      (∀ i, AntitoneOn (fam i).2.2.1 (Ici (fam i).2.1)) ∧
      (∀ i (ε : ℝ), 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → (fam i).2.2.1 t < ε) ∧
      (∀ i t (ht : (fam i).2.1 ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞
        ((fam i).2.2.2.2 t ht) (sourceSlice (fam i).2.2.2.1 t)) ∧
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
          (sourceSlice (fam i).2.2.2.1) (fam i).2.2.2.2 t x)) :=
    ⟨fun i => (hg.1 i).1, fun i => (hg.1 i).2.1, fun i => (hg.1 i).2.2.1,
      fun i => (hg.1 i).2.2.2.1, fun i => (hg.1 i).2.2.2.2.1,
      fun i => (hg.1 i).2.2.2.2.2.1, fun i => (hg.1 i).2.2.2.2.2.2.1,
      fun i => (hg.1 i).2.2.2.2.2.2.2.1, fun i => (hg.1 i).2.2.2.2.2.2.2.2.1⟩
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
    obtain ⟨R0, hR0⟩ := hstep w hw n (fun i => (fam i).1) (fun i => (fam i).2.1) (fun i => (fam i).2.2.1)
      (fun i => (fam i).2.2.2.1) (fun i => (fam i).2.2.2.2) (family_properties n fam hg)
      (fun i => (hg.1 i).2.2.2.2.2.2.2.2.2) (disj n fam hg)
    obtain ⟨Rth, hRth⟩ := old_thin F K hHG03 w hw n (fun i => (fam i).1) (fun i => (fam i).2.1)
      (fun i => (fam i).2.2.1) (fun i => (fam i).2.2.2.1) (fun i => (fam i).2.2.2.2) (family_properties n fam hg)
    have hthin := hRth (fun i => max (R0 i) (Rth i)) (fun i => le_max_right _ _)
    obtain ⟨H, sH, hsH, αH, ΩH, mapH, c1, c2, c3, c4, c5, c6, c7, c8, c9, cesc⟩ :=
      exists_new_model_inst F K Hp hdec hneg hHG03 hextract w hw n (fun i => (fam i).1)
        (fun i => (fam i).2.1) (fun i => (fam i).2.2.2.2) (fun i => max (R0 i) (Rth i))
        (fun H S hW hPSC hESC hMIN => hone w hw n (fun i => (fam i).1) (fun i => (fam i).2.1)
          (fun i => (fam i).2.2.2.2) (fun i => max (R0 i) (Rth i)) H S hW hPSC hESC hMIN hthin
          (hDold w hw n (fun i => (fam i).1) (fun i => (fam i).2.1) (fun i => (fam i).2.2.1)
            (fun i => (fam i).2.2.2.1) (fun i => (fam i).2.2.2.2) (family_properties n fam hg)
            (fun i => max (R0 i) (Rth i)) H S hW))
        ⟨S, hS, hesc⟩
    obtain ⟨αn, Ωn, n1, n2, n3, n4, n5, n6, n7, n8, n9, Td, hTd⟩ :=
      hR0 H sH hsH αH ΩH mapH ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ (fun i => by
        obtain ⟨T', hT'⟩ := cesc i
        exact ⟨T', fun t hn hi hT hmem => hT' t hn hi hT
          (Set.image_mono (DifferentialGeometry.riemannianBallOf_mono _ _ (le_max_left _ _)) hmem)⟩)
    refine ⟨⟨H, sH, αn, Ωn, mapH⟩, fun i => ?_, fun i j hij => ?_⟩
    · induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact ⟨hsH, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩
      | cast j => rw [Fin.snoc_castSucc]; exact hg.1 j
    · induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j =>
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact ⟨Td, fun t h h' hT => (hTd t j h' h hT).symm⟩
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact ⟨Td, fun t h h' hT => hTd t i h h' hT⟩
        | cast j =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hg.2 i j (fun h => hij (congrArg Fin.castSucc h))
  obtain ⟨n, fam, hg, hDn, -⟩ := greedy_select_card_le good Done hv0 hV0
    (fun n fam hg => hvol n (fun i => (fam i).1) (fun i => (fam i).2.1) (fun i => (fam i).2.2.1)
      (fun i => (fam i).2.2.2.1) (fun i => (fam i).2.2.2.2) (family_properties n fam hg) (disj n fam hg))
    ⟨fun i => i.elim0, fun i => i.elim0⟩ hstep'
  exact ⟨n, fun i => (fam i).1, fun i => (fam i).2.1, fun i => (fam i).2.2.1, fun i => (fam i).2.2.2.1,
    fun i => (fam i).2.2.2.2, fun i => (hg.1 i).1, fun i => (hg.1 i).2.1, fun i => (hg.1 i).2.2.1,
    fun i => (hg.1 i).2.2.2.1, fun i => (hg.1 i).2.2.2.2.1, fun i => (hg.1 i).2.2.2.2.2.1,
    fun i => (hg.1 i).2.2.2.2.2.2.1, fun i => (hg.1 i).2.2.2.2.2.2.2.1, fun i => (hg.1 i).2.2.2.2.2.2.2.2.1,
    disj n fam hg, hDn⟩

theorem exists_thickPartModelFamily_of_eventuallyNegativeScalar_with_four_mul_radius {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hHG03 : ∀ H : FiniteVolumeHyperbolicModel.{u}, Nonempty (HyperbolicTruncation H))
    (hone : ∀ wstar : ℝ, 0 < wstar →
    ∀ (old : ℕ) (Hold : Fin old → FiniteVolumeHyperbolicModel.{u}) (sold : Fin old → ℝ)
      (mold : ∀ i (t : ℝ), sold i ≤ t → (Hold i).Carrier → (postStage F.observation t).Carrier)
      (Rold : Fin old → ℝ) (H : FiniteVolumeHyperbolicModel.{u}) (S : LatePointSequence F),
      IsWThickSequence S wstar → PointedSmoothConverges S H → (∀ (i : Fin old) (R : ℝ), ∃ J : ℕ, ∀ j, J ≤ j → ∀ hj : sold i ≤ (S.slices j).time,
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
      ∀ (L : Fin old → ℝ), (∀ i', 0 < L i') → ∃ J0 : ℕ, ∀ i : ℕ, J0 ≤ i → ∀ T : ℝ, T = (S.slices i).time → ∀ hT : 0 < T,
        ∀ θ : ℝ → ℝ, (∀ s, θ s ∈ Icc (0 : ℝ) 1) → (∀ s, s ≤ 7 / 4 → θ s = 0) →
        (∀ s, 15 / 8 ≤ s → θ s = 1) →
        ∀ (f : (j : ℕ) → (t : ℝ) → t ∈ Icc (2 ^ j * T) (2 ^ (j + 1) * T) →
          H.Carrier → (postStage F.observation t).Carrier)
        (E : ℕ → ℝ × H.Carrier → H.Carrier) (η ρ : ℕ → ℝ) (ν : ℕ → ℕ),
                  ((∀ j, 0 ≤ η j) ∧ Filter.Tendsto η Filter.atTop (nhds 0) ∧ Monotone ρ ∧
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
      ∀ (L : Fin count → ℝ), (∀ i', 0 < L i') → ∃ J0 : ℕ, ∀ i : ℕ, J0 ≤ i → ∀ T : ℝ, T = (S.slices i).time → ∀ hT : 0 < T,
        ∀ θ : ℝ → ℝ, (∀ s, θ s ∈ Icc (0 : ℝ) 1) → (∀ s, s ≤ 7 / 4 → θ s = 0) →
        (∀ s, 15 / 8 ≤ s → θ s = 1) →
        ∀ (f : (j : ℕ) → (t : ℝ) → t ∈ Icc (2 ^ j * T) (2 ^ (j + 1) * T) →
          H.Carrier → (postStage F.observation t).Carrier)
        (E : ℕ → ℝ × H.Carrier → H.Carrier) (η ρ : ℕ → ℝ) (ν : ℕ → ℕ),
                  ((∀ j, 0 ≤ η j) ∧ Filter.Tendsto η Filter.atTop (nhds 0) ∧ Monotone ρ ∧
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
    (hextract : ∀ hneg : EventuallyNegativeScalar F, ∀ w : ℝ,
      ThickSequenceHasHyperbolicSubsequence Hp hdec hneg w)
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
        (∀ i t, start i ≤ t → (sourceSlice (Ω i) t : Set (model i).Carrier) ⊆
          riemannianBallOf (model i).metric (model i).basepoint (2 * (α i t)⁻¹)) →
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
            (∀ t, sH ≤ t → (sourceSlice Ωn t : Set H.Carrier) ⊆
              riemannianBallOf H.metric H.basepoint (2 * (αn t)⁻¹)) ∧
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
    EventuallyNegativeScalar F → ∃ (count : ℕ) (model : Fin count → FiniteVolumeHyperbolicModel.{u})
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
      (∃ w0 : ℝ, 0 < w0 ∧ ∀ w : ℝ, 0 < w → ∃ T : ℝ, ∀ t, T ≤ t → ∀ (ht0 : 0 < t) (w' : ℝ),
        w ≤ w' → w' ≤ w0 →
          ∀ (p : (postStage F.observation t).Carrier) (r : ℝ), 0 < r →
            curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr ht0) (postMetric F.observation t)) p =
              ENNReal.ofReal r →
            ENNReal.ofReal (w' * r ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr ht0) (postMetric F.observation t)) p r →
            ∃ (i : Fin count) (hi : start i ≤ t),
              p ∈ map i t hi '' riemannianBallOf (model i).metric (model i).basepoint w'⁻¹) :=
  hfam F K hHG03 (fun hneg => exists_disjoint_family_of_steps F K Hp hdec hneg hHG03 hone hDold
    (hextract hneg) hstep hvolw) (cover_event F K)

end DifferentialGeometry.RicciFlow.LongTime
