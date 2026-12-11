module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cores
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThinBarrierTransferA
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitCenterGap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitInterfaceProps
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section
section ImageVolumeLowerSource


set_option autoImplicit false

noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Surgery.Topology Set Filter
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {Hm : FiniteVolumeHyperbolicModel.{u}} {st : ℝ} {acc : ℝ → ℝ}
  {dom : ℝ → TopologicalSpace.Opens Hm.Carrier}
  {mp : (t : ℝ) → st ≤ t → Hm.Carrier → (postStage F.observation t).Carrier}

theorem image_volume_lower (hst : 0 < st) (hD : ((∀ t (ht : st ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mp t ht) (dom t)) ∧
      (∀ t (ht : st ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : dom t => mp t ht x)) ∧
      (∀ t, st ≤ t → riemannianBallOf Hm.metric Hm.basepoint (2 * (acc t)⁻¹) ⊆ dom t) ∧
      (∀ t (ht : st ≤ t),
        let h := Hm.metric; let error := fun p : Hm.Carrier =>
          ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
            ((t⁻¹ : ℝ) • localPullInner (postMetric F.observation t) (mp t ht) p - h.inner p)).uncurryLeft;
        ∀ k : ℕ, k ≤ max K ⌈(acc t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf h Hm.basepoint (2 * (acc t)⁻¹),
            tensor0SFiberNorm h p (2 + k) (iteratedMetricCovariantDerivative h 2 error k p) < acc t) ∧
      (∀ t, st ≤ t → 0 < acc t) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → acc t < ε)))
    (t : ℝ) (ht : st ≤ t) (y : (Hm).Carrier)
    (hy : y ∈ riemannianBallOf (Hm).metric (Hm).basepoint (acc t)⁻¹)
    {R : ℝ} (hRn : R ≤ (acc t)⁻¹) (hδ : acc t ≤ 1 / 8)
    {S : Set (Hm).Carrier} (hS : IsOpen S) (hSR : S ⊆ riemannianClosedBallOf (Hm).metric y R) :
    ENNReal.ofReal (2 / 3) *
        DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) (Hm).Carrier
          (Hm).metric S ≤
      DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3)
        (postStage F.observation t).Carrier
        (scaleMetric t⁻¹ (inv_pos.mpr (hst.trans_le ht)) (postMetric F.observation t))
        (mp t ht '' S) := by
  classical
  let : MeasurableSpace (Hm).Carrier := borel _
  have : BorelSpace (Hm).Carrier := ⟨rfl⟩
  let : MeasurableSpace (postStage F.observation t).Carrier := borel _
  have : BorelSpace (postStage F.observation t).Carrier := ⟨rfl⟩
  let : MeasurableSpace (dom t) := borel _
  have : BorelSpace (dom t) := ⟨rfl⟩
  let : SigmaCompactSpace (dom t) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3) (dom t).isOpen)
  obtain ⟨hf, hinj⟩ := bufferedMap_localDiffeo hD t ht
  have hsub := closedBall_subset_buffer hD t ht y hy hRn
  have hAU : S ⊆ (dom t : Set _) := fun x hx => hD.2.2.1 t ht (hsub (hSR hx))
  have hSopen : IsOpen ((Subtype.val : dom t → _) ⁻¹' S) := hS.preimage continuous_subtype_val
  let f : dom t → (postStage F.observation t).Carrier := fun x => mp t ht x
  set gb := scaleMetric t⁻¹ (inv_pos.mpr (hst.trans_le ht)) (postMetric F.observation t)
    with hgb
  let gp := DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph gb f hf hinj
  have hmetric : ∀ (x : dom t) (v w : TangentSpace (𝓡 3) x), gp.inner x v w =
      gb.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) :=
    DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph_inner gb f hf hinj
  have h1 := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    gp gb f hf hinj hmetric hSopen.measurableSet
  have himg : f '' (Subtype.val ⁻¹' S) = mp t ht '' S := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hAU hx⟩, hx, rfl⟩
  rw [← himg, ← h1]
  have hS2 := Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    (Hm).metric (dom t) hS.measurableSet hAU
  have hcomp : ∀ x ∈ (Subtype.val ⁻¹' S : Set (dom t)), ∀ v : TangentSpace (𝓡 3) x,
      ((Hm).metric.restrictOpen (dom t)).inner x v v ≤ (8 / 7 : ℝ) * gp.inner x v v := by
    intro x hx v
    have hmd : MDifferentiableAt (𝓡 3) (𝓡 3) (mp t ht) x.val :=
      ((hD.1 t ht).mdifferentiableOn (by simp) x.val x.2).mdifferentiableAt
        ((dom t).isOpen.mem_nhds x.2)
    have hcomp : mfderiv (𝓡 3) (𝓡 3) f x =
        (mfderiv (𝓡 3) (𝓡 3) (mp t ht) x.val).comp
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : dom t → _) x) :=
      mfderiv_comp x hmd (hasMFDerivAt_subtype_val (I := 𝓡 3) (dom t) x).mdifferentiableAt
    rw [hmetric, hcomp]
    simp only [ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]
    have hlo := bufferedMap_metric_lower hst hD t ht x.val (hsub (hSR hx)) v
    have hnn := metric_inner_self_nonneg (Hm).metric x.val v
    have hδ' : (7 / 8 : ℝ) ≤ 1 - acc t := by linarith
    have h78 : (7 / 8 : ℝ) * (Hm).metric.inner x.val v v ≤ gb.inner (mp t ht x.val)
        (mfderiv (𝓡 3) (𝓡 3) (mp t ht) x.val v) (mfderiv (𝓡 3) (𝓡 3) (mp t ht) x.val v) :=
      (mul_le_mul_of_nonneg_right hδ' hnn).trans hlo
    change (Hm).metric.inner x.val v v ≤ _
    nlinarith
  have hle := DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_le_on gp
    ((Hm).metric.restrictOpen (dom t)) hSopen.measurableSet (by norm_num : (0 : ℝ) < 8 / 7) hcomp
  rw [hS2] at hle
  have hc : ENNReal.ofReal (2 / 3) * ENNReal.ofReal (Real.sqrt ((8 / 7 : ℝ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ≤ 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← _root_.ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
    rw [this]
    have hs : Real.sqrt ((8 / 7 : ℝ) ^ 3) ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      norm_num
    nlinarith [Real.sqrt_nonneg ((8 / 7 : ℝ) ^ 3)]
  calc ENNReal.ofReal (2 / 3) * _ ≤ ENNReal.ofReal (2 / 3) * (ENNReal.ofReal (Real.sqrt ((8 / 7 : ℝ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
          * _) := mul_le_mul' le_rfl hle
    _ = (ENNReal.ofReal (2 / 3) * ENNReal.ofReal (Real.sqrt ((8 / 7 : ℝ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))) * _ := by rw [mul_assoc]
    _ ≤ 1 * _ := mul_le_mul' hc le_rfl
    _ = _ := one_mul _

end DifferentialGeometry.RicciFlow.LongTime
end
end ImageVolumeLowerSource


open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Surgery.Topology Set MeasureTheory Filter
open Manifold DifferentialGeometry.RicciFlow.LongTime Function
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem vol_univ_transport {Q Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (e : Q = Q') {m : Q.Metric}
    {m' : Q'.Metric} (hm : HEq m m') (c : ℝ) (hc : 0 < c) :
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) Q.Carrier
      (scaleMetric c hc m) univ =
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) Q'.Carrier
      (scaleMetric c hc m') univ := by
  subst e
  rw [eq_of_heq hm]

theorem post_vol_univ_eq {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (O : ObservationTower P g)
    (s : RegularSlice O) :
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) (postStage O s.time).Carrier
      (scaleMetric s.time⁻¹ (inv_pos.mpr s.positive) (postMetric O s.time)) univ =
    normalizedTotalVolume s :=
  vol_univ_transport (postStage_regularSlice O s) (postMetric_regularSlice O s) _ _

theorem core_image {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (H : FiniteVolumeHyperbolicModel.{u}) (start : ℝ) (hstart : 0 < start) (α : ℝ → ℝ)
    (Ω : TopologicalSpace.Opens (ℝ × H.Carrier))
    (map : (t : ℝ) → start ≤ t → H.Carrier → (postStage F.observation t).Carrier)
    (hpos : ∀ t, start ≤ t → 0 < α t) (hdecay : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α t < ε)
    (hemb : ∀ t (ht : start ≤ t),
      IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice Ω t => map t ht x))
    (hsmooth : ∀ t (ht : start ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (map t ht) (sourceSlice Ω t))
    (hball : ∀ t, start ≤ t →
      riemannianBallOf H.metric H.basepoint (2 * (α t)⁻¹) ⊆ sourceSlice Ω t)
    (hck : ∀ t (ht : start ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α t)⁻¹⌉₊ →
      ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * (α t)⁻¹),
        Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (map t ht) k p < α t)
    (t : ℝ) (ht : start ≤ t) (hδ : α t ≤ 1 / 8) (x : H.Carrier) (D : ℝ) (hD0 : 0 ≤ D)
    (hxD : x ∈ riemannianBallOf H.metric H.basepoint D) (hD2 : D + 2 ≤ (α t)⁻¹) :
    IsOpen (map t ht '' riemannianBallOf H.metric x 2) ∧
    map t ht '' riemannianBallOf H.metric x 2 ⊆ map t ht '' (sourceSlice Ω t : Set H.Carrier) ∧
    ENNReal.ofReal (2 / 3) * DifferentialGeometry.Geometry.Measure.ballVolume H.metric x 2 ≤
      DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3)
        (postStage F.observation t).Carrier
        (scaleMetric t⁻¹ (inv_pos.mpr (hstart.trans_le ht)) (postMetric F.observation t))
        (map t ht '' riemannianBallOf H.metric x 2) := by
  have hD : ((∀ t (ht : start ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (map t ht) (sourceSlice Ω t)) ∧
      (∀ t (ht : start ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice Ω t => map t ht x)) ∧
      (∀ t, start ≤ t → riemannianBallOf H.metric H.basepoint (2 * (α t)⁻¹) ⊆ sourceSlice Ω t) ∧
      (∀ t (ht : start ≤ t),
        let h := H.metric; let error := fun p : H.Carrier =>
          ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
            ((t⁻¹ : ℝ) • localPullInner (postMetric F.observation t) (map t ht) p - h.inner p)).uncurryLeft;
        ∀ k : ℕ, k ≤ max K ⌈(α t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf h H.basepoint (2 * (α t)⁻¹),
            tensor0SFiberNorm h p (2 + k) (iteratedMetricCovariantDerivative h 2 error k p) < α t) ∧
      (∀ t, start ≤ t → 0 < α t) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α t < ε)) :=
    ⟨hsmooth, hemb, hball, fun t ht => by intro h error k hk p hp; exact hck t ht k hk p hp,
      hpos, hdecay⟩
  have hαpos := hpos t ht
  have hy : x ∈ riemannianBallOf H.metric H.basepoint (α t)⁻¹ :=
    riemannianBallOf_mono _ _ (by linarith) hxD
  have hRn : (2 : ℝ) ≤ (α t)⁻¹ := by linarith
  have hS : IsOpen (riemannianBallOf H.metric x 2) := Geometry.Metric.isOpen_riemannianBallOf _ _ _
  have hSR : riemannianBallOf H.metric x 2 ⊆ riemannianClosedBallOf H.metric x 2 :=
    fun z hz => by
      change riemannianEDistOf H.metric x z ≤ ENNReal.ofReal 2
      exact (show riemannianEDistOf H.metric x z < ENNReal.ofReal 2 from hz).le
  have hsub := closedBall_subset_buffer hD t ht x hy hRn
  have hAU : riemannianBallOf H.metric x 2 ⊆ (sourceSlice Ω t : Set H.Carrier) :=
    fun z hz => hball t ht (hsub (hSR hz))
  have himg : (fun z : sourceSlice Ω t => map t ht z) ''
      ((Subtype.val : sourceSlice Ω t → H.Carrier) ⁻¹' riemannianBallOf H.metric x 2) =
      map t ht '' riemannianBallOf H.metric x 2 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.val, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hAU hw⟩, hw, rfl⟩
  refine ⟨?_, Set.image_mono hAU, ?_⟩
  · obtain ⟨hf, -⟩ := bufferedMap_localDiffeo hD t ht
    rw [← himg]
    exact hf.isOpenMap _ (hS.preimage continuous_subtype_val)
  · exact image_volume_lower hstart hD t ht x hy hRn hδ hS hSR

theorem hvolw {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hV : NormalizedVolumeBounded Hp)
    (hMGL : ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ H : FiniteVolumeHyperbolicModel.{u}, ∃ x : H.Carrier,
      ∀ y ∈ riemannianBallOf H.metric x a, ENNReal.ofReal c ≤ DifferentialGeometry.Geometry.Measure.ballVolume H.metric y 2) :
    ∃ v V : ℝ, 0 < v ∧ 0 ≤ V ∧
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
          (∀ i, ENNReal.ofReal (v / 2) ≤ μ (A i)) ∧ μ univ ≤ ENNReal.ofReal V := by
  classical
  obtain ⟨a, c, ha, hc, hmgl⟩ := hMGL
  obtain ⟨V₀, hV0, hVs⟩ := hV
  refine ⟨4 * c / 3, V₀, by positivity, hV0.le, ?_⟩
  intro count model start α Ω map h9 hdisj
  obtain ⟨hst, hpos, -, hdecay, hsmooth, hemb, hball, hck, -⟩ := h9
  obtain ⟨Td, hTd⟩ := hdisj
  choose x hx using fun i => hmgl (model i)
  let D : Fin count → ℝ := fun i =>
    (riemannianEDistOf (model i).metric (model i).basepoint (x i)).toReal + 1
  have hD0 : ∀ i, 0 ≤ D i := fun i => by
    have := ENNReal.toReal_nonneg (a := riemannianEDistOf (model i).metric (model i).basepoint (x i))
    simp only [D]; linarith
  have hxD : ∀ i, x i ∈ riemannianBallOf (model i).metric (model i).basepoint (D i) := fun i => by
    have hne := riemannianEDistOf_ne_top (I := 𝓡 3) (model i).metric (model i).basepoint (x i)
    change riemannianEDistOf (model i).metric (model i).basepoint (x i) < ENNReal.ofReal (D i)
    simp only [D]
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hne,
      _root_.ENNReal.ofReal_one]
    exact ENNReal.lt_add_right hne one_ne_zero
  choose Tα hTα using fun i => hdecay i (D i + 3)⁻¹
    (inv_pos.mpr (by linarith [hD0 i]))
  choose Tα' hTα' using fun i => hdecay i (1 / 8) (by norm_num)
  let T₀ : ℝ := max (max Td 1) (∑ i, (|start i| + |Tα i| + |Tα' i|))
  obtain ⟨s, hs⟩ := exists_regularSlice_mem_Ioo F.observation
    (by have := le_max_right Td 1; have := le_max_left (max Td 1) (∑ i, (|start i| + |Tα i| + |Tα' i|))
        linarith) (lt_add_one T₀)
  have hsT : T₀ ≤ s.time := hs.1.le
  have hTi : ∀ i, |start i| + |Tα i| + |Tα' i| ≤ s.time := fun i =>
    (Finset.single_le_sum (f := fun i => |start i| + |Tα i| + |Tα' i|) (fun j _ => by positivity)
      (Finset.mem_univ i)).trans ((le_max_right _ _).trans hsT)
  have hi' : ∀ i, start i ≤ s.time := fun i =>
    (le_abs_self _).trans (by linarith [abs_nonneg (Tα i), abs_nonneg (Tα' i), hTi i])
  have hα1 : ∀ i, α i s.time < (D i + 3)⁻¹ := fun i =>
    hTα i _ ((le_abs_self _).trans (by linarith [abs_nonneg (start i), abs_nonneg (Tα' i), hTi i]))
  have hα8 : ∀ i, α i s.time ≤ 1 / 8 := fun i =>
    (hTα' i _ ((le_abs_self _).trans
      (by linarith [abs_nonneg (start i), abs_nonneg (Tα i), hTi i]))).le
  have hD2 : ∀ i, D i + 2 ≤ (α i s.time)⁻¹ := fun i => by
    have h := (lt_inv_comm₀ (hpos i _ (hi' i)) (by linarith [hD0 i])).mp (hα1 i)
    linarith
  have hTdle : Td ≤ s.time := (le_max_left Td 1).trans ((le_max_left _ _).trans hsT)
  have h1le : 1 ≤ s.time := (le_max_right Td 1).trans ((le_max_left _ _).trans hsT)
  have core := fun i => core_image F K (model i) (start i) (hst i) (α i) (Ω i) (map i)
    (hpos i) (hdecay i) (hemb i) (hsmooth i) (hball i) (hck i) s.time (hi' i) (hα8 i) (x i)
    (D i) (hD0 i) (hxD i) (hD2 i)
  let : MeasurableSpace (postStage F.observation s.time).Carrier := borel _
  have : BorelSpace (postStage F.observation s.time).Carrier := ⟨rfl⟩
  refine ⟨(postStage F.observation s.time).Carrier, inferInstance,
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3)
      (postStage F.observation s.time).Carrier
      (scaleMetric s.time⁻¹ (inv_pos.mpr s.positive) (postMetric F.observation s.time)),
    fun i => map i s.time (hi' i) '' riemannianBallOf (model i).metric (x i) 2, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (core i).1.measurableSet
  · intro i j hij
    exact Disjoint.mono (core i).2.1 (core j).2.1 (hTd s.time i j (hi' i) (hi' j) hTdle hij)
  · intro i
    have hself : x i ∈ riemannianBallOf (model i).metric (x i) a := by
      change riemannianEDistOf (model i).metric (x i) (x i) < ENNReal.ofReal a
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr ha
    have h1 := hx i (x i) hself
    have h2 : ENNReal.ofReal (4 * c / 3 / 2) = ENNReal.ofReal (2 / 3) * ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    rw [h2]
    exact (mul_le_mul' le_rfl h1).trans (core i).2.2
  · rw [post_vol_univ_eq F.observation s]
    exact hVs s h1le

end DifferentialGeometry.RicciFlow.LongTime
