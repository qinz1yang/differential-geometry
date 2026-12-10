module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import DifferentialGeometry.Analysis.Integration.ImproperIntegral
public import DifferentialGeometry.Topology.Manifold.FiberHeightCoordinate
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Noetherian.Basic
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.IntermediateValue
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HX : Type*} [TopologicalSpace HX] {J : ModelWithCorners ℝ F HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

def openSubgraphWeight (f : X × ℝ → ℝ) (c : ℝ) (z : X × ℝ) : ℝ :=
  1 + Real.smoothTransition (z.2 - c) / f z

def openSubgraphHeight (f : X × ℝ → ℝ) (c : ℝ) (z : X × ℝ) : ℝ :=
  c + ∫ s in c..z.2, openSubgraphWeight f c (z.1, s)

omit [TopologicalSpace X] in
theorem openSubgraphHeight_of_le (f : X × ℝ → ℝ) {c : ℝ} {z : X × ℝ} (hz : z.2 ≤ c) :
    openSubgraphHeight f c z = z.2 := by
  have hEq : EqOn (fun s => openSubgraphWeight f c (z.1, s)) (fun _ => (1 : ℝ)) (uIcc c z.2) := by
    intro s hs
    rw [uIcc_of_ge hz] at hs
    simp only [openSubgraphWeight]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith [hs.2]), zero_div, add_zero]
  rw [openSubgraphHeight, intervalIntegral.integral_congr hEq, intervalIntegral.integral_const,
    smul_eq_mul, mul_one]
  ring

omit [TopologicalSpace X] in
theorem openSubgraphWeight_one_le {h : X → ℝ} {f : X × ℝ → ℝ}
    (hfsupp : f.support = {z | z.2 < h z.1}) (hfnn : ∀ z, 0 ≤ f z) (c : ℝ) {z : X × ℝ}
    (hz : z.2 < h z.1) : 1 ≤ openSubgraphWeight f c z := by
  have hf : 0 < f z := lt_of_le_of_ne (hfnn z) (Ne.symm (by
    change z ∈ f.support
    rw [hfsupp]
    exact hz))
  have : 0 ≤ Real.smoothTransition (z.2 - c) / f z :=
    div_nonneg (Real.smoothTransition.nonneg _) hf.le
  simp only [openSubgraphWeight]
  linarith

theorem contMDiffOn_openSubgraphWeight {h : X → ℝ} {f : X × ℝ → ℝ}
    (hfsupp : f.support = {z | z.2 < h z.1}) (hfsm : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f)
    (c : ℝ) :
    ContMDiffOn (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (openSubgraphWeight f c) {z | z.2 < h z.1} := by
  have hχ : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun z : X × ℝ => Real.smoothTransition (z.2 - c)) :=
    ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (contDiff_id.sub contDiff_const)).contMDiff.comp contMDiff_snd
  have hdiv := ContMDiffOn.div₀ hχ.contMDiffOn hfsm.contMDiffOn (s := {z | z.2 < h z.1})
    (fun z hz => by
      change z ∈ f.support
      rw [hfsupp]
      exact hz)
  exact contMDiffOn_const.add hdiv

theorem contMDiffOn_openSubgraphHeight [IsManifold J ∞ X] [J.Boundaryless] {h : X → ℝ}
    (hh : Continuous h) {c : ℝ} (hch : ∀ x, c < h x) {f : X × ℝ → ℝ}
    (hfsupp : f.support = {z | z.2 < h z.1}) (hfsm : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiffOn (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (openSubgraphHeight f c) {z | z.2 < h z.1} := by
  have hU : IsOpen {z : X × ℝ | z.2 < h z.1} :=
    isOpen_lt continuous_snd (hh.comp continuous_fst)
  have hint := DifferentialGeometry.Topology.Manifold.contMDiffOn_fiberIntegral (J := J) hU
    (contMDiffOn_openSubgraphWeight hfsupp hfsm c) c hU (fun z hz s hs => by
      change s < h z.1
      have hz' : z.2 < h z.1 := hz
      rcases le_total c z.2 with hcz | hcz
      · rw [uIcc_of_le hcz] at hs
        exact lt_of_le_of_lt hs.2 hz'
      · rw [uIcc_of_ge hcz] at hs
        exact lt_of_le_of_lt hs.2 (hch z.1))
  exact contMDiffOn_const.add hint

theorem hasDerivAt_openSubgraphHeight {h : X → ℝ} {f : X × ℝ → ℝ}
    (hfsupp : f.support = {z | z.2 < h z.1}) (hfsm : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f)
    {c : ℝ} (hch : ∀ x, c < h x) {z : X × ℝ} (hz : z.2 < h z.1) :
    HasDerivAt (fun s => openSubgraphHeight f c (z.1, s)) (openSubgraphWeight f c z) z.2 := by
  have hwc : ContinuousOn (fun s => openSubgraphWeight f c (z.1, s)) (Iio (h z.1)) :=
    (contMDiffOn_openSubgraphWeight hfsupp hfsm c).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun s hs => hs)
  have hsub : uIcc c z.2 ⊆ Iio (h z.1) := by
    intro s hs
    rcases le_total c z.2 with hcz | hcz
    · rw [uIcc_of_le hcz] at hs
      exact lt_of_le_of_lt hs.2 hz
    · rw [uIcc_of_ge hcz] at hs
      exact lt_of_le_of_lt hs.2 (hch z.1)
  have hd := intervalIntegral.integral_hasDerivAt_right ((hwc.mono hsub).intervalIntegrable)
    (hwc.stronglyMeasurableAtFilter isOpen_Iio z.2 hz) (hwc.continuousAt (Iio_mem_nhds hz))
  exact hd.const_add c

theorem strictMonoOn_openSubgraphHeight {h : X → ℝ} {f : X × ℝ → ℝ}
    (hfsupp : f.support = {z | z.2 < h z.1}) (hfsm : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f)
    (hfnn : ∀ z, 0 ≤ f z) {c : ℝ} (hch : ∀ x, c < h x) (x : X) :
    StrictMonoOn (fun u => openSubgraphHeight f c (x, u)) (Iio (h x)) := by
  have hd : ∀ u ∈ Iio (h x),
      HasDerivAt (fun s => openSubgraphHeight f c (x, s)) (openSubgraphWeight f c (x, u)) u :=
    fun u hu => hasDerivAt_openSubgraphHeight (z := (x, u)) hfsupp hfsm hch hu
  refine strictMonoOn_of_deriv_pos (convex_Iio (h x)) (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    fun u hu => ?_
  rw [interior_Iio] at hu
  rw [(hd u hu).deriv]
  exact lt_of_lt_of_le zero_lt_one (openSubgraphWeight_one_le (z := (x, u)) hfsupp hfnn c hu)

theorem tendsto_openSubgraphHeight_atTop {h : X → ℝ} {c : ℝ}
    (hch : ∀ x, c < h x) {f : X × ℝ → ℝ}
    (hfsupp : f.support = {z | z.2 < h z.1})
    (hfsm : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f)
    (hfnn : ∀ z, 0 ≤ f z) (x : X) :
    Tendsto (fun u => openSubgraphHeight f c (x, u)) (𝓝[<] (h x)) atTop := by
  let H := h x
  have hcH : c < H := hch x
  let s₀ := (c + H) / 2
  have hcs₀ : c < s₀ := by dsimp only [s₀]; linarith
  have hs₀H : s₀ < H := by dsimp only [s₀]; linarith
  have hgs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => f (x, s)) :=
    hfsm.comp (contMDiff_const.prodMk contMDiff_id)
  have hg : ContDiff ℝ 1 (fun s : ℝ => f (x, s)) :=
    (contMDiff_iff_contDiff.mp hgs).of_le (by simp)
  have hpos : ∀ s < H, 0 < f (x, s) := fun s hs =>
    lt_of_le_of_ne (hfnn _) (Ne.symm (by
      change (x, s) ∈ f.support
      rw [hfsupp]
      exact hs))
  have hH : f (x, H) = 0 := by
    have : (x, H) ∉ f.support := by
      rw [hfsupp]
      exact lt_irrefl H
    exact notMem_support.mp this
  have hdiv := DifferentialGeometry.Analysis.intervalIntegral_tendsto_atTop_inv_of_contDiffOn
    hg hcH hpos hH
  have hgc : ContinuousOn (fun s => (f (x, s))⁻¹) (Iio H) :=
    (hg.continuous.continuousOn.mono (subset_univ _)).inv₀
      (fun s hs => (hpos s hs).ne')
  have hint : ∀ a b : ℝ, a < H → b < H →
      IntervalIntegrable (fun s => (f (x, s))⁻¹) volume a b := by
    intro a b ha hb
    refine (hgc.mono ?_).intervalIntegrable
    intro s hs
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at hs
      exact lt_of_le_of_lt hs.2 hb
    · rw [uIcc_of_ge hab] at hs
      exact lt_of_le_of_lt hs.2 ha
  have hshift : Tendsto (fun u => ∫ s in s₀..u, (f (x, s))⁻¹) (𝓝[<] H) atTop := by
    have hsub : Tendsto
        (fun u => (∫ s in c..u, (f (x, s))⁻¹) + (-(∫ s in c..s₀, (f (x, s))⁻¹)))
        (𝓝[<] H) atTop :=
      tendsto_atTop_add_const_right _ _ hdiv
    refine hsub.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs₀H), self_mem_nhdsWithin]
      with u hu huH
    change s₀ < u at hu
    change u < H at huH
    have h1 := hint c s₀ hcH hs₀H
    have h2 := hint s₀ u hs₀H huH
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    ring
  let κ := Real.smoothTransition (s₀ - c)
  have hκpos : 0 < κ := Real.smoothTransition.pos_of_pos (by linarith)
  have hlarge : Tendsto (fun u => c + κ * ∫ s in s₀..u, (f (x, s))⁻¹)
      (𝓝[<] H) atTop := by
    have h1 : Tendsto (fun u => κ * ∫ s in s₀..u, (f (x, s))⁻¹) (𝓝[<] H) atTop :=
      hshift.const_mul_atTop hκpos
    simpa only [add_comm] using tendsto_atTop_add_const_right _ c h1
  have hwc : ContinuousOn (fun s => openSubgraphWeight f c (x, s)) (Iio H) := by
    refine continuousOn_const.add ?_
    refine ContinuousOn.div ?_ hg.continuous.continuousOn fun s hs => (hpos s hs).ne'
    exact (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  have hintw : ∀ a b : ℝ, a < H → b < H →
      IntervalIntegrable (fun s => openSubgraphWeight f c (x, s)) volume a b := by
    intro a b ha hb
    refine (hwc.mono ?_).intervalIntegrable
    intro s hs
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at hs
      exact lt_of_le_of_lt hs.2 hb
    · rw [uIcc_of_ge hab] at hs
      exact lt_of_le_of_lt hs.2 ha
  have hbound : ∀ᶠ u in 𝓝[<] H,
      c + κ * ∫ s in s₀..u, (f (x, s))⁻¹ ≤ openSubgraphHeight f c (x, u) := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs₀H), self_mem_nhdsWithin]
      with u hs₀u huH
    change s₀ < u at hs₀u
    change u < H at huH
    have hmono : (∫ s in s₀..u, κ * (f (x, s))⁻¹) ≤
        ∫ s in s₀..u, openSubgraphWeight f c (x, s) := by
      refine intervalIntegral.integral_mono_on hs₀u.le ?_ (hintw s₀ u hs₀H huH) ?_
      · refine (hgc.mono ?_).intervalIntegrable.const_mul κ
        intro s hs
        rw [uIcc_of_le hs₀u.le] at hs
        exact lt_of_le_of_lt hs.2 huH
      · intro s hs
        have hsH : s < H := lt_of_le_of_lt hs.2 huH
        have hgs' : 0 < f (x, s) := hpos s hsH
        have hχ : κ ≤ Real.smoothTransition (s - c) :=
          Real.smoothTransition.monotone (by linarith [hs.1])
        have h1 : κ / f (x, s) ≤ Real.smoothTransition (s - c) / f (x, s) :=
          div_le_div_of_nonneg_right hχ hgs'.le
        calc
          κ * (f (x, s))⁻¹ = κ / f (x, s) := by ring
          _ ≤ Real.smoothTransition (s - c) / f (x, s) := h1
          _ ≤ openSubgraphWeight f c (x, s) := by
            rw [openSubgraphWeight]
            linarith
    have hsplit : (∫ s in c..u, openSubgraphWeight f c (x, s)) =
        (∫ s in c..s₀, openSubgraphWeight f c (x, s)) +
          ∫ s in s₀..u, openSubgraphWeight f c (x, s) :=
      (intervalIntegral.integral_add_adjacent_intervals (hintw c s₀ hcH hs₀H)
        (hintw s₀ u hs₀H huH)).symm
    have hnonneg : 0 ≤ ∫ s in c..s₀, openSubgraphWeight f c (x, s) := by
      refine intervalIntegral.integral_nonneg hcs₀.le ?_
      intro s hs
      have hsH : s < H := lt_of_le_of_lt hs.2 hs₀H
      exact le_trans zero_le_one
        (openSubgraphWeight_one_le (h := h) hfsupp hfnn c (z := (x, s)) hsH)
    calc
      c + κ * ∫ s in s₀..u, (f (x, s))⁻¹
          = c + ∫ s in s₀..u, κ * (f (x, s))⁻¹ := by
        rw [intervalIntegral.integral_const_mul]
      _ ≤ c + ∫ s in s₀..u, openSubgraphWeight f c (x, s) := by gcongr
      _ ≤ c + ∫ s in c..u, openSubgraphWeight f c (x, s) := by
        rw [hsplit]
        linarith
  exact tendsto_atTop_mono' _ hbound hlarge

theorem exists_openSubgraphHeight_eq {h : X → ℝ} {f : X × ℝ → ℝ}
    (hfsupp : f.support = {z | z.2 < h z.1}) (hfsm : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f)
    (hfnn : ∀ z, 0 ≤ f z) {c : ℝ} (hch : ∀ x, c < h x) (x : X) (v : ℝ) :
    ∃ u < h x, openSubgraphHeight f c (x, u) = v := by
  rcases le_or_gt v c with hvc | hcv
  · exact ⟨v, lt_of_le_of_lt hvc (hch x), openSubgraphHeight_of_le f (z := (x, v)) hvc⟩
  · have htop := tendsto_openSubgraphHeight_atTop (J := J) hch hfsupp hfsm hfnn x
    have hev : ∀ᶠ u in 𝓝[<] (h x),
        v < openSubgraphHeight f c (x, u) ∧ c < u ∧ u < h x := by
      filter_upwards [htop.eventually_gt_atTop v,
        nhdsWithin_le_nhds (Ioi_mem_nhds (hch x)), self_mem_nhdsWithin]
        with u hv hcu huH
      exact ⟨hv, hcu, huH⟩
    obtain ⟨u₁, hvu₁, hcu₁, hu₁H⟩ := hev.exists
    have hcont : ContinuousOn (fun u => openSubgraphHeight f c (x, u)) (Icc c u₁) := fun u hu =>
      (hasDerivAt_openSubgraphHeight (z := (x, u)) hfsupp hfsm hch
        (lt_of_le_of_lt hu.2 hu₁H)).continuousAt.continuousWithinAt
    have hc : openSubgraphHeight f c (x, c) = c := openSubgraphHeight_of_le f (z := (x, c)) le_rfl
    obtain ⟨u, hu, hEq⟩ := intermediate_value_Icc hcu₁.le hcont
      (show v ∈ Icc (openSubgraphHeight f c (x, c)) (openSubgraphHeight f c (x, u₁)) from
        ⟨by rw [hc]; exact hcv.le, hvu₁.le⟩)
    exact ⟨u, lt_of_le_of_lt hu.2 hu₁H, hEq⟩

theorem exists_partialDiffeomorph_openSubgraph_prod [FiniteDimensional ℝ F] [J.Boundaryless]
    [IsManifold J ∞ X] [SigmaCompactSpace X] [T2Space X] {c : ℝ} (h : X → ℝ) (hh : Continuous h)
    (hch : ∀ x, c < h x) :
    ∃ Φ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (X × ℝ) (X × ℝ) ∞,
      Φ.source = {z | z.2 < h z.1} ∧ Φ.target = univ ∧ (∀ z, (Φ z).1 = z.1) ∧
      (∀ z, z.2 ≤ c → Φ z = z) ∧ ∀ x, StrictMonoOn (fun u => (Φ (x, u)).2) (Iio (h x)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨(Diffeomorph.refl (J.prod 𝓘(ℝ, ℝ)) (X × ℝ) ∞).toPartialDiffeomorph,
      Set.ext fun z => isEmptyElim z.1, rfl, fun z => isEmptyElim z.1, fun z => isEmptyElim z.1,
      fun x => isEmptyElim x⟩
  set U : Set (X × ℝ) := {z | z.2 < h z.1} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_snd (hh.comp continuous_fst)
  obtain ⟨f, hfsupp, hfsm, hfnn⟩ : ∃ f : X × ℝ → ℝ, f.support = U ∧
      ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ z, 0 ≤ f z :=
    IsOpen.exists_contMDiff_support_eq (J.prod 𝓘(ℝ, ℝ)) hU
  set Q := openSubgraphHeight f c with hQdef
  have hQ : ContMDiffOn (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ Q U :=
    contMDiffOn_openSubgraphHeight hh hch hfsupp hfsm
  have hloc : IsLocalDiffeomorphOn (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) ∞
      (fun z => (z.1, Q z)) U := fun z =>
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_fst_prodMk hU hQ z.2
      (hasDerivAt_openSubgraphHeight hfsupp hfsm hch z.2)
      (lt_of_lt_of_le zero_lt_one (openSubgraphWeight_one_le hfsupp hfnn c z.2)).ne'
  have hmono := strictMonoOn_openSubgraphHeight hfsupp hfsm hfnn hch
  have hinj : InjOn (fun z : X × ℝ => (z.1, Q z)) U := by
    intro z₁ h₁ z₂ h₂ heq
    have heq' : ((z₁.1, Q z₁) : X × ℝ) = (z₂.1, Q z₂) := heq
    obtain ⟨e1, e2⟩ := Prod.mk.inj heq'
    obtain ⟨x₁, u₁⟩ := z₁
    obtain ⟨x₂, u₂⟩ := z₂
    simp only at e1
    subst e1
    have h₁' : u₁ ∈ Iio (h x₁) := h₁
    have h₂' : u₂ ∈ Iio (h x₁) := h₂
    rw [(hmono x₁).injOn h₁' h₂' e2]
  have hne : U.Nonempty := ⟨(Classical.arbitrary X, c), hch _⟩
  obtain ⟨Φ, hsrc, htgt, hfun⟩ :=
    DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn hloc hU hne hinj
  have happ : ∀ z, Φ z = (z.1, Q z) := fun z => by
    rw [hfun]
  refine ⟨Φ, hsrc, ?_, fun z => by rw [happ], fun z hz => ?_, fun x => ?_⟩
  · rw [htgt]
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨u, hu, hQu⟩ := exists_openSubgraphHeight_eq hfsupp hfsm hfnn hch y.1 y.2
    exact ⟨(y.1, u), hu, Prod.ext rfl hQu⟩
  · rw [happ, hQdef, openSubgraphHeight_of_le f hz]
  · intro u₁ hu₁ u₂ hu₂ h12
    simp only [happ]
    exact hmono x hu₁ hu₂ h12

end DifferentialGeometry.Topology

end
