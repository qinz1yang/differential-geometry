module

public import DifferentialGeometry.Analysis.Estimates.ScaleArithmetic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PinchingRescale
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem CutoffParameters.model_rescale (p : CutoffParameters) {c : ℝ} (hc : 0 < c) :
    (p.rescale c hc).modelAccuracy = p.modelAccuracy ∧
      (p.rescale c hc).modelRadius = p.modelRadius ∧
      (p.rescale c hc).modelOrder = p.modelOrder :=
  ⟨rfl, rfl, rfl⟩

theorem OrientedThreeStage.IncomingSlab.derivativeBoundBefore_rescale
    {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) {c : ℝ} (hc : 0 < c)
    {Ctime : ℝ≥0} {qcan t₀ : ℝ} (h : G.DerivativeBoundBefore Ctime qcan t₀) :
    (G.rescale c hc).DerivativeBoundBefore Ctime (c * qcan) (t₀ / c) := by
  intro y t ht hq
  let f : ℝ → ℝ := fun u => G.flow.scalar u y
  have hs : ∀ v, (G.rescale c hc).flow.scalar v y = c * f (c * v) := by
    intro v
    exact RetainedCoreHistory.rescale_scalar G c hc v y
  have hct : c * t ∈ Ioo a t₀ := by
    obtain ⟨h1, h2⟩ := ht
    rw [div_lt_iff₀ hc] at h1
    rw [lt_div_iff₀ hc] at h2
    exact ⟨by linarith, by linarith⟩
  have hq' : qcan < f (c * t) := by
    rw [hs] at hq
    exact (mul_lt_mul_iff_right₀ hc).mp hq
  have hD : |derivWithin f (Iic (c * t)) (c * t)| ≤
      (Ctime : ℝ) * f (c * t) ^ 2 := h y (c * t) hct hq'
  have hfunG : (fun v => (G.rescale c hc).flow.scalar v y) = fun v => c * f (c * v) := by
    funext v
    exact hs v
  rw [hfunG, hs t]
  by_cases hlt : c * t < s
  · have hfd : DifferentiableAt ℝ f (c * t) :=
      (G.equation.scalarTime (K := Ioo a s) ⟨hct.1, hlt⟩
        (fun _ hh => Ioo_subset_Ico_self hh) y).differentiableAt
        (Ioo_mem_nhds hct.1 hlt)
    have hbase : 0 + t / c⁻¹ = c * t := by
      rw [div_eq_mul_inv, show c⁻¹⁻¹ = c from inv_inv c]
      ring
    have hf : DifferentiableWithinAt ℝ f (Iic (0 + t / c⁻¹)) (0 + t / c⁻¹) := by
      rw [hbase]
      exact hfd.differentiableWithinAt
    have hD' : |derivWithin f (Iic (0 + t / c⁻¹)) (0 + t / c⁻¹)| ≤
        (Ctime : ℝ) * f (0 + t / c⁻¹) ^ 2 := by
      rw [hbase]
      exact hD
    have hfun : (fun u => (c⁻¹)⁻¹ * f (0 + u / c⁻¹)) = fun v => c * f (c * v) := by
      funext u
      have hc' : (c⁻¹)⁻¹ = c := inv_inv c
      have hu : 0 + u / c⁻¹ = c * u := by
        rw [zero_add, div_eq_mul_inv, hc', mul_comm]
      rw [hc', hu]
    have hright := (DifferentialGeometry.Analysis.abs_derivWithin_le_sq_iff_comp_affine
      (f := f) (T := 0) (Q := c⁻¹) (s := t) (C := (Ctime : ℝ)) (inv_pos.mpr hc) hf).mp hD'
    rw [hfun, hbase, inv_inv] at hright
    exact hright
  · have hcomp : derivWithin (fun v => c * f (c * v)) (Iic t) t =
        c ^ 2 * derivWithin f (Iic (c * t)) (c * t) := by
      rw [show (fun v => c * f (c * v)) = fun v => c • f (c * v) by
        funext v
        rw [smul_eq_mul]]
      rw [derivWithin_fun_const_smul_field, derivWithin_comp_mul_left,
        LinearOrderedField.smul_Iic hc]
      ring
    rw [hcomp, abs_mul, abs_of_nonneg (sq_nonneg c)]
    rw [show (c * f (c * t)) ^ 2 = c ^ 2 * f (c * t) ^ 2 by ring]
    calc
      c ^ 2 * |derivWithin f (Iic (c * t)) (c * t)| ≤
          c ^ 2 * ((Ctime : ℝ) * f (c * t) ^ 2) :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg c)
      _ = (Ctime : ℝ) * (c ^ 2 * f (c * t) ^ 2) := by ring_nf

namespace RetainedCoreHistory

variable (K : RetainedCoreHistory.{u}) {c : ℝ} (hc : 0 < c)

def recordsKRescale {p : CutoffParameters} {T₀ : ℝ}
    (recordsK : ∀ i : Fin K.eventCount, T₀ ≤ K.time i.succ →
      GeometricCutoffRecord K.toHistory i p)
    (i : Fin (K.rescale c hc).eventCount)
    (hi : max 1 (T₀ / c) ≤ (K.rescale c hc).time i.succ) :
    GeometricCutoffRecord (K.rescale c hc).toHistory i (p.rescale c hc) :=
  (recordsK i (DifferentialGeometry.Analysis.le_of_max_one_div_le_div hc (t := K.time i.succ) hi)).rescale c hc

theorem inFixedHamiltonIveyRegion_rescale {a₀ : ℝ}
    (hHI : ∀ x, InFixedHamiltonIveyRegion (K.initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt (K.initialMetric 0) x) :
    ∀ x, InFixedHamiltonIveyRegion ((K.rescale c hc).initialMetric 0) (a₀ / c) x ∧
      -3 / (a₀ / c) ≤ metricScalarAt ((K.rescale c hc).initialMetric 0) x := by
  have key : ∀ x : (K.stage 0).Carrier,
      InFixedHamiltonIveyRegion (scaleMetric c⁻¹ (inv_pos.mpr hc) (K.initialMetric 0))
        (a₀ / c) x ∧
      -3 / (a₀ / c) ≤ metricScalarAt (scaleMetric c⁻¹ (inv_pos.mpr hc) (K.initialMetric 0)) x := by
    intro x
    rw [inFixedHamiltonIveyRegion_scaleMetric_inv_iff hc, metricScalarAt_scaleMetric, inv_inv,
      mul_div_cancel₀ a₀ hc.ne']
    refine ⟨(hHI x).1, ?_⟩
    have h := mul_le_mul_of_nonneg_left (hHI x).2 hc.le
    calc -3 / (a₀ / c) = c * (-3 / a₀) := by rw [div_div_eq_mul_div]; ring
      _ ≤ _ := h
  exact key

theorem hcanK_rescale {p : CutoffParameters} {T₀ : ℝ}
    (recordsK : ∀ i : Fin K.eventCount, T₀ ≤ K.time i.succ →
      GeometricCutoffRecord K.toHistory i p)
    (hcanK : ∀ i hi b, ((recordsK i hi).static b).hasCanonicalWindow) :
    ∀ i hi b, ((K.recordsKRescale hc recordsK i hi).static b).hasCanonicalWindow :=
  fun i _ b => ((recordsK i _).static b).hasCanonicalWindow_rescale (hcanK i _ b) c hc

theorem hδF_rescale {pF : CutoffParameters} {T₀ δ : ℝ}
    (hδF : ∀ i : Fin K.eventCount, T₀ ≤ K.time i.succ → pF.delta (K.time i.succ) ≤ δ) :
    ∀ i : Fin (K.rescale c hc).eventCount,
      max 1 (T₀ / c) ≤ (K.rescale c hc).time i.succ →
      (pF.rescale c hc).delta ((K.rescale c hc).time i.succ) ≤ δ :=
  fun i hi => ((pF.rescale_eval c hc (K.time i.succ)).1).trans_le
    (hδF i (DifferentialGeometry.Analysis.le_of_max_one_div_le_div hc (t := K.time i.succ) hi))

theorem hscaleK_rescale {p : CutoffParameters} {T₀ A B Q : ℝ}
    (recordsK : ∀ i : Fin K.eventCount, T₀ ≤ K.time i.succ →
      GeometricCutoffRecord K.toHistory i p)
    (hscaleK : ∀ i hi b, A * max (B / c) Q ≤ ((recordsK i hi).static b).neck.scale) :
    ∀ i hi b, A * max B (c * Q) ≤
      ((K.recordsKRescale hc recordsK i hi).static b).neck.scale := by
  intro i hi b
  have hmax : c * max (B / c) Q = max B (c * Q) := by
    rw [mul_max_of_nonneg _ _ hc.le, mul_div_cancel₀ B hc.ne']
  have h := mul_le_mul_of_nonneg_left (hscaleK i (DifferentialGeometry.Analysis.le_of_max_one_div_le_div hc
    (t := K.time i.succ) hi) b) hc.le
  have h' : A * max B (c * Q) ≤ c * ((recordsK i (DifferentialGeometry.Analysis.le_of_max_one_div_le_div hc
      (t := K.time i.succ) hi)).static b).neck.scale := by
    calc A * max B (c * Q) = c * (A * max (B / c) Q) := by rw [mul_left_comm, hmax]
      _ ≤ _ := h
  exact h'.trans_eq (((recordsK i _).static b).rescale_scale c hc).symm

theorem hbirthA_rescale {p : CutoffParameters} {T₀ a₀ : ℝ}
    (recordsK : ∀ i : Fin K.eventCount, T₀ ≤ K.time i.succ →
      GeometricCutoffRecord K.toHistory i p)
    (hbirthA : ∀ i hi b, 1 ≤ a₀ * ((recordsK i hi).static b).neck.scale) :
    ∀ i hi b, 1 ≤ a₀ / c * ((K.recordsKRescale hc recordsK i hi).static b).neck.scale := by
  intro i hi b
  have h := hbirthA i (DifferentialGeometry.Analysis.le_of_max_one_div_le_div hc (t := K.time i.succ) hi) b
  have he : a₀ / c * (c * ((recordsK i (DifferentialGeometry.Analysis.le_of_max_one_div_le_div hc
      (t := K.time i.succ) hi)).static b).neck.scale) =
      a₀ * ((recordsK i (DifferentialGeometry.Analysis.le_of_max_one_div_le_div hc
        (t := K.time i.succ) hi)).static b).neck.scale := by
    field_simp
  refine h.trans_eq (he.symm.trans ?_)
  exact congrArg (fun z => a₀ / c * z) (((recordsK i _).static b).rescale_scale c hc).symm

theorem eventSlabsDerivative_rescale {Ctime : ℝ≥0} {Q : ℝ} {k : Fin (K.eventCount + 1)}
    (h : K.EventSlabsDerivative Ctime Q k) :
    (K.rescale c hc).EventSlabsDerivative Ctime (c * Q) k :=
  fun j hj => (K.toHistory.event j).incoming.derivativeBoundBefore_rescale hc (h j hj)

end RetainedCoreHistory

theorem KdataRescale :
    ∃ phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi ∧
    ∀ (Ko : ℕ → RetainedCoreHistory.{u}) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
      (Ctime₀ : ℝ≥0) (Q T₀ : ℕ → ℝ) (p pF : ℕ → CutoffParameters)
      (recordsK : ∀ n (i : Fin (Ko n).eventCount), T₀ n ≤ (Ko n).time i.succ →
        GeometricCutoffRecord (Ko n).toHistory i (p n))
      (a₀ : ℕ → ℝ),
      (∀ n i, GeometricCutoffRecord (Ko n).toHistory i (pF n)) →
      (∀ n, 0 < a₀ n) →
      (∀ n x, InFixedHamiltonIveyRegion ((Ko n).initialMetric 0) (a₀ n) x ∧
        -3 / a₀ n ≤ metricScalarAt ((Ko n).initialMetric 0) x) →
      (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n (i : Fin (Ko n).eventCount), T₀ n ≤ (Ko n).time i.succ →
        (pF n).delta ((Ko n).time i.succ) ≤ 1 / ((n : ℝ) + 1)) →
      (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Q n) ≤
        ((recordsK n i hi).static b).neck.scale) →
      (∀ᶠ n in atTop, ∀ i hi b, 1 ≤ a₀ n * ((recordsK n i hi).static b).neck.scale) →
      (∀ n, (Ko n).EventSlabsDerivative Ctime₀ (Q n) (Fin.last (Ko n).eventCount)) →
      (∀ n x, InFixedHamiltonIveyRegion (((Ko n).rescale (c n) (hc n)).initialMetric 0)
          (a₀ n / c n) x ∧
        -3 / (a₀ n / c n) ≤
          metricScalarAt (((Ko n).rescale (c n) (hc n)).initialMetric 0) x) ∧
      (∀ n i hi b,
        (((Ko n).recordsKRescale (hc n) (recordsK n) i hi).static b).hasCanonicalWindow) ∧
      (∀ n (i : Fin ((Ko n).rescale (c n) (hc n)).eventCount),
        max 1 (T₀ n / c n) ≤ ((Ko n).rescale (c n) (hc n)).time i.succ →
        ((pF n).rescale (c n) (hc n)).delta (((Ko n).rescale (c n) (hc n)).time i.succ) ≤
          1 / ((n : ℝ) + 1)) ∧
      (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (c n * Q n) ≤
        (((Ko n).recordsKRescale (hc n) (recordsK n) i hi).static b).neck.scale) ∧
      (∀ᶠ n in atTop, ∀ i hi b, 1 ≤ a₀ n / c n *
        (((Ko n).recordsKRescale (hc n) (recordsK n) i hi).static b).neck.scale) ∧
      (∀ n (i : Fin ((Ko n).rescale (c n) (hc n)).eventCount), Perelman.PhiAlmostNonnegative
        (((Ko n).rescale (c n) (hc n)).toHistory.event i).incoming.flow
        (Ico (((Ko n).rescale (c n) (hc n)).time i.castSucc)
          (((Ko n).rescale (c n) (hc n)).time i.succ) ∩ Ici (max 1 (T₀ n / c n))) phi) ∧
      (∀ n, ((Ko n).rescale (c n) (hc n)).EventSlabsDerivative Ctime₀ (c n * Q n)
        (Fin.last ((Ko n).rescale (c n) (hc n)).eventCount)) := by
  obtain ⟨Phi, hPhi, hpinch⟩ := exists_admissible_pinching_function_rescale.{u}
  refine ⟨Phi, hPhi, ?_⟩
  intro Ko c hc Ctime₀ Q T₀ p pF recordsK a₀ recordsF ha₀ hHI hcanK hδF hscaleK hbirthA hslabK
  refine ⟨fun n => (Ko n).inFixedHamiltonIveyRegion_rescale (hc n) (hHI n),
    fun n => (Ko n).hcanK_rescale (hc n) (recordsK n) (hcanK n),
    fun n => (Ko n).hδF_rescale (hc n) (hδF n),
    fun n => (Ko n).hscaleK_rescale (hc n) (recordsK n) (hscaleK n),
    hbirthA.mono fun n hn => (Ko n).hbirthA_rescale (hc n) (recordsK n) hn,
    fun n i => hpinch (Ko n) (c n) (hc n) (pF n) (recordsF n) (a₀ n) (ha₀ n) (hHI n) _
      (le_max_left _ _) i,
    fun n => (Ko n).eventSlabsDerivative_rescale (hc n) (hslabK n)⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
