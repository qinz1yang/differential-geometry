module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PrefixTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceStep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
  DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
  DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}

theorem exists_regularCrossing_of_nc {H : ObservedHistory.{u}} {j : Fin H.eventCount}
    {pp : CutoffParameters} (R : GeometricCutoffRecord H j pp) {Dc c₀ S age θ : ℝ}
    (hc₀ : 0 < c₀) (hage0 : 0 ≤ age)
    (hcap : ∀ (b : (H.event j).RetainedBoundaryIndex) (z : Manifold.ThreeBall),
      ∃ x : standardCapWindow pp.modelRadius, ‖x.val‖ < Dc + 1 ∧
        (R.static b).window x = (R.static b).inclusion ((R.static b).witness.cap z))
    (hscale : ∀ (b : (H.event j).RetainedBoundaryIndex) (x : standardCapWindow pp.modelRadius),
      ‖x.val‖ < Dc + 1 →
        c₀ * (R.static b).neck.scale ≤ metricScalarAt (H.event j).outputMetric ((R.static b).window x))
    (q : (H.stage j.succ).Carrier) (hq : metricScalarAt (H.event j).outputMetric q ≤ S)
    (hage : age * S ≤ c₀ * θ)
    (hno : ¬ ∃ (b : (H.event j).RetainedBoundaryIndex) (x : standardCapWindow pp.modelRadius),
      (R.static b).window x = q ∧ ‖x.val‖ < Dc + 1 ∧ age ≤ θ * ((R.static b).neck.scale)⁻¹) :
    ∃ p' : (H.stage j.castSucc).Carrier, (H.event j).RegularCrossing p' q := by
  rcases R.exists_regularCrossing_or_exists_cap q with h | ⟨b, z, hz⟩
  · exact h
  · exfalso
    obtain ⟨x, hx, hwx⟩ := hcap b z
    apply hno
    refine ⟨b, x, hwx.trans hz.symm, hx, ?_⟩
    have hsc := hscale b x hx
    have hqs : metricScalarAt (H.event j).outputMetric ((R.static b).window x) ≤ S := by
      rw [hwx, ← hz]; exact hq
    have hpos := (R.static b).neck.scale_pos
    have h1 : c₀ * (R.static b).neck.scale ≤ S := hsc.trans hqs
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have h2 : c₀ * (age * (R.static b).neck.scale) ≤ c₀ * θ := by
      nlinarith only [mul_le_mul_of_nonneg_left h1 hage0, hage]
    exact le_of_mul_le_mul_left h2 hc₀

end DifferentialGeometry.RicciFlow.LongTime

end
end

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
  DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
  DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}

theorem centreTrace (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) {Ctime : ℝ≥0}
    (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime) (s : RegularSlice F.observation) {T₀ θ Dc c₀ ρ L C0 : ℝ}
    (pp : CutoffParameters)
    (records : ∀ i : Fin (sliceHistory F s).eventCount,
      T₀ - θ ≤ (sliceHistory F s).time i.succ →
      GeometricCutoffRecord (sliceHistory F s).toHistory i pp)
    (hc₀ : 0 < c₀) (hC0 : 1 ≤ C0) (hρ : 0 < ρ) (hρN : ρ ≤ Hp.parameters.neckRadius s.time)
    (hL0 : 0 ≤ L) (hLs : L ≤ s.time) (hLy : T₀ - θ ≤ s.time - L)
    (hLb : 2 * ((Ctime : ℝ) + 1) * L ≤ ρ ^ 2 / (4 * C0))
    (hLc : L * (4 * C0 / ρ ^ 2) ≤ c₀ * θ)
    (hcap : ∀ (j : Fin (sliceHistory F s).eventCount)
        (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
        (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex) (z : Manifold.ThreeBall),
        ∃ x : standardCapWindow pp.modelRadius, ‖x.val‖ < Dc + 1 ∧
          ((records j hj).static b).window x =
            ((records j hj).static b).inclusion (((records j hj).static b).witness.cap z))
    (hscale : ∀ (j : Fin (sliceHistory F s).eventCount)
        (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
        (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
        (x : standardCapWindow pp.modelRadius), ‖x.val‖ < Dc + 1 →
        c₀ * ((records j hj).static b).neck.scale ≤
          metricScalarAt ((sliceHistory F s).toHistory.event j).outputMetric
            (((records j hj).static b).window x))
    (x0 : ((sliceTowerHistory s).stageAt (sliceTowerTime s)).Carrier)
    (hx0 : metricScalarAt ((sliceTowerHistory s).stageMetric
      ((sliceTowerHistory s).activeStage (sliceTowerTime s)) (sliceTowerTime s)) x0 ≤
        C0 / ρ ^ 2)
    (hnc : ¬ ∃ (j : Fin (sliceHistory F s).eventCount)
      (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
      (hl : j.succ ≤ Fin.last (sliceHistory F s).eventCount)
      (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
        (Fin.last (sliceHistory F s).eventCount) hl x0)
      (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
      (x : standardCapWindow pp.modelRadius),
      B.point j.succ le_rfl hl = ((records j hj).static b).window x ∧
        ‖x.val‖ < Dc + 1 ∧
        s.time - (sliceHistory F s).time j.succ ≤
          θ * (((records j hj).static b).neck.scale)⁻¹) :
    ∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (_ : (a : ℝ) = s.time - L)
      (hau : a ≤ sliceTowerTime s)
      (X : BackwardPointTrace (sliceTowerHistory s) ((sliceTowerHistory s).activeStage a)
        ((sliceTowerHistory s).activeStage (sliceTowerTime s))
        ((sliceTowerHistory s).activeStage_mono hau) x0),
      ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ sliceTowerTime s),
        metricScalarAt ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage w) w)
          (X.point ((sliceTowerHistory s).activeStage w)
            ((sliceTowerHistory s).activeStage_mono haw)
            ((sliceTowerHistory s).activeStage_mono hwu)) ≤ 4 * C0 / ρ ^ 2 := by
  have hr2 : 0 < ρ ^ 2 := by positivity
  have hC0p : 0 < C0 := by linarith
  have hu0 : 0 < s.time := s.positive
  set Cb : ℝ := (Ctime : ℝ) + 1 with hCbdef
  have hCb : 0 < Cb := by positivity
  have hCbC : (Ctime : ℝ) ≤ Cb := by rw [hCbdef]; linarith
  set β : ℝ := ρ ^ 2 / (2 * C0) with hβdef
  have hβ : 0 < β := by positivity
  have hβM : β * (ρ ^ 2)⁻¹ < 1 := by
    rw [hβdef]; field_simp
    linarith
  have hβ2 : β / 2 = ρ ^ 2 / (4 * C0) := by rw [hβdef]; field_simp; ring
  let a : Icc (0 : ℝ) (sliceTowerHistory s).horizon :=
    ⟨s.time - L, by linarith, (sub_le_self _ hL0).trans (sliceTowerTime s).property.2⟩
  have hau : a ≤ sliceTowerTime s := show s.time - L ≤ s.time by linarith
  have hLeq : ((sliceTowerTime s : Icc (0 : ℝ) _) : ℝ) - (a : ℝ) = L := by
    change s.time - (s.time - L) = L; ring
  have hden : 0 < β - 2 * Cb * (((sliceTowerTime s : Icc (0 : ℝ) _) : ℝ) - (a : ℝ)) := by
    rw [hLeq]; nlinarith [hLb, hβ2, hβ]
  have hdenw : ∀ w : Icc (0 : ℝ) (sliceTowerHistory s).horizon, a ≤ w → w ≤ sliceTowerTime s →
      β / 2 ≤ β - 2 * Cb * (((sliceTowerTime s : Icc (0 : ℝ) _) : ℝ) - (w : ℝ)) := by
    intro w haw hwu
    have h1 : ((sliceTowerTime s : Icc (0 : ℝ) _) : ℝ) - (w : ℝ) ≤ L := by
      have : (a : ℝ) ≤ w := haw
      linarith
    have h2 : 2 * Cb * (((sliceTowerTime s : Icc (0 : ℝ) _) : ℝ) - (w : ℝ)) ≤ 2 * Cb * L :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [hLb, hβ2]
  have hS : ∀ w : Icc (0 : ℝ) (sliceTowerHistory s).horizon, a ≤ w → w ≤ sliceTowerTime s →
      (β - 2 * Cb * (((sliceTowerTime s : Icc (0 : ℝ) _) : ℝ) - (w : ℝ)))⁻¹ ≤ 4 * C0 / ρ ^ 2 := by
    intro w haw hwu
    calc (β - 2 * Cb * (((sliceTowerTime s : Icc (0 : ℝ) _) : ℝ) - (w : ℝ)))⁻¹ ≤ (β / 2)⁻¹ :=
          inv_anti₀ (by positivity) (hdenw w haw hwu)
      _ = 4 * C0 / ρ ^ 2 := by rw [hβ2]; field_simp
  have hθfun : ∀ t : ℝ, t ≤ s.time → (Hp.parameters.neckRadius (max t 0) ^ 2)⁻¹ ≤ (ρ ^ 2)⁻¹ := by
    intro t ht
    have h := Hp.radius_antitone (Set.mem_Ici.mpr (le_max_right t 0)) (Set.mem_Ici.mpr hu0.le)
      (max_le ht hu0.le)
    exact inv_anti₀ hr2 (pow_le_pow_left₀ hρ.le (hρN.trans h) 2)
  have hreg : (sliceTowerHistory s).time ((sliceTowerHistory s).activeStage
      (sliceTowerTime s)) < ((sliceTowerTime s : Icc (0 : ℝ) _) : ℝ) :=
    slice_preceding F s
  have hx0' : metricScalarAt ((sliceTowerHistory s).stageMetric
      ((sliceTowerHistory s).activeStage (sliceTowerTime s)) (sliceTowerTime s)) x0 <
        β⁻¹ := by
    refine hx0.trans_lt ?_
    rw [hβdef, inv_div, div_lt_div_iff₀ hr2 hr2]
    nlinarith [hr2, mul_pos hr2 hC0p]
  have hcross : ∀ i : Fin (sliceTowerHistory s).eventCount,
      (sliceTowerHistory s).activeStage a ≤ i.castSucc →
      ∀ hl : i.succ ≤ (sliceTowerHistory s).activeStage (sliceTowerTime s),
      ∀ A : BackwardPointTrace (sliceTowerHistory s) i.succ
        ((sliceTowerHistory s).activeStage (sliceTowerTime s)) hl x0,
      metricScalarAt ((sliceTowerHistory s).event i).outputMetric (A.point i.succ le_rfl hl) ≤
        (β - 2 * Cb * (((sliceTowerTime s : Icc (0 : ℝ) _) : ℝ) - (a : ℝ)))⁻¹ →
      ∃ p' : ((sliceTowerHistory s).stage i.castSucc).Carrier,
        ((sliceTowerHistory s).event i).RegularCrossing p' (A.point i.succ le_rfl hl) := by
    intro i hf hl A hout
    have hij : i.val < (sliceHistory F s).eventCount :=
      Nat.lt_of_succ_le (Fin.le_iff_val_le_val.mp hl)
    let j : Fin (sliceHistory F s).eventCount := ⟨i.val, hij⟩
    have hlast : (sliceTowerHistory s).time i.succ ≤ s.time :=
      (((sliceTowerHistory s).time_strictMono.monotone hl).trans
        ((sliceTowerHistory s).activeStage_time_le (sliceTowerTime s)))
    have hlt : (a : ℝ) < (sliceTowerHistory s).time i.succ := by
      by_contra hn
      rw [not_lt] at hn
      have h1 : i.succ ≤ (sliceTowerHistory s).activeStage a :=
        (sliceTowerHistory s).le_activeStage a _ hn
      exact absurd (hf.trans_lt (Fin.castSucc_lt_succ (i := i))) (not_lt.mpr h1)
    have hjt : T₀ - θ ≤ (sliceHistory F s).time j.succ := by
      change T₀ - θ ≤ (sliceTowerHistory s).time i.succ
      have : (a : ℝ) = s.time - L := rfl
      linarith
    have hSb : metricScalarAt ((sliceHistory F s).toHistory.event j).outputMetric
        (A.point i.succ le_rfl hl) ≤ 4 * C0 / ρ ^ 2 :=
      hout.trans (hS a le_rfl hau)
    have hage0 : 0 ≤ s.time - (sliceHistory F s).time j.succ := by
      change 0 ≤ s.time - (sliceTowerHistory s).time i.succ
      linarith
    have hage : (s.time - (sliceHistory F s).time j.succ) * (4 * C0 / ρ ^ 2) ≤ c₀ * θ := by
      refine le_trans ?_ hLc
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      change s.time - (sliceTowerHistory s).time i.succ ≤ L
      have : (a : ℝ) = s.time - L := rfl
      linarith
    refine exists_regularCrossing_of_nc (H := (sliceHistory F s).toHistory) (j := j)
      (records j hjt) (Dc := Dc) (c₀ := c₀) (S := 4 * C0 / ρ ^ 2) (θ := θ) hc₀ hage0
      (hcap j hjt) (hscale j hjt) (A.point i.succ le_rfl hl) hSb hage ?_
    rintro ⟨b, x, hwx, hx, hag⟩
    apply hnc
    exact ⟨j, hjt, Fin.le_last _,
      prefixTrace (F.tower.history (sliceIndex F s)) (sliceStage F s) A j
        (Fin.le_iff_val_le_val.mpr le_rfl), b, x, hwx.symm, hx, hag⟩
  obtain ⟨X, hX⟩ := exists_trace_scalar_bound_nc (sliceTowerHistory s) (C := Cb)
    (M := (ρ ^ 2)⁻¹) (β := β) (θ := fun t => (Hp.parameters.neckRadius (max t 0) ^ 2)⁻¹) hCb hβ hβM
    (fun i y t ht hlt => by
      have hmax : max t 0 = t := max_eq_left (((sliceTowerHistory s).time_nonneg _).trans ht.1.le)
      simp only [hmax] at hlt
      refine (hP2.1 (sliceTowerIndex s) i y t ht hlt).trans ?_
      exact mul_le_mul_of_nonneg_right hCbC (sq_nonneg _))
    (fun h y t ht hlt => by
      have hmax : max t 0 = t := max_eq_left (((sliceTowerHistory s).time_nonneg _).trans ht.1.le)
      simp only [hmax] at hlt
      refine (hP2.2 (sliceTowerIndex s) h y t ht hlt).trans ?_
      exact mul_le_mul_of_nonneg_right hCbC (sq_nonneg _))
    hau (fun t ht => hθfun t ht) hreg hden x0 hx0' hcross
  exact ⟨a, rfl, hau, X, fun w haw hwu => (hX w haw hwu).trans (hS w haw hwu)⟩

end DifferentialGeometry.RicciFlow.LongTime
