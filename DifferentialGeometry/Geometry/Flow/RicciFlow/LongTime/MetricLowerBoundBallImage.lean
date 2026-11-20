module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PatchCore
public import DifferentialGeometry.Analysis.Calculus.DyadicSmoothing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CoverCkErr

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem mem_image_ball_of_lower_metric_bound {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (Hold : FiniteVolumeHyperbolicModel.{u}) (K : ℕ) (start : ℝ) (hstart : 0 < start)
    (mold : (t : ℝ) → start ≤ t → Hold.Carrier → (postStage F.observation t).Carrier)
    (α : ℝ → ℝ) (Ω : TopologicalSpace.Opens (ℝ × Hold.Carrier))
    (hαpos : ∀ t, start ≤ t → 0 < α t)
    (hαlim : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α t < ε)
    (hsm : ∀ t (ht : start ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mold t ht) (sourceSlice Ω t))
    (hemb : ∀ t (ht : start ≤ t),
      IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice Ω t => mold t ht x))
    (hball : ∀ t, start ≤ t →
      riemannianBallOf Hold.metric Hold.basepoint (2 * (α t)⁻¹) ⊆ sourceSlice Ω t)
    (hck : ∀ t (ht : start ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α t)⁻¹⌉₊ →
      ∀ p ∈ riemannianBallOf Hold.metric Hold.basepoint (2 * (α t)⁻¹),
        Geometry.Hyperbolic.ckErr Hold (postMetric F.observation t) t⁻¹ (mold t ht) k p < α t)
    (Rold L : ℝ) (hL : 0 < L) :
    ∃ T0 : ℝ, ∀ r (hr : start ≤ r), T0 ≤ r → ∀ y : (postStage F.observation r).Carrier,
      (∃ q ∈ riemannianBallOf Hold.metric Hold.basepoint (Rold - L),
        riemannianEDistOf (scaleMetric r⁻¹ (inv_pos.mpr (hstart.trans_le hr))
          (postMetric F.observation r)) (mold r hr q) y < ENNReal.ofReal (L / 2)) →
      y ∈ mold r hr '' riemannianBallOf Hold.metric Hold.basepoint Rold := by
  obtain ⟨T1, hT1⟩ := hαlim (min (1 / 2) (1 / (|Rold| + 1)))
    (lt_min (by norm_num) (by positivity))
  refine ⟨max T1 start, fun r hr hrT y hy => ?_⟩
  have hr1 : T1 ≤ r := (le_max_left _ _).trans hrT
  have hαr := hT1 r hr1
  have hα0 := hαpos r hr
  have hαhalf : α r < 1 / 2 := lt_of_lt_of_le hαr (min_le_left _ _)
  have hαR : α r < 1 / (|Rold| + 1) := lt_of_lt_of_le hαr (min_le_right _ _)
  have hRlt : Rold < 2 * (α r)⁻¹ := by
    have h1 : |Rold| + 1 < (α r)⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) hα0]
      simpa [one_div] using hαR
    have := le_abs_self Rold
    have hpos : 0 < (α r)⁻¹ := inv_pos.mpr hα0
    linarith
  have hrpos : 0 < r := hstart.trans_le hr
  let U : TopologicalSpace.Opens Hold.Carrier :=
    ⟨riemannianBallOf Hold.metric Hold.basepoint (2 * (α r)⁻¹), Geometry.Metric.isOpen_riemannianBallOf Hold.metric Hold.basepoint (2 * (α r)⁻¹)⟩
  have hUs : (U : Set Hold.Carrier) ⊆ sourceSlice Ω r := hball r hr
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mold r hr) (U : Set Hold.Carrier) := (hsm r hr).mono hUs
  have hinj : Set.InjOn (mold r hr) (U : Set Hold.Carrier) := by
    intro a ha b hb hab
    have := (hemb r hr).isEmbedding.injective (a₁ := ⟨a, hUs ha⟩) (a₂ := ⟨b, hUs hb⟩) hab
    exact congrArg Subtype.val this
  have hRU : riemannianClosedBallOf Hold.metric Hold.basepoint Rold ⊆ (U : Set Hold.Carrier) := by
    intro x hx
    exact lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff (by
      have : 0 < (α r)⁻¹ := inv_pos.mpr hα0
      have hq : 0 ≤ Rold := by
        by_contra hneg
        obtain ⟨q, hq, -⟩ := hy
        have : 0 < Rold - L := ENNReal.ofReal_pos.mp (lt_of_le_of_lt (by simp) hq)
        linarith
      linarith)).mpr hRlt)
  have hlow : ∀ p ∈ (U : Set Hold.Carrier), ∀ w : TangentSpace (𝓡 3) p,
      (1 - α r) * Hold.metric.inner p w w ≤
        (scaleMetric r⁻¹ (inv_pos.mpr hrpos) (postMetric F.observation r)).inner (mold r hr p)
          (mfderiv (𝓡 3) (𝓡 3) (mold r hr) p w) (mfderiv (𝓡 3) (𝓡 3) (mold r hr) p w) := by
    intro p hp w
    have h0 := hck r hr 0 (Nat.zero_le _) p hp
    have := pullback_inner_ge_of_ckErr Hold (postMetric F.observation r) r⁻¹ (mold r hr) p h0 w
    simpa only [scaleMetric_inner] using this
  have hsq : 1 / 2 < Real.sqrt (1 - α r) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith only [hαhalf]
  obtain ⟨q, hq, hd⟩ := hy
  have hsqrt : 0 < Real.sqrt (1 - α r) := Real.sqrt_pos.mpr (by linarith only [hαhalf])
  have hhalf : (L / 2) / Real.sqrt (1 - α r) < L := by
    rw [div_lt_iff₀ hsqrt]
    nlinarith [hL, hsq]
  have hRL : 0 < Rold - L := ENNReal.ofReal_pos.mp (lt_of_le_of_lt (by simp) hq)
  have hsum : (L / 2) / Real.sqrt (1 - α r) + (Rold - L) < Rold := by
    linarith only [hhalf]
  let R' : ℝ := ((L / 2) / Real.sqrt (1 - α r) + (Rold - L) + Rold) / 2
  have hR1 : (L / 2) / Real.sqrt (1 - α r) + (Rold - L) < R' := by
    dsimp [R']
    linarith
  have hR2 : R' < Rold := by
    dsimp [R']
    linarith
  have hRU' : riemannianClosedBallOf Hold.metric Hold.basepoint R' ⊆ (U : Set Hold.Carrier) :=
    (riemannianClosedBallOf_mono Hold.metric Hold.basepoint hR2.le).trans hRU
  have hcpt : IsCompact (riemannianClosedBallOf Hold.metric Hold.basepoint R') :=
    Hold.complete.closedEBall_isCompact _ _
  have : T2Space Hold.Carrier := inferInstance
  have : LocallyCompactSpace Hold.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Hold.Carrier
  have : RegularSpace Hold.Carrier := inferInstance
  have hcover := Geometry.Metric.ball_subset_image_of_metric_lower
    (h := Hold.metric) (g := scaleMetric r⁻¹ (inv_pos.mpr (hstart.trans_le hr))
      (postMetric F.observation r)) (basepoint := Hold.basepoint) (f := mold r hr) U hf hinj
    (δ := α r) (by linarith) hlow hcpt hRU' (q := q) (r := Rold - L) (A := L / 2) hq hR1
  obtain ⟨x, hx, hxy⟩ := hcover hd
  refine ⟨x, ?_, hxy⟩
  exact lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hR2)

end DifferentialGeometry.RicciFlow.LongTime
