module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RadialLevelCalibration
public import DifferentialGeometry.Analysis.Asymptotics.ScaleCover

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Neck.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

def _root_.DifferentialGeometry.Geometry.Neck.RadialScaleCover (rho : ℕ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 / 10 → DifferentialGeometry.Analysis.ScaleWindowCover rho e

theorem _root_.DifferentialGeometry.Geometry.Neck.radialScaleWindowCover_mono {rho : ℕ → ℝ} {e e' : ℝ} (hee : e ≤ e')
    (h : DifferentialGeometry.Analysis.ScaleWindowCover rho e) : DifferentialGeometry.Analysis.ScaleWindowCover rho e' := by
  obtain ⟨a₀, ha₀, hcov⟩ := h
  refine ⟨a₀, ha₀, fun a ha ha' => ?_⟩
  obtain ⟨j, hlo, hhi⟩ := hcov a ha ha'
  exact ⟨j, hlo, lt_of_lt_of_le hhi (mul_le_mul_of_nonneg_right (by simpa only [add_comm] using add_le_add_left hee 1) ha.le)⟩

theorem _root_.DifferentialGeometry.Geometry.Neck.radialScaleCover_of_one_div_nat :
    RadialScaleCover (fun j : ℕ => 1 / ((j : ℝ) + 1)) := by
  intro e he he10
  have h1e : (0 : ℝ) < 1 + e := add_pos_of_pos_of_nonneg zero_lt_one he.le
  refine ⟨e / (1 + e), div_pos he h1e, fun a ha ha' => ?_⟩
  have ha_le_one : a ≤ 1 := by
    have hlt : e / (1 + e) < 1 := (div_lt_one h1e).mpr (lt_add_of_pos_left e zero_lt_one)
    exact le_of_lt (lt_trans ha' hlt)
  set m : ℕ := Nat.floor (1 / a) with hmdef
  have hm1 : 1 ≤ m := by
    rw [hmdef]
    exact (Nat.one_le_floor_iff (1 / a)).mpr ((one_le_div ha).mpr ha_le_one)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hmle : (m : ℝ) ≤ 1 / a := by
    rw [hmdef]
    exact Nat.floor_le (le_of_lt (one_div_pos.mpr ha))
  have hmlt : 1 / a < (m : ℝ) + 1 := by
    rw [hmdef]
    exact Nat.lt_floor_add_one _
  have hcast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
    have hm0 : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
    rw [Nat.cast_pred hm0]
    exact sub_add_cancel _ _
  refine ⟨m - 1, ?_, ?_⟩
  · change a ≤ 1 / (((m - 1 : ℕ) : ℝ) + 1)
    rw [hcast, le_div_iff₀ hmpos, mul_comm]
    exact (le_div_iff₀ ha).mp hmle
  · change 1 / (((m - 1 : ℕ) : ℝ) + 1) < (1 + e) * a
    rw [hcast, div_lt_iff₀ hmpos]
    have h : 1 < (m : ℝ) * a + a := by
      have h0 := (div_lt_iff₀ ha).mp hmlt
      rwa [add_mul, one_mul] at h0
    have h4 : a * (1 + e) < e := (lt_div_iff₀ h1e).mp ha'
    have h1 : 1 - a < a * m := by linarith only [h]
    have h2 : 1 < (1 + e) * (1 - a) := by linarith only [h4]
    have h3 : (1 + e) * (1 - a) < (1 + e) * (a * m) := mul_lt_mul_of_pos_left h1 h1e
    calc (1 : ℝ) < (1 + e) * (1 - a) := h2
      _ < (1 + e) * (a * m) := h3
      _ = (1 + e) * a * m := (mul_assoc _ _ _).symm

theorem _root_.DifferentialGeometry.Geometry.Neck.not_radialScaleWindowCover_of_sparseLevels {e : ℝ} (he : 0 < e) (he8 : 1 + e < 8) :
    ¬ DifferentialGeometry.Analysis.ScaleWindowCover (fun j : ℕ => (1 / 8 : ℝ) ^ j) e := by
  exact DifferentialGeometry.Analysis.not_scaleWindowCover_geometric
    (c := (1 / 8 : ℝ)) (e := e) (by norm_num) (by norm_num) he (by simpa using he8)

theorem _root_.DifferentialGeometry.Geometry.Neck.not_radialScaleCover_of_sparseLevels :
    ¬ RadialScaleCover (fun j : ℕ => (1 / 8 : ℝ) ^ j) :=
  fun h => not_radialScaleWindowCover_of_sparseLevels (e := 1 / 20) (by norm_num) (by norm_num)
    (h (1 / 20) (by norm_num) (by norm_num))

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

def _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.SubendRadialScaleCover (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g) : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 / 10 → ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ a : ℝ, 0 < a → a < a₀ → ∃ j : ℕ,
      {x : W | dist (x : UniformSpace.Completion W) H.endpoint < a} ⊆ H.subend j ∧
      H.subend j ⊆ {x : W | dist (x : UniformSpace.Completion W) H.endpoint < (1 + e) * a}

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.subendRadialScaleCover_of_calibratedLevels {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W}
    (H : Geometry.Neck.FiniteHorn g) (rho : ℕ → ℝ)
    (hinner : ∀ j : ℕ, ∀ x : W,
      dist (x : UniformSpace.Completion W) H.endpoint < rho j → x ∈ H.subend j)
    (houter : ∀ j : ℕ, H.subend j ⊆
      {x : W | dist (x : UniformSpace.Completion W) H.endpoint < rho j})
    (hcover : RadialScaleCover rho) : SubendRadialScaleCover g H := by
  intro e he he10
  obtain ⟨a₀, ha₀, hcov⟩ := hcover e he he10
  refine ⟨a₀, ha₀, fun a ha ha' => ?_⟩
  obtain ⟨j, hlo, hhi⟩ := hcov a ha ha'
  exact ⟨j, fun x hx => hinner j x (lt_of_lt_of_le hx hlo),
    fun x hx => lt_trans (houter j hx) hhi⟩

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.subendRadialNesting_of_subendRadialScaleCover {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W}
    (H : Geometry.Neck.FiniteHorn g) (d : ℕ → ℝ) (hd : ∀ i : ℕ, 0 < d i)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0)) (h : SubendRadialScaleCover g H) :
    SubendRadialNesting g H d := by
  intro e he he10
  have h2 : 0 < e / 2 := half_pos he
  have hden : (0 : ℝ) < 1 + e / 2 := add_pos_of_pos_of_nonneg zero_lt_one h2.le
  have he' : 0 < e / 2 / (1 + e / 2) := div_pos h2 hden
  have he10' : e / 2 / (1 + e / 2) < 1 / 10 := by
    have hlt : e / 2 / (1 + e / 2) < e / 2 := by
      rw [div_lt_iff₀ hden, mul_add, mul_one]
      exact lt_add_of_pos_right _ (mul_pos h2 h2)
    exact lt_trans hlt (by linarith only [he10])
  obtain ⟨a₀, ha₀, hcov⟩ := h (e / 2 / (1 + e / 2)) he' he10'
  have hratio : (0 : ℝ) < 1 + e / 2 := hden
  filter_upwards [hzero.eventually
    (eventually_lt_nhds (div_pos ha₀ hratio))] with i hi
  have hscale : 0 < (1 + e / 2) * d i := mul_pos hden (hd i)
  have hsmall : (1 + e / 2) * d i < a₀ := by
    have h := (lt_div_iff₀ hratio).mp hi
    rwa [mul_comm] at h
  obtain ⟨j, hlo, hhi⟩ := hcov ((1 + e / 2) * d i) hscale hsmall
  refine ⟨j, hlo, fun x hx => ?_⟩
  have hprod : (1 + e / 2 / (1 + e / 2)) * ((1 + e / 2) * d i) = (1 + e) * d i := by
    have hA : (1 + e / 2) ≠ 0 := ne_of_gt hden
    rw [add_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ hA]
    ring
  have h := hhi hx
  rwa [hprod] at h

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.subendRadialNesting_raySubendScale_of_subendRadialScaleCover
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W} (H : Geometry.Neck.FiniteHorn g) (ray : Geometry.EndRay H.endpoint)
    (h : SubendRadialScaleCover g H) :
    SubendRadialNesting g H (raySubendScale g H ray) :=
  subendRadialNesting_of_subendRadialScaleCover H _
    (fun i => raySubendScale_pos g H ray i) (tendsto_raySubendScale_zero g H ray) h

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.hornRadialOuterPosition_of_subendRadialScaleCover {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W}
    (H : Geometry.Neck.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (h : SubendRadialScaleCover g H) : HornRadialOuterPosition g H ray d :=
  hornRadialOuterPosition_of_subendRadialNesting H ray d hd hzero hlarge
    (subendRadialNesting_of_subendRadialScaleCover H d (fun i => (hd i).1) hzero h)

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.hornRadialPosition_of_subendRadialScaleCover {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W}
    (H : Geometry.Neck.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (h : SubendRadialScaleCover g H) : HornRadialPosition g H ray d :=
  hornRadialPosition_of_subendRadialNesting H ray d hd hzero hlarge
    (subendRadialNesting_of_subendRadialScaleCover H d (fun i => (hd i).1) hzero h)

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.nonempty_hornBarriers_of_subendRadialScaleCover {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W}
    (H : Geometry.Neck.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    (h : SubendRadialScaleCover g H) : Nonempty (Geometry.Neck.FiniteHorn.HornBarriers H ray d) :=
  finite_horn_barriers_of_subendRadialNesting H ray d hd hzero hlarge
    (subendRadialNesting_of_subendRadialScaleCover H d (fun i => (hd i).1) hzero h)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
