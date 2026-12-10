module

public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import DifferentialGeometry.Analysis.Matrix.Continuity

public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry

theorem exists_real_pos_ofReal_le {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ u : ℝ, 0 < u ∧ ENNReal.ofReal u ≤ p := by
  obtain ⟨u, hu0, hu1, hu2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hp
  exact ⟨u, ENNReal.ofReal_pos.mp hu1, hu2.le⟩

theorem exists_finset_lower {X : Type*} (f : X → ℝ≥0∞) (hf : ∀ x, 0 < f x)
    (s : Finset X) : ∃ v : ℝ, 0 < v ∧ ∀ x ∈ s, ENNReal.ofReal v ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s ha ih =>
    obtain ⟨v, hv, hvs⟩ := ih
    obtain ⟨u, hu, hua⟩ := exists_real_pos_ofReal_le (hf a)
    refine ⟨min v u, lt_min hv hu, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hua
    · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hvs x hx)

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

theorem exists_pos_le_ballVolume_of_isCompact (g : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v : ℝ, 0 < v ∧ ∀ y ∈ K,
      ENNReal.ofReal v ≤ riemannianVolumeMeasure I M g (riemannianBallOf g y ρ) := by
  classical
  have hopen : ∀ x : M, IsOpen (riemannianBallOf g x (ρ / 2)) := fun x =>
    isOpen_riemannianBallOf g x (ρ / 2)
  have hself : ∀ x : M, x ∈ riemannianBallOf g x (ρ / 2) := fun x => by
    change riemannianEDistOf g x x < ENNReal.ofReal (ρ / 2)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : M => riemannianBallOf g x (ρ / 2))
    hopen (fun x _ => mem_iUnion.mpr ⟨x, hself x⟩)
  have : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure g
  obtain ⟨v, hv, hvt⟩ := DifferentialGeometry.Geometry.exists_finset_lower
    (fun x : M => riemannianVolumeMeasure I M g (riemannianBallOf g x (ρ / 2)))
    (fun x => (hopen x).measure_pos _ ⟨x, hself x⟩) t
  refine ⟨v, hv, fun y hy => ?_⟩
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (ht hy)
  refine (hvt x hxt).trans (measure_mono fun z hz => ?_)
  change riemannianEDistOf g x y < ENNReal.ofReal (ρ / 2) at hyx
  change riemannianEDistOf g x z < ENNReal.ofReal (ρ / 2) at hz
  change riemannianEDistOf g y z < ENNReal.ofReal ρ
  calc riemannianEDistOf g y z
      ≤ riemannianEDistOf g y x + riemannianEDistOf g x z :=
        riemannianEDistOf_triangle g y x z
    _ < ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) := by
        rw [riemannianEDistOf_comm g y x]
        exact ENNReal.add_lt_add hyx hz
    _ = ENNReal.ofReal ρ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end DifferentialGeometry.Geometry.Metric
