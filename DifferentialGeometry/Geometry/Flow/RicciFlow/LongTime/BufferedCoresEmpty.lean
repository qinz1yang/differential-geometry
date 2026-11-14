module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BufferedCores
public import DifferentialGeometry.Analysis.Asymptotics.DiagonalAccuracy
public import DifferentialGeometry.Analysis.Calculus.Limits.DiagonalAccuracy

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

def BufferedPersistentCores.ofEmpty
    {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (hempty : ∀ w : ℝ, 0 < w → ∃ T : ℝ, ∀ (t : ℝ) (ht : 0 < t), T ≤ t →
      ∀ (p : (postStage F.observation t).Carrier) (r : ℝ), 0 < r →
        curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr ht) (postMetric F.observation t)) p =
          ENNReal.ofReal r →
        ENNReal.ofReal (w * r ^ 3) ≤
          ballVolume (scaleMetric t⁻¹ (inv_pos.mpr ht) (postMetric F.observation t)) p r →
        False) :
    BufferedPersistentCores F K :=
  let T : ℝ → ℝ := fun w => if h : 0 < w then Classical.choose (hempty w h) else 0
  let hD := DifferentialGeometry.Analysis.exists_antitone_tendsto_zero_le T
  let start := Classical.choose hD
  let acc := Classical.choose (Classical.choose_spec hD)
  have hstart : 0 < start := (Classical.choose_spec (Classical.choose_spec hD)).1
  have hpos : ∀ t, start ≤ t → 0 < acc t := (Classical.choose_spec (Classical.choose_spec hD)).2.1
  have hanti : AntitoneOn acc (Ici start) := (Classical.choose_spec (Classical.choose_spec hD)).2.2.1
  have hpass : ∀ t, start ≤ t → T (acc t) ≤ t :=
    (Classical.choose_spec (Classical.choose_spec hD)).2.2.2.2
  have hdec : ∀ ε : ℝ, 0 < ε → ∃ T' : ℝ, ∀ t : ℝ, T' ≤ t → acc t < ε := by
    intro ε hε
    obtain ⟨T', hT'⟩ := Filter.eventually_atTop.1
      (((Classical.choose_spec (Classical.choose_spec hD)).2.2.2.1).eventually
        (eventually_lt_nhds hε))
    exact ⟨T', hT'⟩
  { count := 0
    model := fun i => i.elim0
    start := start
    start_pos := hstart
    accuracy := acc
    accuracy_pos := hpos
    accuracy_antitone := hanti
    accuracy_decay := hdec
    domain := fun i => i.elim0
    map := fun i => i.elim0
    smooth := fun i => i.elim0
    embedding := fun i => i.elim0
    advertised_ball := fun i => i.elim0
    exhausts := fun i => i.elim0
    disjoint := fun t ht i => i.elim0
    metric_error := fun i => i.elim0
    thick_covered := by
      intro t ht p r hr hcr hvol
      have hst := hpass t ht
      have hpt := hpos t ht
      have ht0 : 0 < t := hstart.trans_le ht
      have hT : T (acc t) = Classical.choose (hempty _ hpt) := by simp [T, hpt]
      exact (Classical.choose_spec (hempty _ hpt) t ht0 (hT ▸ hst) p r hr hcr hvol).elim
    static_patches := fun i => i.elim0
    buffer_domain := fun i => i.elim0
    buffer_error := fun i => i.elim0 }

theorem BufferedPersistentCores.ofEmpty_count
    {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (hempty : ∀ w : ℝ, 0 < w → ∃ T : ℝ, ∀ (t : ℝ) (ht : 0 < t), T ≤ t →
      ∀ (p : (postStage F.observation t).Carrier) (r : ℝ), 0 < r →
        curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr ht) (postMetric F.observation t)) p =
          ENNReal.ofReal r →
        ENNReal.ofReal (w * r ^ 3) ≤
          ballVolume (scaleMetric t⁻¹ (inv_pos.mpr ht) (postMetric F.observation t)) p r →
        False) :
    (LongTime.BufferedPersistentCores.ofEmpty F K hempty).count = 0 := rfl

end DifferentialGeometry.RicciFlow.LongTime
