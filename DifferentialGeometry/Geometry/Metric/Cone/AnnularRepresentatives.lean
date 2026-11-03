module

public import DifferentialGeometry.Geometry.Metric.ConeDistance

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology

namespace DifferentialGeometry.Geometry.Metric.Cone

structure AnnularConvergence (Y : Type*) [MetricSpace Y] (W : Type*) [MetricSpace W] where
  relation : ℝ → ℝ → ℕ → Set ((ℝ × Y) × W)
  error : ℝ → ℝ → ℕ → ℝ
  error_pos : ∀ a b i, 0 < error a b i
  error_zero : ∀ a b, 0 < a → a < b → Tendsto (error a b) atTop (𝓝 0)
  relation_radius : ∀ a b, 0 < a → a < b → ∀ᶠ i in atTop,
    ∀ x w, (x, w) ∈ relation a b i → x.1 ∈ Icc a b
  approximation : ∀ a b, 0 < a → a < b → ∀ᶠ i in atTop,
    ∀ x : ℝ × Y, x.1 ∈ Icc a b →
      ∃ y w, (y, w) ∈ relation a b i ∧
        _root_.Metric.coneDistance x y < error a b i

private theorem tendsto_of_compact_zero
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : X → ℝ) (hf : Continuous f) (x : X)
    (hzero : ∀ z, f z = 0 → z = x)
    (y : ℕ → X) (hy : Tendsto (fun i => f (y i)) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 x) := by
  apply (isCompact_univ : IsCompact (univ : Set X)).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun _ => mem_univ _)
  intro z _ hz
  have hcluster := hz.continuousAt_comp hf.continuousAt
  exact hzero z (eq_of_nhds_neBot (hcluster.clusterPt.mono hy))

theorem AnnularConvergence.exists_convergent_annular_representatives
    {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {W : Type*} [MetricSpace W] [Nonempty W]
    (C : AnnularConvergence Y W) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (x : ℝ × Y) (hx : x.1 ∈ Icc a b) :
    ∃ (y : ℕ → ℝ × Y) (w : ℕ → W),
      Tendsto y atTop (𝓝 x) ∧
      (∀ᶠ i in atTop, (y i, w i) ∈ C.relation a b i ∧
        _root_.Metric.coneDistance x (y i) < C.error a b i) := by
  classical
  let B := Icc a b × Y
  let P : B → ℝ × Y := fun z => (z.1.1, z.2)
  let xB : B := (⟨x.1, hx⟩, x.2)
  have hP : Continuous P :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  let good (i : ℕ) : Prop := ∃ y : B, ∃ w : W,
    (P y, w) ∈ C.relation a b i ∧
      _root_.Metric.coneDistance x (P y) < C.error a b i
  have hgood : ∀ᶠ i in atTop, good i := by
    filter_upwards [C.approximation a b ha hab, C.relation_radius a b ha hab] with i hi hrad
    obtain ⟨y, w, hyw, hnear⟩ := hi x hx
    exact ⟨(⟨y.1, hrad y w hyw⟩, y.2), w, hyw, hnear⟩
  have hchoose : ∀ i, ∃ y : B, ∃ w : W, good i →
        (P y, w) ∈ C.relation a b i ∧
          _root_.Metric.coneDistance x (P y) < C.error a b i := by
    intro i
    by_cases hi : good i
    · obtain ⟨y, w, hyw, hnear⟩ := hi
      exact ⟨y, w, fun _ => ⟨hyw, hnear⟩⟩
    · exact ⟨xB, Classical.choice inferInstance, fun h => (hi h).elim⟩
  let y : ℕ → B := fun i => Classical.choose (hchoose i)
  let w : ℕ → W := fun i => Classical.choose (Classical.choose_spec (hchoose i))
  have hy : ∀ i, good i → (P (y i), w i) ∈ C.relation a b i ∧
      _root_.Metric.coneDistance x (P (y i)) < C.error a b i :=
    fun i => Classical.choose_spec (Classical.choose_spec (hchoose i))
  have hrel : ∀ᶠ i in atTop,
      (P (y i), w i) ∈ C.relation a b i ∧
        _root_.Metric.coneDistance x (P (y i)) < C.error a b i := by
    filter_upwards [hgood] with i hi
    exact hy i hi
  have hnear : Tendsto (fun i => _root_.Metric.coneDistance x (P (y i))) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun i => Real.sqrt_nonneg _) ?_
      (C.error_zero a b ha hab)
    exact hrel.mono fun _ hi => hi.2.le
  have hyB : Tendsto y atTop (𝓝 xB) := by
    apply tendsto_of_compact_zero (fun z : B => _root_.Metric.coneDistance x (P z))
      (_root_.Metric.continuous_coneDistance.comp (continuous_const.prodMk hP)) xB ?_ y hnear
    intro z heq
    have hzpos : 0 < (P z).1 := ha.trans_le z.1.2.1
    have hp := (_root_.Metric.coneDistance_eq_zero_iff (ha.trans_le hx.1) hzpos).mp heq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hp).symm)
      (congrArg Prod.snd hp).symm
  have hyx : Tendsto (fun i => P (y i)) atTop (𝓝 x) := hP.continuousAt.tendsto.comp hyB
  exact ⟨fun i => P (y i), w, hyx, hrel⟩

theorem AnnularConvergence.tendsto_coneDistance_sub_dist_div_of_distance_close
    {Y : Type*} [MetricSpace Y] {W : Type*} [MetricSpace W]
    (C : AnnularConvergence Y W) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (d : ℕ → ℝ)
    (hclose : ∀ᶠ i in atTop, ∀ x w y z,
      (x, w) ∈ C.relation a b i → (y, z) ∈ C.relation a b i →
      |_root_.Metric.coneDistance x y - dist w z / d i| < C.error a b i)
    (x y : ℕ → ℝ × Y) (w z : ℕ → W)
    (hw : ∀ᶠ i in atTop, (x i, w i) ∈ C.relation a b i)
    (hz : ∀ᶠ i in atTop, (y i, z i) ∈ C.relation a b i) :
    Tendsto (fun i => _root_.Metric.coneDistance (x i) (y i) - dist (w i) (z i) / d i)
      atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (C.error_zero a b ha hab)
  filter_upwards [hclose, hw, hz] with i hi hwi hzi
  simpa only [Real.norm_eq_abs] using (hi (x i) (w i) (y i) (z i) hwi hzi).le

end DifferentialGeometry.Geometry.Metric.Cone
