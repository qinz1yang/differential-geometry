module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
public import DifferentialGeometry.Geometry.Neck.StaticCap

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime.Cusp
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

section Neck

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]

def collarOpen (δ : ℝ) : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) := {y | 0 < y.1.2 ∧ y.1.2 < δ⁻¹}

end Neck

section Event

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}
  (R : GeometricCutoffRecord H i p) (b : (H.event i).RetainedBoundaryIndex)

theorem collar_image_subset_retained :
    Subtype.val '' ((R.static b).neck.chart '' collarOpen (R.static b).delta) ⊆
      Subtype.val '' (H.event i).transition.trace.retainedCore := by
  rintro _ ⟨q, ⟨y, hy, rfl⟩, rfl⟩
  let x : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar (R.static b).delta := ⟨y.1, hy.1.le, hy.2⟩
  have h := (R.static b).retained_point_eq x y.2
  exact ⟨(R.static b).retainedPoint x |>.1, (R.static b).retainedPoint x |>.2, h⟩

theorem collar_mem_interior_retained (y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.static b).delta)
    (hy : y ∈ collarOpen (R.static b).delta) :
    ((R.static b).neck.chart y).1 ∈
      interior (Subtype.val '' (H.event i).transition.trace.retainedCore) := by
  have hO : IsOpen (Subtype.val '' ((R.static b).neck.chart '' collarOpen (R.static b).delta)) :=
    (H.event i).incoming.terminalRegularOpen.isOpen.isOpenMap_subtype_val _
      (((R.static b).neck.isOpenEmbedding_chart).isOpenMap _
        ((isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)).inter (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)))
  exact interior_maximal (collar_image_subset_retained R b) hO ⟨_, ⟨y, hy, rfl⟩, rfl⟩

theorem collar_regularCrossing (y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.static b).delta)
    (hy : y ∈ collarOpen (R.static b).delta) :
    (H.event i).RegularCrossing ((R.static b).neck.chart y).1
      ((R.static b).inclusion ((R.static b).witness.retained ⟨y.1, hy.1.le, hy.2⟩)) := by
  obtain ⟨z, hz, hcross, hpres⟩ :=
    (H.event i).exists_oldTerminal_eq_of_mem_interior_retained R.old_eq_retained
      ((R.static b).neck.chart y) (collar_mem_interior_retained R b y hy)
  let x : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar (R.static b).delta := ⟨y.1, hy.1.le, hy.2⟩
  have hpt : z.1 = ((R.static b).retainedPoint x).1 := by
    apply Subtype.ext
    rw [← (H.event i).oldTerminal_eq z, hz]
    exact ((R.static b).retained_point_eq x y.2).symm
  have hout : (H.event i).oldOutput z =
      (R.static b).inclusion ((R.static b).witness.retained x) := by
    have h1 := (H.event i).oldOutput_eq z
    rw [hpt, (R.static b).retained_eq x] at h1
    exact (Sum.inl_injective h1).symm
  rw [← hout]
  exact hcross

theorem exists_collar_partialDiffeomorph :
    ∃ F : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.stage i.succ).Carrier ∞,
      F.source = (R.static b).neck.chart '' collarOpen (R.static b).delta ∧
      (∀ (y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.static b).delta) (hy : y ∈ collarOpen (R.static b).delta),
        F ((R.static b).neck.chart y) =
          (R.static b).inclusion ((R.static b).witness.retained ⟨y.1, hy.1.le, hy.2⟩)) ∧
      ∀ x ∈ F.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        (H.event i).outputMetric.inner (F x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F : _ → _) x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F : _ → _) x w) =
        (H.event i).terminal.metric.inner x v w := by
  let N := (R.static b).neck
  let δ := (R.static b).delta
  have hδ : 0 < δ := N.delta_pos
  let W : TopologicalSpace.Opens (H.event i).incoming.terminalRegularOpen :=
    ⟨N.chart '' collarOpen δ, (N.isOpenEmbedding_chart).isOpenMap _
      ((isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)).inter (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const))⟩
  let y₀ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ := ⟨(N.sphereMark, δ⁻¹ / 2), by
    have := inv_pos.mpr hδ
    constructor <;> simp only <;> linarith⟩
  have hy₀ : y₀ ∈ collarOpen δ := by
    have := inv_pos.mpr hδ
    constructor <;> simp only [y₀] <;> linarith
  have hW : ∀ x ∈ W, x.val ∈ interior (Subtype.val '' (H.event i).old) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [R.old_eq_retained]
    exact collar_mem_interior_retained R b y hy
  obtain ⟨F, hsrc, hcross, -, hmetric⟩ :=
    (H.event i).exists_survivor_partialDiffeomorph W ⟨N.chart y₀, y₀, hy₀, rfl⟩ hW
  refine ⟨F, hsrc, ?_, fun x hx v w => hmetric x (by rwa [hsrc] at hx) v w⟩
  intro y hy
  exact (H.event i).regularCrossing_right_unique (hcross _ ⟨y, hy, rfl⟩)
    (collar_regularCrossing R b y hy)

theorem collar_length_gt
    (hδ : p.recenterConstant * p.delta (H.time i.succ) < 1 / 100) :
    100 < ((R.static b).delta)⁻¹ := by
  have h1 : (R.static b).delta = p.recenterConstant * R.delta b.1.1 := R.recenter_delta b
  have h2 : R.delta b.1.1 ≤ p.delta (H.time i.succ) := R.delta_le b.1.1
  have hc : 0 < p.recenterConstant := by linarith [p.recenterConstant_ge_four]
  have h3 : (R.static b).delta ≤ p.recenterConstant * p.delta (H.time i.succ) := by
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 hc.le
  have hpos := (R.static b).neck.delta_pos
  rw [lt_inv_comm₀ (by norm_num) hpos]
  have : (R.static b).delta < 1 / 100 := lt_of_le_of_lt h3 hδ
  simpa using this

end Event

section Late

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem exists_late_collar (pr : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) :
    ∃ B : ℝ, ∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount)
      (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex),
      B < (F.tower.history n).toHistory.time i.succ →
        100 < (((pr.records n i).static b).delta)⁻¹ := by
  have hc : 0 < pr.parameters.recenterConstant := by
    linarith [pr.parameters.recenterConstant_ge_four]
  obtain ⟨B, hB⟩ := hdec (1 / (100 * pr.parameters.recenterConstant)) (by positivity)
  refine ⟨B, fun n i b hbt => collar_length_gt (pr.records n i) b ?_⟩
  have h := hB _ hbt
  rw [pr.accuracy_eq]
  calc pr.parameters.recenterConstant * δ _
      < pr.parameters.recenterConstant * (1 / (100 * pr.parameters.recenterConstant)) :=
        mul_lt_mul_of_pos_left h hc
    _ = 1 / 100 := by field_simp

theorem exists_late_neck_unchanged (pr : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) :
    ∃ B : ℝ, ∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount)
      (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex),
      B < (F.tower.history n).toHistory.time i.succ →
        (∀ y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ((pr.records n i).static b).delta, 0 < y.1.2 → y.1.2 < 100 →
          y ∈ collarOpen ((pr.records n i).static b).delta) ∧
        ∃ Fd : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            ((F.tower.history n).toHistory.event i).incoming.terminalRegularOpen
            ((F.tower.history n).toHistory.stage i.succ).Carrier ∞,
          Fd.source = ((pr.records n i).static b).neck.chart ''
              collarOpen ((pr.records n i).static b).delta ∧
          (∀ (y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ((pr.records n i).static b).delta)
            (hy : y ∈ collarOpen ((pr.records n i).static b).delta),
            Fd (((pr.records n i).static b).neck.chart y) =
              ((pr.records n i).static b).inclusion
                (((pr.records n i).static b).witness.retained ⟨y.1, hy.1.le, hy.2⟩)) ∧
          ∀ x ∈ Fd.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
            ((F.tower.history n).toHistory.event i).outputMetric.inner (Fd x)
                (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Fd : _ → _) x v)
                (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Fd : _ → _) x w) =
              ((F.tower.history n).toHistory.event i).terminal.metric.inner x v w := by
  obtain ⟨B, hB⟩ := exists_late_collar pr hdec
  refine ⟨B, fun n i b hbt => ⟨fun y h0 h1 => ⟨h0, h1.trans (hB n i b hbt)⟩, ?_⟩⟩
  exact exists_collar_partialDiffeomorph (pr.records n i) b

end Late

end DifferentialGeometry.RicciFlow.LongTime.Cusp
