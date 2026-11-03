module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import DifferentialGeometry.Geometry.Metric.Distance.Ball

@[expose] public section

noncomputable section
open Bundle Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Riemannian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_metricSpace_closedBall
    (g : SmoothRiemannianMetric I M) (q : M) {r : ℝ} :
    ∃ m : MetricSpace (riemannianClosedBallOf g q r),
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (riemannianClosedBallOf g q r)) ∧
      ∀ x y : riemannianClosedBallOf g q r,
        @dist _ m.toDist x y = (riemannianEDistOf g x y).toReal := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let _ : RegularSpace M := inferInstance
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  have hfin : ∀ x y : riemannianClosedBallOf g q r, edist x y ≠ ⊤ := by
    intro x y
    change riemannianEDistOf g (x : M) (y : M) ≠ ⊤
    apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
    calc riemannianEDistOf g (x : M) (y : M)
        ≤ riemannianEDistOf g (x : M) q + riemannianEDistOf g q (y : M) :=
          riemannianEDistOf_triangle g _ _ _
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by
        rw [riemannianEDistOf_comm g (x : M) q]
        exact add_le_add x.property y.property
  let m := EMetricSpace.toMetricSpace hfin
  exact ⟨m, rfl, fun _ _ => rfl⟩

end DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Metric

theorem isCompact_closedBall_of_mem_ball {α : Type*} [TopologicalSpace α]
    (edist : α → α → ℝ≥0∞)
    (htri : ∀ x y z, edist x z ≤ edist x y + edist y z)
    (hclosed : ∀ x (r : ℝ), IsClosed {y | edist y x ≤ ENNReal.ofReal r})
    (hopen : ∀ x (r : ℝ), IsOpen {y | edist y x < ENNReal.ofReal r})
    {x z : α} {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hK : IsCompact {y | edist y x ≤ ENNReal.ofReal (R + r)})
    (hz : edist z x < ENNReal.ofReal R) :
    {y | edist y z ≤ ENNReal.ofReal r} ⊆ {y | edist y x < ENNReal.ofReal (R + r)} ∧
      IsCompact {y | edist y z ≤ ENNReal.ofReal r} ∧
        {y | edist y z < ENNReal.ofReal r} ⊆
          interior {y | edist y x ≤ ENNReal.ofReal (R + r)} := by
  have hsub : {y | edist y z ≤ ENNReal.ofReal r} ⊆
      {y | edist y x < ENNReal.ofReal (R + r)} := by
    intro y hy
    calc
      edist y x ≤ edist y z + edist z x := htri _ _ _
      _ < ENNReal.ofReal r + ENNReal.ofReal R :=
        ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy) hy hz
      _ = ENNReal.ofReal (r + R) := (ENNReal.ofReal_add hr hR).symm
      _ = ENNReal.ofReal (R + r) := by congr 1; ring
  have hclosedsub : {y | edist y z ≤ ENNReal.ofReal r} ⊆
      {y | edist y x ≤ ENNReal.ofReal (R + r)} := fun y hy =>
    (show edist y x < ENNReal.ofReal (R + r) from hsub hy).le
  refine ⟨hsub, hK.of_isClosed_subset (hclosed z r) hclosedsub, ?_⟩
  exact (hopen z r).subset_interior_iff.mpr (by
    intro y hy
    exact (show edist y x < ENNReal.ofReal (R + r) from
      hsub (show edist y z ≤ ENNReal.ofReal r from hy.le)).le)

theorem isCompact_closedEBall_of_mem_eball {α : Type*} [PseudoEMetricSpace α] {x z : α}
    {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hK : IsCompact (Metric.closedEBall x (ENNReal.ofReal (R + r))))
    (hz : edist x z < ENNReal.ofReal R) :
    Metric.closedEBall z (ENNReal.ofReal r) ⊆ Metric.eball x (ENNReal.ofReal (R + r)) ∧
      IsCompact (Metric.closedEBall z (ENNReal.ofReal r)) ∧
        Metric.eball z (ENNReal.ofReal r) ⊆ interior (Metric.closedEBall x (ENNReal.ofReal (R + r))) := by
  have hz' : edist z x < ENNReal.ofReal R := by rwa [edist_comm] at hz
  exact isCompact_closedBall_of_mem_ball (edist := edist)
    (fun x y z => edist_triangle x y z)
    (fun x r => Metric.isClosed_closedEBall) (fun x r => Metric.isOpen_eball)
    hR hr hK hz'

end DifferentialGeometry.Geometry.Metric
