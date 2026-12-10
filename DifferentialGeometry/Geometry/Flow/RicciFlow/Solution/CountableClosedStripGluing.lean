module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Congruence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Locality

public section

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem metric_eq_on_earlier_strip
    (depth : ℕ → ℝ) (hmono : Monotone depth)
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hnext : ∀ n, ∀ t ∈ Icc (-depth n) 0,
      (S (n + 1)).metric t = (S n).metric t)
    {n m : ℕ} (hnm : n ≤ m) {t : ℝ} (ht : t ∈ Icc (-depth n) 0) :
    (S m).metric t = (S n).metric t := by
  apply Nat.le_induction (motive := fun j _ => (S j).metric t = (S n).metric t)
    rfl (fun j hnj ih => ?_) m hnm
  exact (hnext j t ⟨(neg_le_neg (hmono hnj)).trans ht.1,ht.2⟩).trans ih

theorem exists_solution_of_coherent_closed_strips
    (depth : ℕ → ℝ) (hdepth : ∀ n, 0 < depth n) (hmono : Monotone depth)
    (hcofinal : Tendsto depth atTop atTop)
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : ∀ n, IsSolutionOn (S n) (Analysis.TimeInterval.RealTimeInterval.closed (-depth n) 0 (neg_nonpos.mpr (hdepth n).le)))
    (hnext : ∀ n, ∀ t ∈ Icc (-depth n) 0,
      (S (n + 1)).metric t = (S n).metric t) :
    ∃ G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M),
      IsSolutionOn G (Analysis.TimeInterval.RealTimeInterval.infiniteClosed 0 0 le_rfl) ∧
      (∀ n, ∀ t ∈ Icc (-depth n) 0, G.metric t = (S n).metric t) ∧
      (∀ n, IsSolutionOn G (Analysis.TimeInterval.RealTimeInterval.closed (-depth n) 0 (neg_nonpos.mpr (hdepth n).le))) ∧
      G.metric 0 = (S 0).metric 0 := by
  classical
  have hcover (t : ℝ) : ∃ n : ℕ, -depth n < t := by
    obtain ⟨n,hn⟩ := (hcofinal.eventually_gt_atTop (-t)).exists
    exact ⟨n,by linarith⟩
  choose index hindex using hcover
  let G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) :=
    { metric := fun t => (S (index t)).metric t }
  have hmatch (n : ℕ) (t : ℝ) (ht : t ∈ Icc (-depth n) 0) :
      G.metric t = (S n).metric t := by
    change (S (index t)).metric t = (S n).metric t
    have hi : t ∈ Icc (-depth (index t)) 0 := ⟨(hindex t).le,ht.2⟩
    exact (metric_eq_on_earlier_strip depth hmono S hnext
      (le_max_left (index t) n) hi).symm.trans
        (metric_eq_on_earlier_strip depth hmono S hnext
          (le_max_right (index t) n) ht)
  have hrestr (n : ℕ) : IsSolutionOn G (Analysis.TimeInterval.RealTimeInterval.closed (-depth n) 0 (neg_nonpos.mpr (hdepth n).le)) :=
    IsSolutionOn.congr_metric (g := (S n).metric) (h := G.metric)
      (hS n) (fun t ht => (hmatch n t ht).symm)
  refine ⟨G,?_,hmatch,hrestr,hmatch 0 0 ⟨neg_nonpos.mpr (hdepth 0).le,le_rfl⟩⟩
  apply isSolutionOn_of_local_time_restrictions G
  intro t ht
  refine ⟨Ioi (-depth (index t)),isOpen_Ioi,hindex t,
    Analysis.TimeInterval.RealTimeInterval.closed (-depth (index t)) 0
      (neg_nonpos.mpr (hdepth (index t)).le),?_,?_,hrestr (index t)⟩
  · intro u hu
    exact ⟨hu.2.le,hu.1⟩
  · intro u hu
    exact ⟨hu.2,hu.1⟩

variable [SigmaCompactSpace M]

theorem exists_complete_solution_of_coherent_closed_strips
    (depth : ℕ → ℝ) (hdepth : ∀ n, 0 < depth n) (hmono : Monotone depth)
    (hcofinal : Tendsto depth atTop atTop)
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : ∀ n, IsSolutionOn (S n) (Analysis.TimeInterval.RealTimeInterval.closed (-depth n) 0 (neg_nonpos.mpr (hdepth n).le)))
    (hnext : ∀ n, ∀ t ∈ Icc (-depth n) 0,
      (S (n + 1)).metric t = (S n).metric t)
    (hcomplete : ∀ n, ∀ t ∈ Icc (-depth n) 0,
      RiemannianMetricComplete ((S n).metric t)) :
    ∃ G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M),
      IsSolutionOn G (Analysis.TimeInterval.RealTimeInterval.infiniteClosed 0 0 le_rfl) ∧
      (∀ n, ∀ t ∈ Icc (-depth n) 0, G.metric t = (S n).metric t) ∧
      (∀ n, IsSolutionOn G (Analysis.TimeInterval.RealTimeInterval.closed (-depth n) 0 (neg_nonpos.mpr (hdepth n).le))) ∧
      G.metric 0 = (S 0).metric 0 ∧
      ∀ t ≤ 0, RiemannianMetricComplete (G.metric t) := by
  obtain ⟨G,hG,hmatch,hrestr,hzero⟩ :=
    exists_solution_of_coherent_closed_strips depth hdepth hmono hcofinal S hS hnext
  refine ⟨G,hG,hmatch,hrestr,hzero,?_⟩
  intro t ht
  obtain ⟨n,hn⟩ := (hcofinal.eventually_ge_atTop (-t)).exists
  have htn : t ∈ Icc (-depth n) 0 := ⟨by linarith,ht⟩
  rw [hmatch n t htn]
  exact hcomplete n t htn

end DifferentialGeometry.RicciFlow
