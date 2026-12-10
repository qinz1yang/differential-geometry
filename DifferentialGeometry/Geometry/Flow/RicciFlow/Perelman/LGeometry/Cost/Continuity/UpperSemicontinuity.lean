module

public import Mathlib.Topology.Semicontinuity.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.CompleteManifoldExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.UpperSupport.Action
public import DifferentialGeometry.Analysis.Calculus.UpperSupport.Semicontinuity

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Filter _root_.Manifold Set
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped ContDiff _root_.Manifold _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem upperSemicontinuous_lCost_of_complete_bounded_curvature
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (K T : ℝ) (hg : RiemannianMetricComplete (I := I) (S.metric T))
    (x : M) (tau : ℝ) (htau : 0 < tau)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K) :
    UpperSemicontinuous (fun y : M ↦ lCost S T x y tau) := by
  apply UpperSemicontinuous.of_forall_exists_upper_support
  intro y
  by_cases hdim : Module.finrank ℝ E = 0
  · let _ : Subsingleton E := Module.finrank_zero_iff.mp hdim
    let _ : Subsingleton H := I.injective.subsingleton
    let _ : DiscreteTopology M := ChartedSpace.discreteTopology H M
    exact ⟨Set.univ, univ_mem, (fun z : M ↦ lCost S T x z tau),
      continuous_of_discreteTopology.continuousOn, rfl, fun z _ ↦ le_refl _⟩
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  let _ : T2Space (TangentBundle I M) := inferInstance
  let b : ℝ := Real.sqrt tau
  have hb : 0 < b := Real.sqrt_pos.2 htau
  have hb2 : b ^ 2 = tau := Real.sq_sqrt htau.le
  by_cases hreach : ∃ alpha : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧ alpha 0 = x ∧ alpha b = y
  · obtain ⟨alpha₀, halpha₀, ha₀, hb₀⟩ := hreach
    obtain ⟨Z, hmin, hExp⟩ :=
      exists_lMinimizingVector_rm (I := I) S hS K T hg tau htau hreg hRm
        x y alpha₀ halpha₀ ha₀ hb₀
    let s0 : Real := Real.sqrt tau / 2
    have hs00 : 0 < s0 := by
      exact div_pos (Real.sqrt_pos.2 htau) (by norm_num)
    have hs0b : s0 < Real.sqrt tau := by
      exact div_two_lt_of_pos (Real.sqrt_pos.2 htau)
    obtain ⟨U, hUopen, hcenter, F, hF, hFcenter, hupper⟩ :=
      exists_contMDiffOn_lCost_upper_support (IM := I) S hS K T x hmin hreg hRm hs00 hs0b
    have hyU : y ∈ U := by
      rw [← hExp]
      exact hcenter
    have hFy : F y = lCost S T x y tau := by
      simpa only [hExp] using hFcenter
    exact ⟨U, hUopen.mem_nhds hyU, F, hF.continuousOn, hFy, hupper⟩
  · have hregSq : ∀ s ∈ Icc (0 : ℝ) b, T - s ^ 2 ∈ D.regular := by
      intro s hs
      apply hreg
      have hs2 : s ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hs.1 hb.le).2 hs.2
      constructor <;> nlinarith [sq_nonneg s]
    have hno : ¬ ∃ alpha : ℝ → M,
        ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧ alpha 0 = x ∧
          alpha b = (extChartAt I y).symm (extChartAt I y y) := by
      simpa only [extChartAt_to_inv] using hreach
    obtain ⟨ε, hε, hnoBall⟩ := lNoCurve_nhds S hS x b hb y
      (mem_extChartAt_target y) hno
    have hyCost : lCost S T x y tau = 0 := by
      rw [← hb2]
      exact lCost_zero_no_curve S T x y b hb hreach
    refine ⟨(extChartAt I y) ⁻¹' Metric.ball (extChartAt I y y) ε ∩
        (extChartAt I y).source, ?_, (fun _ : M ↦ (0 : ℝ)),
      continuous_const.continuousOn, ?_, ?_⟩
    · exact inter_mem
        ((continuousAt_extChartAt (I := I) y).preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)))
        ((isOpen_extChartAt_source (I := I) y).mem_nhds (mem_extChartAt_source y))
    · simp only [hyCost]
    · intro z hz
      obtain ⟨hzball, hzsrc⟩ := hz
      have hzCost : lCost S T x z tau = 0 := by
        rw [← (extChartAt I y).left_inv hzsrc, ← hb2]
        exact lCost_zero_no_curve S T x ((extChartAt I y).symm (extChartAt I y z))
          b hb (hnoBall (extChartAt I y z) hzball)
      simp only [hzCost, le_refl]

end DifferentialGeometry.RicciFlow.Perelman
