module

public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Analysis.Real.SumSquares
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Definitions
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Einstein

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow

universe u

private theorem continuousOn_ricci_add_metric {V : Type u} [TopologicalSpace V]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace V] [IsManifold ThreeModel ∞ V] [T2Space V]
    (g : ℝ → SmoothRiemannianMetric ThreeModel V) {a b : ℝ} (hab : a ≤ b)
    (hS : DifferentialGeometry.RicciFlow.IsSolutionOn
      ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily
        (I := ThreeModel) (M := V)) (Analysis.TimeInterval.RealTimeInterval.closed a b hab))
    {σ₀ : ℝ} (hpos : 0 < σ₀ + a) (x : V) (v w : TangentSpace ThreeModel x) :
    ContinuousOn (fun s => ricciTensor (g s) x v w + (2 * (σ₀ + s))⁻¹ * (g s).inner x v w)
      (Icc a b) := by
  have hric : ContinuousOn (fun s => metricRicciAt (g s) x (vec2 v w)) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.eval_continuous hS.ricciCont
      (P := {t : ℝ // t ∈ Icc a b}) (τ := fun p => p.1) (b := fun _ => x)
      (v := fun i _ => vec2 v w i) continuous_subtype_val (fun p => p.2) continuous_const
      (fun _ => continuous_const)
  have hmet : ContinuousOn (fun s => (g s).inner x v w) (Icc a b) :=
    hS.smoothMetric.coeff_cont x v w
  have hden : ContinuousOn (fun s : ℝ => (2 * (σ₀ + s))⁻¹) (Icc a b) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro s hs
    have := hs.1
    have : 0 < σ₀ + s := by linarith
    positivity
  have h := hric.add (hden.mul hmet)
  refine h.congr fun s _ => ?_
  simp only [metricRicciAt_apply_eq_ricciTensor, Pi.add_apply, Pi.mul_apply]

theorem ricci_eq_of_scalar_eq_of_ricci_flow {V : Type u} [TopologicalSpace V]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace V] [IsManifold ThreeModel ∞ V] [T2Space V]
    {g : ℝ → SmoothRiemannianMetric ThreeModel V} {a b σ₀ : ℝ}
    (hab : a < b) (hpos : 0 < σ₀ + a)
    (hS : DifferentialGeometry.RicciFlow.IsSolutionOn
      ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily
        (I := ThreeModel) (M := V)) (Analysis.TimeInterval.RealTimeInterval.closed a b hab.le))
    (hR : ∀ s ∈ Icc a b, ∀ x, metricScalarAt (g s) x = -3 / (2 * (σ₀ + s))) :
    ∀ s ∈ Icc a b, ∀ x (v w : TangentSpace ThreeModel x),
      ricciTensor (g s) x v w = -(2 * (σ₀ + s))⁻¹ * (g s).inner x v w := by
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := V) := { metric := g }
  have hint : ∀ s ∈ Ioo a b, ∀ x (v w : TangentSpace ThreeModel x),
      ricciTensor (g s) x v w + (2 * (σ₀ + s))⁻¹ * (g s).inner x v w = 0 := by
    intro s hs x v w
    have hsp : 0 < σ₀ + s := by linarith [hs.1]
    have he := DifferentialGeometry.RicciFlow.scalar_evolution_of_smooth_solution S
      (DifferentialGeometry.RicciFlow.smoothOfSolution S hS) (DifferentialGeometry.Geometry.Metric.Family.flowG S) (fun _ => rfl) (fun _ => rfl)
      ⟨s, hs⟩ x
    have hconst : S.scalar s = fun _ => -3 / (2 * (σ₀ + s)) := by
      funext y
      exact hR s (Ioo_subset_Icc_self hs) y
    simp only [hconst, DifferentialGeometry.Geometry.Operator.Family.laplacianAt, DifferentialGeometry.Geometry.Operator.laplacian_const,
      zero_add] at he
    have hd := he.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hf : HasDerivAt (fun r : ℝ => -3 / (2 * (σ₀ + r))) (3 / (2 * (σ₀ + s) ^ 2)) s := by
      have h1 : HasDerivAt (fun r : ℝ => 2 * (σ₀ + r)) 2 s := by
        simpa using ((hasDerivAt_id s).const_add σ₀).const_mul 2
      have h2 := (hasDerivAt_const s (-3 : ℝ)).div h1 (by positivity)
      convert h2 using 1
      field_simp
      ring
    have heq : (fun r => S.scalar r x) =ᶠ[𝓝 s] fun r : ℝ => -3 / (2 * (σ₀ + r)) := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
      exact hR r hr x
    have hu := hd.unique (hf.congr_of_eventuallyEq heq)
    have hnorm : normSq0S (g s) x 2 (metricRicciAt (g s) x) ≤ (metricScalarAt (g s) x) ^ 2 / 3 := by
      have : DifferentialGeometry.Geometry.Metric.Family.ricciNorm S s x = normSq0S (g s) x 2 (metricRicciAt (g s) x) := rfl
      rw [← this, hR s (Ioo_subset_Icc_self hs) x]
      have h2 : 2 * DifferentialGeometry.Geometry.Metric.Family.ricciNorm S s x = 3 / (2 * (σ₀ + s) ^ 2) := hu
      have : (-3 / (2 * (σ₀ + s))) ^ 2 / 3 = 3 / (4 * (σ₀ + s) ^ 2) := by
        field_simp; ring
      rw [this]
      have : 3 / (2 * (σ₀ + s) ^ 2) = 2 * (3 / (4 * (σ₀ + s) ^ 2)) := by field_simp; ring
      linarith
    have hE := ricci_eq_of_normSq_le (g s) x hnorm v w
    rw [hE, hR s (Ioo_subset_Icc_self hs) x]
    field_simp
    ring
  intro s hs x v w
  have hc := continuousOn_ricci_add_metric g hab.le hS hpos x v w
  have hzero : ricciTensor (g s) x v w + (2 * (σ₀ + s))⁻¹ * (g s).inner x v w = 0 := by
    have hcl : s ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact hs
    have hsub : Ioo a b ⊆ Icc a b := Ioo_subset_Icc_self
    have := (hc.mono hsub)
    have hmem : (fun r => ricciTensor (g r) x v w + (2 * (σ₀ + r))⁻¹ * (g r).inner x v w) s ∈
        closure ((fun r => ricciTensor (g r) x v w + (2 * (σ₀ + r))⁻¹ * (g r).inner x v w) ''
          Ioo a b) :=
      ContinuousWithinAt.mem_closure_image (hc s hs |>.mono hsub) hcl
    have himg : (fun r => ricciTensor (g r) x v w + (2 * (σ₀ + r))⁻¹ * (g r).inner x v w) ''
        Ioo a b ⊆ {0} := by
      rintro _ ⟨r, hr, rfl⟩
      exact hint r hr x v w
    have := closure_mono himg hmem
    simpa using this
  linarith

end DifferentialGeometry.RicciFlow
