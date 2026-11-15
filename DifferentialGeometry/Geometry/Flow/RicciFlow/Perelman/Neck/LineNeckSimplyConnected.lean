module

public import DifferentialGeometry.Geometry.Comparison.Splitting.IntrinsicLine
public import DifferentialGeometry.Topology.FundamentalGroup.Sphere
public import DifferentialGeometry.Geometry.Neck.LineNeckSimplyConnected

@[expose] public section
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology ENNReal ContinuousMap

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology (ThreeSpace Sphere)
open TopologicalSpace (Opens)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
  [ConnectedSpace N] [SigmaCompactSpace N]

section LineNotCompact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I ∞ X] [T2Space X]
  [ConnectedSpace X]

end LineNotCompact

theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.simplyConnectedSpace_of_line [ConnectedSpace M]
    (g : SmoothRiemannianMetric ThreeSpaceModel M) (hg : RiemannianMetricComplete g)
    (hRic : ∀ (x : M) (v : TangentSpace ThreeSpaceModel x), 0 ≤ ricciTensor g x v v)
    {gamma : ℝ → M}
    (hline : ∀ s t : ℝ, riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t|)
    {eps : ℝ} {p : M} (nk : SpatialNeck g eps p) (heps : eps ≤ 1 / 1000) :
    SimplyConnectedSpace M := by
  obtain ⟨V, hV, N, topN, chartsN, smoothN, t2N, sigmaN, connN, h, -, Phi, hinner, -⟩ :=
    Geometry.Topology.cheeger_gromoll_splitting g hg hRic hline
  let _ : TopologicalSpace N := topN
  let _ : ChartedSpace V N := chartsN
  let _ : IsManifold 𝓘(ℝ, V) ∞ N := smoothN
  let _ : T2Space N := t2N
  let _ : SigmaCompactSpace N := sigmaN
  let _ : ConnectedSpace N := connN
  have hdimV : Module.finrank ℝ V = 2 := by
    have h3 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    omega
  have hemetric : Diffeomorph.pullbackMetricCross g Phi = h.prod (euclideanMetric (E := ℝ)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [Diffeomorph.pullbackMetricCross_inner g Phi, SmoothRiemannianMetric.prod_inner]
    refine (hinner x.1 v.1 w.1 x.2 v.2 w.2).trans ?_
    change h.inner x.1 v.1 w.1 + v.2 * w.2 = h.inner x.1 v.1 w.1 + inner ℝ v.2 w.2
    rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  obtain ⟨ψ⟩ := nk.exists_diffeomorph_sphere_of_product_structure heps h hdimV Phi hemetric
  have hS2 : SimplyConnectedSpace (Sphere 2) := Topology.sphereTwoSimplyConnectedSpace
  have hN : SimplyConnectedSpace N := ψ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  have hNR : SimplyConnectedSpace (N × ℝ) := by
    let e : N × ℝ ≃ₕ N :=
      ((ContinuousMap.HomotopyEquiv.refl N).prodCongr (ContractibleSpace.hequiv_unit ℝ).some).trans
        (Homeomorph.prodUnique N Unit).toHomotopyEquiv
    exact e.simplyConnectedSpace
  exact Phi.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.simplyConnectedSpace_of_line_of_scaleMetric [ConnectedSpace M]
    (g : SmoothRiemannianMetric ThreeSpaceModel M) (hg : RiemannianMetricComplete g)
    (hRic : ∀ (x : M) (v : TangentSpace ThreeSpaceModel x), 0 ≤ ricciTensor g x v v)
    {gamma : ℝ → M}
    (hline : ∀ s t : ℝ, riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t|)
    {c : ℝ} (hc : 0 < c) {eps : ℝ} {p : M}
    (nk : SpatialNeck (DifferentialGeometry.scaleMetric c hc g) eps p)
    (heps : eps ≤ 1 / 1000) : SimplyConnectedSpace M := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  refine DifferentialGeometry.Geometry.Neck.SpatialNeck.simplyConnectedSpace_of_line (DifferentialGeometry.scaleMetric c hc g) ?_ ?_
    (gamma := fun t => gamma (t / Real.sqrt c)) ?_ nk heps
  · exact RiemannianMetricComplete.of_lower hg hc fun x v =>
      le_of_eq (scaleMetric_inner _ _ _ _ _ _).symm
  · intro x v
    rw [ricciTensor_scaleMetric]
    exact hRic x v
  · intro s t
    rw [edistOf_scale, hline, ← ENNReal.ofReal_mul hsc.le, ← sub_div, abs_div,
      abs_of_pos hsc, mul_div_cancel₀ _ hsc.ne']

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
