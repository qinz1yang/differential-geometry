module

public import DifferentialGeometry.Geometry.Coordinates.Fields.Scalar
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Geometry.Metric.SmoothMapLipschitz
public import DifferentialGeometry.Topology.MetricSpace.LocallyLipschitzProdComposition

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.ChartLipschitz

open Bundle Filter Manifold Set
open scoped Manifold ContDiff _root_.Topology ENNReal

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {T F : Type*} [PseudoMetricSpace T] [PseudoMetricSpace F]

theorem locallyLipschitzOn_chart_prod_of_edist_bound
    (g : SmoothRiemannianMetric I M) (x : M) {W : Set E}
    (hW : W ⊆ (extChartAt I x).target) {K : Set M} {J : Set T}
    (hWK : MapsTo (extChartAt I x).symm W K) {f : M × T → F}
    {C D r : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 < r)
    (hf : ∀ y ∈ K, ∀ z ∈ K, ∀ a ∈ J, ∀ b ∈ J,
      riemannianEDistOf g y z < ENNReal.ofReal r →
      dist (f (y, a)) (f (z, b)) ≤
        C * (riemannianEDistOf g y z).toReal + D * dist a b) :
    LocallyLipschitzOn (W ×ˢ J)
      (fun z : E × T => f ((extChartAt I x).symm z.1, z.2)) := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let _ : RegularSpace M := inferInstance
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  have hchart : LocallyLipschitzOn W (extChartAt I x).symm := by
    intro v hv
    have hdiff : ContMDiffWithinAt 𝓘(ℝ, E) I 1
        (extChartAt I x).symm (range I) v :=
      contMDiffWithinAt_extChartAt_symm_range x (hW hv)
    obtain ⟨L, V, hV, hLV⟩ := hdiff.exists_lipschitzOnWith I.convex_range
    exact ⟨L, V, nhdsWithin_mono v (hW.trans (extChartAt_target_subset_range x)) hV, hLV⟩
  exact locallyLipschitzOn_comp_prod_of_edist_bound hchart hWK hC hD hr hf

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem locallyLipschitzOn_chart_mul
    [I.Boundaryless] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (alpha : M) {S : Set P} {rho : M → ℝ} {ψ : P × M → ℝ}
    (hrho : ContMDiff I 𝓘(ℝ, ℝ) ∞ rho)
    (hψ : LocallyLipschitzOn (S ×ˢ (extChartAt I alpha).target)
      (fun z : P × E => ψ (z.1, (extChartAt I alpha).symm z.2))) :
    LocallyLipschitzOn (S ×ˢ (extChartAt I alpha).target)
      (fun z : P × E => rho ((extChartAt I alpha).symm z.2) *
        ψ (z.1, (extChartAt I alpha).symm z.2)) := by
  have hrhoC : ContDiffOn ℝ ∞
      (fun z : P × E => rho ((extChartAt I alpha).symm z.2))
      (univ ×ˢ (extChartAt I alpha).target) := by
    exact (Coordinates.Fields.scalarOnE_contDiffOn alpha hrho).comp
      contDiffOn_snd (fun _ hz => hz.2)
  have hrhoL : LocallyLipschitzOn (S ×ˢ (extChartAt I alpha).target)
      (fun z : P × E => rho ((extChartAt I alpha).symm z.2)) := by
    intro z hz
    have hat : ContDiffAt ℝ 1
        (fun z : P × E => rho ((extChartAt I alpha).symm z.2)) z :=
      (hrhoC.of_le (by simp)).contDiffAt
        ((isOpen_univ.prod (isOpen_extChartAt_target (I := I) alpha)).mem_nhds
          ⟨mem_univ _, hz.2⟩)
    obtain ⟨K, V, hV, hK⟩ := hat.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hK⟩
  have hmul : LocallyLipschitz (fun z : ℝ × ℝ => z.1 * z.2) :=
    (contDiff_fst.mul contDiff_snd : ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 * z.2)).locallyLipschitz
  rw [locallyLipschitzOn_iff_restrict]
  exact hmul.comp (hrhoL.restrict.prodMk hψ.restrict)

omit [IsManifold I ∞ M] in
theorem locallyLipschitzOn_chart_prod_of_contMDiff
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [IsManifold I 1 M] [I.Boundaryless]
    (alpha : M) {S : Set P} {ψ : P × M → ℝ}
    (hψ : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) 1 ψ) :
    LocallyLipschitzOn (S ×ˢ (extChartAt I alpha).target)
      (fun z : P × E => ψ (z.1, (extChartAt I alpha).symm z.2)) := by
  have hraw : ContDiffOn ℝ 1
      (fun z : P × E => ψ (z.1, (extChartAt I alpha).symm z.2))
      (univ ×ˢ (extChartAt I alpha).target) :=
    Coordinates.Fields.scalarOnE_contDiffOn_prod (f := fun t x => ψ (t, x)) alpha hψ.contMDiffOn
  intro z hz
  have hat : ContDiffAt ℝ 1
      (fun z : P × E => ψ (z.1, (extChartAt I alpha).symm z.2)) z :=
    hraw.contDiffAt
      ((isOpen_univ.prod (isOpen_extChartAt_target (I := I) alpha)).mem_nhds
        ⟨mem_univ _, hz.2⟩)
  obtain ⟨K, V, hV, hK⟩ := hat.exists_lipschitzOnWith
  exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hK⟩

end

end DifferentialGeometry.Geometry.Metric.ChartLipschitz
