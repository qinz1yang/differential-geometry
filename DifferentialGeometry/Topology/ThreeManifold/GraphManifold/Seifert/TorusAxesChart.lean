module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusMappingClass
public import DifferentialGeometry.Topology.Torus.Chart

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem axesComplementChart_source :
    axesComplementChart.source = (range alphaCircle ∪ range betaCircle)ᶜ := by
  ext ⟨z, w⟩
  simp only [axesComplementChart, axesComplementSource, mem_ofPred_eq, mem_compl_iff, mem_union,
    mem_range, alphaCircle, betaCircle, Prod.mk.injEq, not_or, not_exists, not_and]
  constructor
  · rintro ⟨hz, hw⟩
    exact ⟨fun _ _ h => hw h.symm, fun _ h _ => hz h.symm⟩
  · rintro ⟨hα, hβ⟩
    exact ⟨fun h => hβ w h.symm rfl, fun h => hα z rfl h.symm⟩

theorem exists_axesComplement_chart :
    ∃ e : OpenPartialHomeomorph Torus ℂ,
      e.source = (range alphaCircle ∪ range betaCircle)ᶜ ∧ e.target = univ ∧
      ContMDiffOn torusModel 𝓘(ℝ, ℂ) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) torusModel ∞ e.symm e.target :=
  ⟨axesComplementChart, axesComplementChart_source, rfl, contMDiffOn_axesComplementChart,
    contMDiffOn_axesComplementChart_symm⟩

theorem isotopic_refl_of_eqOn_nhds_axes (φ : TDiff) {V : Set Torus} (hV : IsOpen V)
    (hαβ : range alphaCircle ∪ range betaCircle ⊆ V) (hφV : ∀ p ∈ V, φ p = p) :
    IsotopicDiffeomorph φ torusRefl := by
  obtain ⟨e, hsource, htarget, he, hei⟩ := exists_axesComplement_chart
  have hK : IsCompact Vᶜ := hV.isClosed_compl.isCompact
  have hKs : Vᶜ ⊆ e.source := by
    rw [hsource]
    exact compl_subset_compl.mpr hαβ
  obtain ⟨J, hJ, hJi, hJ0, hJ1, -⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_isotopy_of_support_in_planar_chart
      e htarget he hei φ hK hKs fun x hx => hφV x (not_not.mp hx)
  exact ⟨J, hJ, hJi, hJ0, hJ1⟩

end DifferentialGeometry.Topology.ThreeManifold.Seifert
