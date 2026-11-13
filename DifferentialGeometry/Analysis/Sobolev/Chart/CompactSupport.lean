module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Separation.Regular
public import DifferentialGeometry.Analysis.Sobolev.Chart.Defs

@[expose] public section

noncomputable section

open Set _root_.Manifold

namespace DifferentialGeometry.Analysis.Sobolev.Chart

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_isOpen_chart_domain_containing_tsupport
    {P : Type*} [TopologicalSpace P]
    (α : M) {ψ : P × E → ℝ} {s : Set P}
    (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ s ×ˢ interior (extChartAt I α).target) :
    ∃ Ω : Set EuStd, IsOpen Ω ∧ IsCompact (closure Ω) ∧
      (toEuclidean (E := E)).symm '' closure Ω ⊆ (extChartAt I α).target ∧
      tsupport ψ ⊆ s ×ˢ ((toEuclidean (E := E)) ⁻¹' Ω) := by
  let e := toEuclidean (E := E)
  let K : Set EuStd := (fun z : P × E => e z.2) '' tsupport ψ
  let U : Set EuStd := e.symm ⁻¹' interior (extChartAt I α).target
  have hK : IsCompact K := hψc.image (e.continuous.comp continuous_snd)
  have hU : IsOpen U := isOpen_interior.preimage e.symm.continuous
  have hKU : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    change e.symm (e z.2) ∈ interior (extChartAt I α).target
    rw [e.symm_apply_apply]
    exact (hψs hz).2
  obtain ⟨Ω, hΩ, hKΩ, hΩU, hΩc⟩ :=
    exists_open_between_and_isCompact_closure hK hU hKU
  refine ⟨Ω, hΩ, hΩc, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact interior_subset (hΩU hy)
  · intro z hz
    exact ⟨(hψs hz).1, hKΩ ⟨z, hz, rfl⟩⟩

end DifferentialGeometry.Analysis.Sobolev.Chart

end
