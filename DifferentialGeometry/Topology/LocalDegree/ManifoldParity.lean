module

public import DifferentialGeometry.Topology.LocalDegree.EmbeddingParity

@[expose] public section

set_option autoImplicit false

open Set

noncomputable section

namespace DifferentialGeometry.LocalDegree

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

noncomputable def chartCompParity (c : OpenPartialHomeomorph M E) {U : Set E}
    (hU : IsOpen U) {F : E → M} (hF : ContinuousOn F U) (hFi : InjOn F U)
    (x : U) (hx : F x ∈ c.source) : ZMod 2 :=
  embeddingOrientationParity (hF.isOpen_inter_preimage hU c.open_source)
    (c.continuousOn.comp (hF.mono inter_subset_left) fun _ hz => hz.2)
    (c.injOn.comp (hFi.mono inter_subset_left) fun _ hz => hz.2) ⟨x, x.2, hx⟩

end DifferentialGeometry.LocalDegree
