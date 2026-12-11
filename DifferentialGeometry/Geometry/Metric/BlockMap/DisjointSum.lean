module

public import DifferentialGeometry.Geometry.Metric.BlockMap

public section

namespace DifferentialGeometry.Geometry.Metric.BlockMap

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section Generic

variable {ι κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem blockRestrict_disjSum_inr (s : Finset ι) (v : BlockSpace (fun _ : ι ⊕ κ => ℝ²))
    (b : κ) : blockRestrict (s.disjSum Finset.univ) v (Sum.inr b) = v (Sum.inr b) := by
  simp only [blockRestrict_apply, Finset.inr_mem_disjSum, Finset.mem_univ, ite_true]

theorem blockRestrict_disjSum_inl {s : Finset ι} {t : ι} (ht : t ∈ s)
    (v : BlockSpace (fun _ : ι ⊕ κ => ℝ²)) :
    blockRestrict (s.disjSum (Finset.univ : Finset κ)) v (Sum.inl t) = v (Sum.inl t) := by
  simp only [blockRestrict_apply, Finset.inl_mem_disjSum, ht, ite_true]

end Generic

end DifferentialGeometry.Geometry.Metric.BlockMap
