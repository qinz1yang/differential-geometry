/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.HeightLevelLink
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexAvoiding
public import DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex

@[expose] public section

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem coneComplex_space_inter_fiber {p : E} {K L : Geometry.SimplicialComplex ℝ E}
    (hK : IsConeBase p K) (hL : IsConeBase p L) (ℓ : E →ₗ[ℝ] ℝ)
    (hspace : L.space = K.space ∩ {x | ℓ x = ℓ p}) :
    (coneComplex hL).space = (coneComplex hK).space ∩ {x | ℓ x = ℓ p} := by
  ext x
  constructor
  · intro hx
    rcases (mem_coneComplex_space_iff hL).mp hx with rfl | ⟨z, hz, t, ht, ht1, rfl⟩
    · exact ⟨apex_mem_coneComplex_space hK, rfl⟩
    · have hz' := hspace.subset hz
      refine ⟨(mem_coneComplex_space_iff hK).mpr (Or.inr ⟨z, hz'.1, t, ht, ht1, rfl⟩), ?_⟩
      have hzheight : ℓ z = ℓ p := hz'.2
      change ℓ (p + t • (z - p)) = ℓ p
      simp only [map_add, map_smul, map_sub, hzheight, sub_self, smul_zero, add_zero]
  · rintro ⟨hx, hheight⟩
    rcases (mem_coneComplex_space_iff hK).mp hx with rfl | ⟨z, hz, t, ht, ht1, rfl⟩
    · exact apex_mem_coneComplex_space hL
    · have hzt : ℓ z = ℓ p := by
        change ℓ (p + t • (z - p)) = ℓ p at hheight
        simp only [map_add, map_smul, map_sub, smul_eq_mul] at hheight
        have hmul : t * (ℓ z - ℓ p) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ht.ne')
      exact (mem_coneComplex_space_iff hL).mpr
        (Or.inr ⟨z, hspace.symm.subset ⟨hz, hzt⟩, t, ht, ht1, rfl⟩)

open Classical in
theorem IsConeBase.exists_coneComplex_inter_fiber [FiniteDimensional ℝ E]
    {p : E} {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsConeBase p K) (ℓ : E →ₗ[ℝ] ℝ)
    (hpoly : IsPolyhedron (K.space ∩ {x | ℓ x = ℓ p})) :
    ∃ (L : Geometry.SimplicialComplex ℝ E) (hL : IsConeBase p L), L.faces.Finite ∧
      L.space = K.space ∩ {x | ℓ x = ℓ p} ∧
      (coneComplex hL).space = (coneComplex hK).space ∩ {x | ℓ x = ℓ p} := by
  classical
  obtain ⟨R, hR, hRfin, hspace⟩ := exists_isSubdivision_restrict_space K hpoly inter_subset_left
  let _ : Finite R.faces := hRfin.to_subtype
  let L := restrict R (K.space ∩ {x | ℓ x = ℓ p})
  have hL : IsConeBase p L :=
    (hK.of_isSubdivision hR).of_faces_subset (restrict_faces_subset R _)
  exact ⟨L, hL, restrict_faces_finite R _, hspace, coneComplex_space_inter_fiber hK hL ℓ hspace⟩

end DifferentialGeometry.Topology.PiecewiseLinear

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPLBall_closedStar_inter_fiber {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {p : E} (hp : {p} ∈ K.faces)
    (ℓ : E →ₗ[ℝ] ℝ) (hD : IsPLBall (n + 1) (K.space ∩ {x | ℓ x = ℓ p})) :
    IsPLBall (n + 1) (closedStar K p ∩ {x | ℓ x = ℓ p}) := by
  classical
  obtain ⟨F, f, hFfin, hFspace, hpF, hf⟩ := exists_isPLHomeomorphOn_geometricLink_fiber K hp ℓ
  let _ : Finite F.faces := hFfin.to_subtype
  have hF : IsPLBall (n + 1) F.space := hFspace.symm ▸ hD
  let B := SimplicialComplex.geometricLink K {p}
  let _ : Finite B.faces :=
    ((Set.toFinite K.faces).subset (SimplicialComplex.geometricLink_le K {p})).to_subtype
  have hB : IsPLSphere n (B.space ∩ {x | ℓ x = ℓ p}) ∨
      IsPLBall n (B.space ∩ {x | ℓ x = ℓ p}) :=
    (isPLSphere_or_isPLBall_geometricLink_of_isPLBall F hF hpF).imp
      (fun h => h.of_isPLHomeomorphOn hf) (fun h => h.of_isPLHomeomorphOn hf)
  have hpoly : IsPolyhedron (B.space ∩ {x | ℓ x = ℓ p}) :=
    hB.elim (fun h => h.isPolyhedron) (fun h => h.isPolyhedron)
  obtain ⟨L, hL, hLfin, hLspace, hcone⟩ :=
    (isConeBase_geometricLink K (p := p)).exists_coneComplex_inter_fiber ℓ hpoly
  let _ : Finite L.faces := hLfin.to_subtype
  rw [closedStar_eq_coneComplex_space K hp, ← hcone]
  rcases hB with hsphere | hball
  · exact hL.isPLBall_of_isPLSphere (hLspace.symm ▸ hsphere)
  · exact hL.isPLBall_of_isPLBall (hLspace.symm ▸ hball)

end DifferentialGeometry.Topology.PiecewiseLinear
