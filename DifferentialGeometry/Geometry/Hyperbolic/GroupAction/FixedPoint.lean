module

public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.EquivariantMaps.Existence

public section

noncomputable section

open DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal

namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Hyperbolic
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel

theorem exists_fixed_point_dist_le_of_forall_dist_le {n : ℕ} (hn : 1 ≤ n)
    (D : Subgroup (PO n 1)) [Finite D] (x : HUpper n) {R : ℝ}
    (hR : ∀ γ : D, dist ((poMulAction hn).smul (γ : PO n 1) x) x ≤ R) :
    ∃ q : HUpper n, (∀ γ : D, (poMulAction hn).smul (γ : PO n 1) q = q) ∧
      dist x q ≤ R := by
  classical
  let := poMulAction hn
  obtain ⟨g, hg⟩ := exists_po_smul_basepoint hn x
  change g • basepointH = x at hg
  let E := D.map (MulAut.conj g⁻¹).toMonoidHom
  let : Finite E := EquivariantMaps.finite_subgroupMap _ D
  let : Fintype E := Fintype.ofFinite E
  have hbound : EquivariantMaps.orbitRadius hn E ≤ R := by
    apply Finset.sup'_le
    intro a _
    obtain ⟨b, hb, he⟩ := a.property
    change g⁻¹ * b * (g⁻¹)⁻¹ = (a : PO n 1) at he
    rw [inv_inv] at he
    change dist basepointH ((a : PO n 1) • basepointH) ≤ R
    rw [← he]
    calc
      dist basepointH ((g⁻¹ * b * g) • basepointH) =
          dist (g • basepointH) (g • ((g⁻¹ * b * g) • basepointH)) :=
        (po_dist_smul hn g _ _).symm
      _ = dist x (b • x) := by simp only [mul_smul, smul_inv_smul, hg]
      _ ≤ R := by rw [dist_comm]; exact hR ⟨b, hb⟩
  obtain ⟨q, hq, hdist⟩ := EquivariantMaps.exists_fixed_point_of_finite_subgroup hn E
  refine ⟨g • q, ?_, ?_⟩
  · intro γ
    have hm : g⁻¹ * (γ : PO n 1) * g ∈ E := ⟨γ, γ.property, by simp⟩
    have he := hq _ hm
    change (γ : PO n 1) • (g • q) = g • q
    calc
      (γ : PO n 1) • (g • q) = g • ((g⁻¹ * (γ : PO n 1) * g) • q) := by
        simp only [mul_smul, smul_inv_smul]
      _ = g • q := by rw [he]
  · have hd : dist q basepointH ≤ EquivariantMaps.orbitRadius hn E := by
      simpa only [Subgroup.coe_one, one_smul] using hdist 1
    rw [← hg, po_dist_smul hn, dist_comm]
    exact hd.trans hbound

end DifferentialGeometry.Geometry.Hyperbolic
