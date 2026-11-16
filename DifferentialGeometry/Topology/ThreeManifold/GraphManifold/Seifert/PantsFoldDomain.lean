module

public import DifferentialGeometry.Geometry.Hyperbolic.IdealTriangle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsGeometry
public import DifferentialGeometry.Geometry.Hyperbolic.ModularGroup

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane Matrix
open scoped MatrixGroups

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem pantsU₄_eq_triangleU₄ : pantsU₄ = Geometry.Hyperbolic.triangleU₄ :=
  rfl

theorem pantsGroup_eq_closure : pantsGroup = Subgroup.closure {ModularGroup.T, Geometry.Hyperbolic.triangleU₄} :=
  rfl

theorem det_wallReflection_mul_zero (i : Fin 3) : (Geometry.Hyperbolic.wallReflection i * Geometry.Hyperbolic.wallReflection 0).det = 1 :=
  Units.ext (by rw [map_mul, Units.val_mul, Geometry.Hyperbolic.val_det_wallReflection, Geometry.Hyperbolic.val_det_wallReflection,
    Units.val_one]; norm_num)

theorem exists_pantsGroup_smul_eq {w : GL (Fin 2) ℝ} (hw : w ∈ Geometry.Hyperbolic.triangleGroup) (hdet : w.det = 1) :
    ∃ γ ∈ pantsGroup, ∀ z : ℍ, w • z = γ • z :=
  Geometry.Hyperbolic.exists_mem_closure_smul_eq_of_det_eq_one hw hdet

theorem exists_triangleGroup_smul_eq {γ : SL(2, ℤ)} (hγ : γ ∈ pantsGroup) :
    ∃ w ∈ Geometry.Hyperbolic.triangleGroup, w.det = 1 ∧ ∀ z : ℍ, γ • z = w • z := by
  induction hγ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨_, mul_mem (Geometry.Hyperbolic.wallReflection_mem_triangleGroup 1) (Geometry.Hyperbolic.wallReflection_mem_triangleGroup 0),
        det_wallReflection_mul_zero 1, fun z => (Geometry.Hyperbolic.wallReflection_one_mul_zero_smul_eq z).symm⟩
    · exact ⟨_, mul_mem (Geometry.Hyperbolic.wallReflection_mem_triangleGroup 2) (Geometry.Hyperbolic.wallReflection_mem_triangleGroup 0),
        det_wallReflection_mul_zero 2, fun z => (Geometry.Hyperbolic.wallReflection_two_mul_zero_smul_eq z).symm⟩
  | one => exact ⟨1, Subgroup.one_mem _, map_one _, fun z => by rw [one_smul, one_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨w, hw, hdw, hxw⟩ := hx
    obtain ⟨v, hv, hdv, hyv⟩ := hy
    exact ⟨w * v, mul_mem hw hv, by rw [map_mul, hdw, hdv, one_mul],
      fun z => by rw [mul_smul, mul_smul, hyv, hxw]⟩
  | inv x _ hx =>
    obtain ⟨w, hw, hdw, hxw⟩ := hx
    exact ⟨w⁻¹, inv_mem hw, by rw [map_inv, hdw, inv_one],
      fun z => by rw [inv_smul_eq_iff, hxw, smul_inv_smul]⟩

def pantsDomain : Set ℍ :=
  Geometry.Hyperbolic.idealTriangle ∪ (fun z : ℍ => Geometry.Hyperbolic.wallReflection 0 • z) '' Geometry.Hyperbolic.idealTriangle

theorem exists_pantsGroup_smul_mem_pantsDomain (z : ℍ) :
    ∃ γ ∈ pantsGroup, γ • z ∈ pantsDomain := by
  obtain ⟨w, hw, hwz⟩ := Geometry.Hyperbolic.exists_smul_mem_idealTriangle z
  rcases Geometry.Hyperbolic.val_det_eq_one_or_of_mem_triangleGroup hw with h | h
  · obtain ⟨γ, hγ, hγw⟩ := exists_pantsGroup_smul_eq hw (Units.val_eq_one.mp h)
    exact ⟨γ, hγ, Or.inl (by rw [← hγw]; exact hwz)⟩
  · obtain ⟨γ, hγ, hγw⟩ := exists_pantsGroup_smul_eq
      (mul_mem (Geometry.Hyperbolic.wallReflection_mem_triangleGroup 0) hw)
      (Units.ext (by
        rw [map_mul, Units.val_mul, Geometry.Hyperbolic.val_det_wallReflection, h, Units.val_one]; norm_num))
    exact ⟨γ, hγ, Or.inr ⟨w • z, hwz, by rw [← hγw, mul_smul]⟩⟩

theorem eq_one_of_mem_pantsGroup_of_smul_mem_idealTriangle {γ : SL(2, ℤ)} (hγ : γ ∈ pantsGroup)
    {z : ℍ} (hz : z ∈ Geometry.Hyperbolic.idealTriangle) (hγz : γ • z ∈ Geometry.Hyperbolic.idealTriangle) : γ = 1 := by
  obtain ⟨w, hw, -, hγw⟩ := exists_triangleGroup_smul_eq hγ
  rw [hγw] at hγz
  exact DifferentialGeometry.Geometry.Hyperbolic.gamma1_four_free (pantsGroup_le_gamma1 hγ)
    (by rw [hγw]; exact (Geometry.Hyperbolic.smul_mem_idealTriangle hw hz hγz).1)

theorem eq_one_of_mem_pantsGroup_of_smul_mem_reflected {γ : SL(2, ℤ)} (hγ : γ ∈ pantsGroup)
    {z : ℍ} (hz : Geometry.Hyperbolic.wallReflection 0 • z ∈ Geometry.Hyperbolic.idealTriangle)
    (hγz : Geometry.Hyperbolic.wallReflection 0 • γ • z ∈ Geometry.Hyperbolic.idealTriangle) : γ = 1 := by
  obtain ⟨w, hw, -, hγw⟩ := exists_triangleGroup_smul_eq hγ
  have hw' : Geometry.Hyperbolic.wallReflection 0 * w * Geometry.Hyperbolic.wallReflection 0 ∈ Geometry.Hyperbolic.triangleGroup :=
    mul_mem (mul_mem (Geometry.Hyperbolic.wallReflection_mem_triangleGroup 0) hw) (Geometry.Hyperbolic.wallReflection_mem_triangleGroup 0)
  have h := (Geometry.Hyperbolic.smul_mem_idealTriangle hw' hz (by
    rw [mul_smul, mul_smul, Geometry.Hyperbolic.wallReflection_smul_smul, ← hγw]; exact hγz)).1
  rw [mul_smul, mul_smul, Geometry.Hyperbolic.wallReflection_smul_smul] at h
  refine DifferentialGeometry.Geometry.Hyperbolic.gamma1_four_free (pantsGroup_le_gamma1 hγ) (z := z) ?_
  have h' := congrArg (fun u : ℍ => Geometry.Hyperbolic.wallReflection 0 • u) h
  simp only [Geometry.Hyperbolic.wallReflection_smul_smul] at h'
  rw [hγw]
  exact h'

theorem mem_wall_of_smul_mem_reflected {γ : SL(2, ℤ)} (hγ : γ ∈ pantsGroup) {z : ℍ}
    (hz : z ∈ Geometry.Hyperbolic.idealTriangle) (hγz : Geometry.Hyperbolic.wallReflection 0 • γ • z ∈ Geometry.Hyperbolic.idealTriangle) :
    ∃ i, z ∈ Geometry.Hyperbolic.wall i ∧ γ • z = Geometry.Hyperbolic.wallReflection 0 • z := by
  obtain ⟨w, hw, hdet, hγw⟩ := exists_triangleGroup_smul_eq hγ
  have hw' : Geometry.Hyperbolic.wallReflection 0 * w ∈ Geometry.Hyperbolic.triangleGroup :=
    mul_mem (Geometry.Hyperbolic.wallReflection_mem_triangleGroup 0) hw
  obtain ⟨h1, h2⟩ := Geometry.Hyperbolic.smul_mem_idealTriangle hw' hz (by rw [mul_smul, ← hγw]; exact hγz)
  rcases h2 with h2 | ⟨i, hi, h2⟩
  · exfalso
    have := congrArg (fun g : GL (Fin 2) ℝ => g.det.val) h2
    simp only [map_mul, Units.val_mul, Geometry.Hyperbolic.val_det_wallReflection, hdet, Units.val_one] at this
    norm_num at this
  · refine ⟨i, hi, ?_⟩
    rw [mul_smul, ← hγw] at h1
    have h' := congrArg (fun u : ℍ => Geometry.Hyperbolic.wallReflection 0 • u) h1
    simpa only [Geometry.Hyperbolic.wallReflection_smul_smul] using h'

theorem modularT_inv_smul_of_mem_wall_one {z : ℍ} (hz : z ∈ Geometry.Hyperbolic.wall 1) :
    ModularGroup.T⁻¹ • z = Geometry.Hyperbolic.wallReflection 0 • z := by
  rw [inv_smul_eq_iff, ← Geometry.Hyperbolic.wallReflection_one_mul_zero_smul_eq, mul_smul, Geometry.Hyperbolic.wallReflection_smul_smul,
    Geometry.Hyperbolic.wallReflection_smul_of_mem_wall hz]

theorem pantsU₄_inv_smul_of_mem_wall_two {z : ℍ} (hz : z ∈ Geometry.Hyperbolic.wall 2) :
    pantsU₄⁻¹ • z = Geometry.Hyperbolic.wallReflection 0 • z := by
  rw [inv_smul_eq_iff, pantsU₄_eq_triangleU₄, ← Geometry.Hyperbolic.wallReflection_two_mul_zero_smul_eq, mul_smul,
    Geometry.Hyperbolic.wallReflection_smul_smul, Geometry.Hyperbolic.wallReflection_smul_of_mem_wall hz]

end DifferentialGeometry.Topology.ThreeManifold.Seifert
