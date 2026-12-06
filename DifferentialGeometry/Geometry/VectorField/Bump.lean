module

public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Geometry.Manifold.Algebra.Structures

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry

def dfV {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (V : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x))

theorem continuousOn_dfV
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    {L : M → ℝ} {W : Set M} (hW : IsOpen W) (hL : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ L W) :
    ContinuousOn (dfV L V) W := by
  have hcont : ContinuousOn (tangentMapWithin I 𝓘(ℝ, ℝ) L W)
      (Bundle.TotalSpace.proj ⁻¹' W) :=
    hL.continuousOn_tangentMapWithin (by simp) hW.uniqueMDiffOn
  have hσ : ContinuousOn (fun x => (⟨x, V x⟩ : TangentBundle I M)) W :=
    hV.continuous.continuousOn
  have h1 : ContinuousOn (fun x => ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ))
      (tangentMapWithin I 𝓘(ℝ, ℝ) L W (⟨x, V x⟩ : TangentBundle I M))).2) W :=
    continuous_snd.comp_continuousOn
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp_continuousOn
        (hcont.comp hσ (fun x hx => hx)))
  refine h1.congr fun x hx => ?_
  change dfV L V x = mfderivWithin I 𝓘(ℝ, ℝ) L W x (V x)
  rw [mfderivWithin_of_isOpen hW hx]
  rfl

theorem exists_vector_field_dfV_pos_of_compact
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ E]
    {L : M → ℝ} (hL : ContMDiff I 𝓘(ℝ, ℝ) ∞ L)
    {D : (x : M) → TangentSpace I x}
    (hD : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, D x⟩ : TangentBundle I M)))
    (hDc : IsCompact (tsupport D))
    {E0 U K : Set M} (hE0 : IsCompact E0) (hK : IsCompact K) (hE0K : E0 ⊆ interior K)
    (hE0eq : ∀ x ∈ U, dfV L D x ≤ 0 → x ∈ E0)
    {W : (x : M) → TangentSpace I x}
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, W x⟩ : TangentBundle I M)))
    (hWle : ∀ x : M, dfV L W x ≤ 0)
    (hWunit : ∀ x ∈ E0, dfV L W x = -1) :
    ∃ V' : (x : M) → TangentSpace I x, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun x => (⟨x, V' x⟩ : TangentBundle I M)) ∧ IsCompact (tsupport V') ∧
      (∀ x ∉ K, V' x = D x) ∧ ∀ x ∈ U, 0 < dfV L V' x := by
  classical
  have hgcD : Continuous (dfV L D) :=
    continuousOn_univ.1 (continuousOn_dfV hD isOpen_univ hL.contMDiffOn)
  obtain ⟨B, hB⟩ := hE0.exists_bound_of_continuousOn hgcD.continuousOn
  have : NormalSpace M := by
    have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    infer_instance
  obtain ⟨κ, hκ1, hκ0, hκ01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I
    (n := (⊤ : ℕ∞)) hE0.isClosed hE0K
  set c : ℝ := |B| + 1 with hc
  have hcpos : 0 < c := by positivity
  set V' : (x : M) → TangentSpace I x := fun x => D x + (-(c * κ x)) • W x with hV'def
  have hV's : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, V' x⟩ : TangentBundle I M)) :=
    hD.add_section ((contMDiff_const.mul κ.contMDiff).neg.smul_section hW)
  have hV'K : ∀ x ∉ K, V' x = D x := by
    intro x hx
    simp [hV'def, hκ0 x hx]
  have hdfV' : ∀ x : M, dfV L V' x = dfV L D x + (-(c * κ x)) * dfV L W x := by
    intro x
    simp only [hV'def, dfV, map_add, map_smul, smul_eq_mul]
  have hpos : ∀ x ∈ U, 0 < dfV L V' x := by
    intro x hxU
    by_cases hle : dfV L D x ≤ 0
    · have hxE : x ∈ E0 := hE0eq x hxU hle
      have hk : κ x = 1 := hκ1.self_of_nhdsSet x hxE
      have hw : dfV L W x = -1 := hWunit x hxE
      have hBx : ‖dfV L D x‖ ≤ B := hB x hxE
      have hBx' : -|B| ≤ dfV L D x := by
        rw [Real.norm_eq_abs] at hBx
        linarith [neg_abs_le (dfV L D x), le_abs_self B]
      rw [hdfV', hk, hw]
      have hc' : c = |B| + 1 := hc
      linarith only [hBx', hc']
    · push Not at hle
      have hk : 0 ≤ κ x := (hκ01 x).1
      have hw : dfV L W x ≤ 0 := hWle x
      have h1 : 0 ≤ (-(c * κ x)) * dfV L W x := by
        have h2 : 0 ≤ c * κ x := mul_nonneg hcpos.le hk
        have h3 : (-(c * κ x)) * dfV L W x = (c * κ x) * (-dfV L W x) := by ring
        rw [h3]
        exact mul_nonneg h2 (by linarith)
      rw [hdfV']
      linarith only [hle, h1]
  have hcomp : IsCompact (tsupport V') := by
    refine (hDc.union hK).of_isClosed_subset isClosed_closure ?_
    refine closure_minimal ?_ (hDc.union hK).isClosed
    intro x hx
    by_cases hxK : x ∈ K
    · exact Or.inr hxK
    · left
      have hxDne : D x ≠ 0 := by
        intro h0
        exact hx (by rw [hV'K x hxK]; exact h0)
      exact subset_closure (Function.mem_support.mpr hxDne)
  exact ⟨V', hV's, hcomp, hV'K, hpos⟩

end DifferentialGeometry.Geometry
