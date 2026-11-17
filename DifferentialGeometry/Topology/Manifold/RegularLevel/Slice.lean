module

public import DifferentialGeometry.Topology.Manifold.RegularLevel.Tangent

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

theorem mfderiv_subtype_val_ne_zero_of_pair_surjective {m : ℕ} {H : Type*}
    [TopologicalSpace H] {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I ∞ Y] {g T : Y → ℝ}
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (hT : ContMDiff I 𝓘(ℝ, ℝ) ∞ T) {y : Y}
    (hy : g y = 0) (hgr : ∀ x, g x = 0 → mfderiv I 𝓘(ℝ, ℝ) g x ≠ 0)
    (hpair : Surjective fun v =>
      (mfderiv I 𝓘(ℝ, ℝ) g y v, mfderiv I 𝓘(ℝ, ℝ) T y v)) :
    let _ : ChartedSpace (MorseModel m) {z : Y // g z = 0} :=
      DifferentialGeometry.Manifold.RegularLevel.levelChartedSpace I hg hgr
    mfderiv 𝓘(ℝ, MorseModel m) 𝓘(ℝ, ℝ) (fun z : {z : Y // g z = 0} => T z.val)
      ⟨y, hy⟩ ≠ 0 := by
  let _ : ChartedSpace (MorseModel m) {z : Y // g z = 0} :=
    DifferentialGeometry.Manifold.RegularLevel.levelChartedSpace I hg hgr
  let _ : IsManifold 𝓘(ℝ, MorseModel m) ∞ {z : Y // g z = 0} :=
    DifferentialGeometry.Manifold.RegularLevel.levelIsManifold I hg hgr
  change mfderiv 𝓘(ℝ, MorseModel m) 𝓘(ℝ, ℝ)
    (fun z : {z : Y // g z = 0} => T z.val) ⟨y, hy⟩ ≠ 0
  intro hzero
  let x : {z : Y // g z = 0} := ⟨y, hy⟩
  let e₁ : TangentSpace 𝓘(ℝ, ℝ) (g y) ≃L[ℝ] ℝ :=
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (g y)
  let e₂ : TangentSpace 𝓘(ℝ, ℝ) (T y) ≃L[ℝ] ℝ :=
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (T y)
  let dg : TangentSpace I y →L[ℝ] ℝ :=
    e₁.toContinuousLinearMap.comp (mfderiv I 𝓘(ℝ, ℝ) g y)
  let dT : TangentSpace I y →L[ℝ] ℝ :=
    e₂.toContinuousLinearMap.comp (mfderiv I 𝓘(ℝ, ℝ) T y)
  obtain ⟨u, hu⟩ := hpair (e₁.symm 0, e₂.symm 1)
  have hfst : (mfderiv I 𝓘(ℝ, ℝ) g y) u = e₁.symm 0 := by
    simpa using congrArg Prod.fst hu
  have hsnd : (mfderiv I 𝓘(ℝ, ℝ) T y) u = e₂.symm 1 := by
    simpa using congrArg Prod.snd hu
  have hu1 : dg u = 0 := by
    exact (congrArg e₁ hfst).trans (by simp)
  have hu2 : dT u = 1 := by
    exact (congrArg e₂ hsnd).trans (by simp)
  have huKer : u ∈ LinearMap.ker (dg : TangentSpace I y →ₗ[ℝ] ℝ) := hu1
  have hrange := DifferentialGeometry.Manifold.RegularLevel.range_mfderiv_level_inclusion
    I hg hgr x
  have hu1' : e₁ ((mfderiv I 𝓘(ℝ, ℝ) g y) u) = 0 := hu1
  have hgzero : (mfderiv I 𝓘(ℝ, ℝ) g y) u = 0 := by
    exact e₁.injective (by simpa using hu1')
  have huRange : u ∈ LinearMap.range
      (mfderiv 𝓘(ℝ, MorseModel m) I (Subtype.val : {z : Y // g z = 0} → Y)
        x : TangentSpace 𝓘(ℝ, MorseModel m) x →ₗ[ℝ] TangentSpace I y) := by
    rw [hrange]
    exact hgzero
  obtain ⟨v, hv⟩ := huRange
  have hval : e₂ ((mfderiv 𝓘(ℝ, MorseModel m) 𝓘(ℝ, ℝ)
      (fun z : {z : Y // g z = 0} => T z.val) x) v) = 1 := by
    have hTd : MDifferentiableAt I 𝓘(ℝ, ℝ) T y := (hT y).mdifferentiableAt (by simp)
    have hvalCont : ContMDiff 𝓘(ℝ, MorseModel m) I ∞
        (Subtype.val : {z : Y // g z = 0} → Y) :=
      DifferentialGeometry.Manifold.RegularLevel.contMDiff_level_inclusion I hg hgr
    have hcomp := mfderiv_comp (x := x)
      (f := (Subtype.val : {z : Y // g z = 0} → Y)) (g := T) hTd
      ((hvalCont x).mdifferentiableAt (by simp))
    have h := congrArg (fun L => e₂ (L v)) hcomp
    change e₂ ((mfderiv 𝓘(ℝ, MorseModel m) 𝓘(ℝ, ℝ) (T ∘ Subtype.val) x) v) = 1
    rw [h]
    change dT (mfderiv 𝓘(ℝ, MorseModel m) I Subtype.val x v) = 1
    have hvv : (mfderiv 𝓘(ℝ, MorseModel m) I Subtype.val x) v = u := hv
    rw [hvv, hu2]
  have hz := congrArg (fun L => e₂ (L v)) hzero
  rw [hval] at hz
  norm_num at hz

theorem exists_open_inter_eq_connectedComponentIn_level {H : Type} [TopologicalSpace H]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel 2) H} [IsManifold I ∞ M] [I.Boundaryless]
    {f : M → ℝ} {a b : ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hab : a < b)
    (hreg : ∀ x, f x = a ∨ f x = b → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) {y : M} (hy : f y = a) :
    ∃ V : Set M, IsOpen V ∧ V ∩ f ⁻¹' {a} = connectedComponentIn (f ⁻¹' {a}) y := by
  let _ := hab
  let _ := DifferentialGeometry.Manifold.RegularLevel.levelChartedSpace (m := 1) I hf
    (fun x hx => hreg x (Or.inl hx))
  let : LocallyConnectedSpace (f ⁻¹' {a}) :=
    ChartedSpace.locallyConnectedSpace (MorseModel 1) {z : M // f z = a}
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp
    (isOpen_connectedComponent (x := (⟨y, hy⟩ : f ⁻¹' {a})))
  refine ⟨V, hV, ?_⟩
  rw [connectedComponentIn_eq_image (show y ∈ f ⁻¹' {a} from hy)]
  ext x
  constructor
  · rintro ⟨hxV, hxa⟩
    refine ⟨⟨x, hxa⟩, ?_, rfl⟩
    rw [← hVeq]
    exact hxV
  · rintro ⟨z, hz, rfl⟩
    rw [← hVeq] at hz
    exact ⟨hz, z.2⟩

end DifferentialGeometry.Topology.Manifold
