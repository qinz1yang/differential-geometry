module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import DifferentialGeometry.Topology.Morse.FaceTransport
public import DifferentialGeometry.Topology.Manifold.SubmersionFiber

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Topology.Ehresmann

variable {E F H Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Y] [ChartedSpace H Y]

theorem contMDiff_familySlice {h : Y × ℝ → F}
    (hh : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ h) (τ : ℝ) :
    ContMDiff I 𝓘(ℝ, F) ∞ (fun y => h (y, τ)) :=
  hh.comp (contMDiff_id.prodMk contMDiff_const)

theorem surjective_mfderiv_of_surjective_slice {G : Y × ℝ → F}
    (hG : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ G) (x : Y × ℝ)
    (hslice : Surjective (mfderiv I 𝓘(ℝ, F) (fun z => G (z, x.2)) x.1)) :
    Surjective (mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) G x) := by
  have hι : MDifferentiableAt I (I.prod 𝓘(ℝ)) (fun z : Y => (z, x.2)) x.1 :=
    ((contMDiff_id.prodMk contMDiff_const : ContMDiff I (I.prod 𝓘(ℝ)) ∞
      (fun z : Y => (z, x.2))) x.1).mdifferentiableAt (by simp)
  have hGd : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) G (x.1, x.2) :=
    (hG _).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp x.1 hGd hι
  intro v
  obtain ⟨w, hw⟩ := hslice v
  refine ⟨mfderiv I (I.prod 𝓘(ℝ)) (fun z : Y => (z, x.2)) x.1 w, ?_⟩
  have h1 : mfderiv I 𝓘(ℝ, F) (G ∘ fun z : Y => (z, x.2)) x.1 w = v := hw
  rw [hcomp] at h1
  exact h1

variable [IsManifold I ∞ Y] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]

theorem surjective_mfderiv_levelSet_time {G : Y × ℝ → F}
    (hG : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ G) (a : F)
    (hslice : ∀ x, G x = a → Surjective (mfderiv I 𝓘(ℝ, F) (fun z => G (z, x.2)) x.1)) :
    let _ := regularFiberChartedSpace G a hG
      (fun x hx => surjective_mfderiv_of_surjective_slice hG x (hslice x hx))
    ∀ s : {x : Y × ℝ // G x = a},
      Surjective (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (E × ℝ) - Module.finrank ℝ F) → ℝ) 𝓘(ℝ)
        (fun s : {x : Y × ℝ // G x = a} => s.1.2) s) := by
  dsimp only
  have hGreg : ∀ x, G x = a → Surjective (mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) G x) :=
    fun x hx => surjective_mfderiv_of_surjective_slice hG x (hslice x hx)
  let _ := regularFiberChartedSpace G a hG hGreg
  have _ : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ (E × ℝ) - Module.finrank ℝ F) → ℝ) ∞
      {x : Y × ℝ // G x = a} := regularFiberIsManifold G a hG hGreg
  intro s
  let K := Fin (Module.finrank ℝ (E × ℝ) - Module.finrank ℝ F) → ℝ
  set x : Y × ℝ := s.1 with hxdef
  have hval : MDifferentiableAt 𝓘(ℝ, K) (I.prod 𝓘(ℝ))
      (Subtype.val : {x : Y × ℝ // G x = a} → Y × ℝ) s :=
    ((contMDiff_regularFiberInclusion G a hG hGreg) s).mdifferentiableAt (by simp)
  have hGd : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) G x := (hG x).mdifferentiableAt (by simp)
  let T : K →L[ℝ] E × ℝ :=
    mfderiv 𝓘(ℝ, K) (I.prod 𝓘(ℝ)) (Subtype.val : {x : Y × ℝ // G x = a} → Y × ℝ) s
  let D : E × ℝ →L[ℝ] F := mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) G x
  have hDT : D.comp T = 0 := by
    have hc := mfderiv_comp s hGd hval
    have hconst : (G ∘ (Subtype.val : {x : Y × ℝ // G x = a} → Y × ℝ)) = fun _ => a :=
      funext fun t => t.2
    rw [hconst, mfderiv_const] at hc
    exact hc.symm
  have hle : LinearMap.range (T : K →ₗ[ℝ] E × ℝ) ≤ LinearMap.ker (D : E × ℝ →ₗ[ℝ] F) := by
    rintro _ ⟨u, rfl⟩
    change D (T u) = 0
    have := congrArg (fun L : K →L[ℝ] F => L u) hDT
    simpa using this
  have hinj : Injective T := mfderiv_regularFiberInclusion_injective G a hG hGreg s
  have hsurjD : Surjective D := hGreg x s.2
  have hrange : LinearMap.range (T : K →ₗ[ℝ] E × ℝ) = LinearMap.ker (D : E × ℝ →ₗ[ℝ] F) := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [LinearMap.finrank_range_of_inj hinj]
    have hrk := LinearMap.finrank_range_add_finrank_ker (D : E × ℝ →ₗ[ℝ] F)
    rw [LinearMap.range_eq_top.mpr hsurjD, finrank_top] at hrk
    change Module.finrank ℝ K = _
    rw [Module.finrank_fin_fun]
    omega
  let L : E →L[ℝ] E × ℝ := mfderiv I (I.prod 𝓘(ℝ)) (fun z : Y => (z, x.2)) x.1
  have hι : MDifferentiableAt I (I.prod 𝓘(ℝ)) (fun z : Y => (z, x.2)) x.1 :=
    ((contMDiff_id.prodMk contMDiff_const : ContMDiff I (I.prod 𝓘(ℝ)) ∞
      (fun z : Y => (z, x.2))) x.1).mdifferentiableAt (by simp)
  have hDL : Surjective (D.comp L) := by
    have hc := mfderiv_comp x.1 hGd hι
    intro v
    obtain ⟨w, hw⟩ := hslice x s.2 v
    refine ⟨w, ?_⟩
    have h1 : mfderiv I 𝓘(ℝ, F) (G ∘ fun z : Y => (z, x.2)) x.1 w = v := hw
    rw [hc] at h1
    exact h1
  have hsnd : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) (Prod.snd : Y × ℝ → ℝ) x :=
    mdifferentiableAt_snd
  have hPL : (ContinuousLinearMap.snd ℝ E ℝ).comp L = 0 := by
    have hc := mfderiv_comp x.1 hsnd hι
    have hconst : (Prod.snd ∘ fun z : Y => (z, x.2)) = fun _ => x.2 := rfl
    rw [hconst, mfderiv_const, mfderiv_snd] at hc
    exact hc.symm
  obtain ⟨w, hw⟩ := hDL (D ((0 : E), (1 : ℝ)))
  let V : E × ℝ := ((0 : E), (1 : ℝ)) - L w
  have hV : V ∈ LinearMap.ker (D : E × ℝ →ₗ[ℝ] F) := by
    change D V = 0
    change D (((0 : E), (1 : ℝ)) - L w) = 0
    rw [map_sub]
    change D ((0 : E), (1 : ℝ)) - (D.comp L) w = 0
    rw [hw, sub_self]
  have hVsnd : V.2 = 1 := by
    have := congrArg (fun P : E →L[ℝ] ℝ => P w) hPL
    change (L w).2 = 0 at this
    change (1 : ℝ) - (L w).2 = 1
    rw [this, sub_zero]
  rw [← hrange] at hV
  obtain ⟨u, hu⟩ := hV
  have hΦ := mfderiv_comp s hsnd hval
  intro r
  refine ⟨(show ℝ from r) • u, ?_⟩
  have h1 : mfderiv 𝓘(ℝ, K) 𝓘(ℝ) (Prod.snd ∘ (Subtype.val : {x : Y × ℝ // G x = a} → Y × ℝ)) s
      ((show ℝ from r) • u) = r := by
    rw [hΦ, mfderiv_snd]
    change ((T ((show ℝ from r) • u)) : E × ℝ).2 = r
    rw [map_smul]
    change (show ℝ from r) * (T u).2 = r
    have hTu : T u = V := hu
    rw [hTu, hVsnd, mul_one]
  exact h1

variable [T2Space Y] [SigmaCompactSpace Y]

theorem nonempty_diffeomorph_levelSet_of_compact_transport
    (h : Y × ℝ → F) (hh : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ h) (a : F)
    (hreg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a →
      Surjective (mfderiv I 𝓘(ℝ, F) (fun z => h (z, τ)) y))
    {Q : Set Y} (hQ : IsCompact Q)
    (hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → y ∈ Q) :
    let _ := regularFiberChartedSpace (fun y => h (y, 0)) a (contMDiff_familySlice hh 0)
      (hreg 0 (left_mem_Icc.mpr zero_le_one))
    let _ := regularFiberChartedSpace (fun y => h (y, 1)) a (contMDiff_familySlice hh 1)
      (hreg 1 (right_mem_Icc.mpr zero_le_one))
    Nonempty ({y : Y // h (y, 0) = a} ≃ₘ⟮𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ),
      𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)⟯ {y : Y // h (y, 1) = a}) := by
  dsimp only
  let T : Y × ℝ → ℝ := fun _ => 0
  have hreg' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) ≤ 1 + 1 / 2 →
      Surjective (mfderiv I 𝓘(ℝ, F) (fun z => h (z, τ)) y) :=
    fun τ hτ y hy _ => hreg τ hτ y hy
  have hface : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → |T (y, τ) - 1| < 1 / 2 →
      Surjective (mfderiv I 𝓘(ℝ, F × ℝ) (fun z => (h (z, τ), T (z, τ))) y) := by
    intro τ hτ y hy hbad
    norm_num [T] at hbad
  have hloc' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) ≤ 1 + 1 / 2 →
      y ∈ Q := fun τ hτ y hy _ => hloc τ hτ y hy
  obtain ⟨Ψ, -, himage, -⟩ :=
    exists_ambientDiffeomorph_sublevel_of_compact_transport h T hh contMDiff_const a 1
      (by norm_num : (0 : ℝ) < 1 / 2) hreg' hface hQ hloc'
  have himage' : Ψ '' {y | h (y, 0) = a} = {y | h (y, 1) = a} := by
    simpa only [T, zero_le_one, and_true] using himage
  let _ := regularFiberChartedSpace (fun y => h (y, 0)) a (contMDiff_familySlice hh 0)
    (hreg 0 (left_mem_Icc.mpr zero_le_one))
  let _ := regularFiberChartedSpace (fun y => h (y, 1)) a (contMDiff_familySlice hh 1)
    (hreg 1 (right_mem_Icc.mpr zero_le_one))
  have hmem0 : ∀ y : {y // h (y, 0) = a}, Ψ y.1 ∈ {y | h (y, 1) = a} := by
    intro y
    rw [← himage']
    exact ⟨y.1, y.2, rfl⟩
  have hmem1 : ∀ y : {y // h (y, 1) = a}, Ψ.symm y.1 ∈ {y | h (y, 0) = a} := by
    intro y
    have hy : y.1 ∈ Ψ '' {y | h (y, 0) = a} := by
      rw [himage']
      exact y.2
    obtain ⟨x, hx, hxy⟩ := hy
    rw [← hxy, Ψ.symm_apply_apply]
    exact hx
  let fwd : {y // h (y, 0) = a} → {y // h (y, 1) = a} :=
    fun y => ⟨Ψ y.1, hmem0 y⟩
  let inv : {y // h (y, 1) = a} → {y // h (y, 0) = a} :=
    fun y => ⟨Ψ.symm y.1, hmem1 y⟩
  let e : {y // h (y, 0) = a} ≃ {y // h (y, 1) = a} :=
    { toFun := fwd
      invFun := inv
      left_inv := by
        intro y
        apply Subtype.ext
        exact Ψ.symm_apply_apply y.1
      right_inv := by
        intro y
        apply Subtype.ext
        exact Ψ.apply_symm_apply y.1 }
  refine ⟨{ toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩
  · apply (contMDiff_regularFiber_iff (fun y => h (y, 1)) a (contMDiff_familySlice hh 1)
      (hreg 1 (right_mem_Icc.mpr zero_le_one)) fwd).mpr
    exact Ψ.contMDiff.comp (contMDiff_regularFiberInclusion (fun y => h (y, 0)) a
      (contMDiff_familySlice hh 0) (hreg 0 (left_mem_Icc.mpr zero_le_one)))
  · apply (contMDiff_regularFiber_iff (fun y => h (y, 0)) a (contMDiff_familySlice hh 0)
      (hreg 0 (left_mem_Icc.mpr zero_le_one)) inv).mpr
    exact Ψ.symm.contMDiff.comp (contMDiff_regularFiberInclusion (fun y => h (y, 1)) a
      (contMDiff_familySlice hh 1) (hreg 1 (right_mem_Icc.mpr zero_le_one)))
theorem nonempty_diffeomorph_levelSet_of_compactSpace [CompactSpace Y]
    (h : Y × ℝ → F) (hh : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ h) (a : F)
    (hreg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a →
      Surjective (mfderiv I 𝓘(ℝ, F) (fun z => h (z, τ)) y)) :
    let _ := regularFiberChartedSpace (fun y => h (y, 0)) a (contMDiff_familySlice hh 0)
      (hreg 0 (left_mem_Icc.mpr zero_le_one))
    let _ := regularFiberChartedSpace (fun y => h (y, 1)) a (contMDiff_familySlice hh 1)
      (hreg 1 (right_mem_Icc.mpr zero_le_one))
    Nonempty ({y : Y // h (y, 0) = a} ≃ₘ⟮𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ),
      𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)⟯ {y : Y // h (y, 1) = a}) :=
  nonempty_diffeomorph_levelSet_of_compact_transport h hh a hreg isCompact_univ
    (fun _ _ _ _ => mem_univ _)

end DifferentialGeometry.Topology.Ehresmann
