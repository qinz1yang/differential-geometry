module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic

@[expose] public section

set_option autoImplicit false

open scoped Manifold Topology ContDiff
open Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : WithTop ℕ∞} [ContMDiffVectorBundle n F V I]

omit [ContMDiffVectorBundle n F V I] in
theorem ContMDiffOn.contDiffWithinAt_fixed_spatial
    {w : (p : M × ℝ) → V p.1} {U : Set (M × ℝ)}
    (hw : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, F)) n
      (fun p : M × ℝ => TotalSpace.mk' F p.1 (w p)) U)
    {x : M} {s : Set ℝ} (hsU : ∀ u ∈ s, (x, u) ∈ U) {t : ℝ} (ht : t ∈ s) :
    ContDiffWithinAt ℝ n (fun u : ℝ => (show V x from w (x, u))) s t := by
  classical
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  have hcoord : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) n
      (fun p : M × ℝ => (e ⟨p.1, w p⟩).2) U (x, t) := by
    have h := (Bundle.contMDiffWithinAt_totalSpace
      (F := F) (E := V) (IB := I) (IM := I.prod 𝓘(ℝ, ℝ))
      (f := fun p : M × ℝ => TotalSpace.mk' F p.1 (w p))
      (s := U) (x₀ := (x, t))).mp (hw (x, t) (hsU t ht)) |>.2
    simpa [e] using h
  have hslice : ContMDiffWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) n
      (fun u : ℝ => (x, u)) s t :=
    contMDiffWithinAt_const.prodMk contMDiffWithinAt_id
  have hcomp := hcoord.comp t hslice (fun u hu => hsU u hu)
  rw [contMDiffWithinAt_iff_contDiffWithinAt] at hcomp
  have hcoordTime' : ContDiffWithinAt ℝ n
      (fun u => e.continuousLinearMapAt ℝ x (w (x, u))) s t := by
    convert hcomp using 1
    funext u
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hx]
    rfl
  have hback := (e.symmL ℝ x).contDiff.comp_contDiffWithinAt hcoordTime'
  exact hback.congr (fun u _ => (e.symmL_continuousLinearMapAt hx (w (x, u))).symm)
    (e.symmL_continuousLinearMapAt hx (w (x, t))).symm


