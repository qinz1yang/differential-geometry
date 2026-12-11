module

public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Metric.RadialField
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.Intrinsic

@[expose] public section

noncomputable section

open Bundle Metric Set TopologicalSpace DifferentialGeometry.Geometry
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

def euclideanPolarMap (q : sphere (0 : E) 1 × ℝ) : E := q.2 • (q.1 : E)

theorem euclideanPolarMap_smooth :
    ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ (euclideanPolarMap (E := E)) :=
  contMDiff_snd.smul ((contMDiff_coe_sphere (n := n)).comp contMDiff_fst)

theorem euclideanPolarMap_mfderiv (q : sphere (0 : E) 1 × ℝ)
    (v : TangentSpace ((𝓡 n).prod 𝓘(ℝ, ℝ)) q) :
    mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) euclideanPolarMap q v =
      v.2 • (q.1 : E) + q.2 • dIncl (n := n) q.1 v.1 := by
  let f : sphere (0 : E) 1 × ℝ → ℝ := Prod.snd
  let g : sphere (0 : E) 1 × ℝ → E := fun z => (z.1 : E)
  have hf : MDifferentiableAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) f q :=
    mdifferentiableAt_snd
  have hg : MDifferentiableAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) g q :=
    ((contMDiff_coe_sphere (n := n)).comp contMDiff_fst).contMDiffAt.mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have hs := congrArg (fun D => D v) (mvfderiv_fun_smul hf hg)
  have hgc := mfderiv_comp (I := ((𝓡 n).prod 𝓘(ℝ, ℝ))) (I' := 𝓡 n)
    (I'' := 𝓘(ℝ, E)) q
    ((contMDiff_coe_sphere (n := n)).contMDiffAt.mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)) mdifferentiableAt_fst
  have hgd : mvfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) g q v = dIncl (n := n) q.1 v.1 := by
    change mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) g q v = _
    have hh := congrArg (fun D => D v) hgc
    rw [mfderiv_fst] at hh
    with_unfolding_all exact hh
  have hfd : mvfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) f q v = v.2 := by
    change (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd q v : ℝ) = _
    rw [mfderiv_snd]
    rfl
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, hgd, hfd, f, g, add_comm] at hs
  with_unfolding_all exact hs

@[simp] theorem euclideanPolarMap_norm (q : sphere (0 : E) 1 × ℝ) :
    ‖euclideanPolarMap q‖ = |q.2| := by
  simp only [euclideanPolarMap, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one]

theorem euclideanPolarMap_norm_of_pos {q : sphere (0 : E) 1 × ℝ} (hq : 0 < q.2) :
    ‖euclideanPolarMap q‖ = q.2 := by
  rw [euclideanPolarMap_norm, abs_of_pos hq]

theorem euclideanPolarMap_ne_zero {q : sphere (0 : E) 1 × ℝ} (hq : 0 < q.2) :
    euclideanPolarMap q ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [euclideanPolarMap_norm_of_pos hq]
  exact hq.ne'

def polarTargetOpen : Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩

def polarBack (x : polarTargetOpen (E := E)) : sphere (0 : E) 1 × ℝ :=
  let q := homeomorphUnitSphereProd E x
  (q.1, q.2.1)

private theorem polarBack_fst_val (x : polarTargetOpen (E := E)) :
    ((polarBack x).1 : E) = ‖(x : E)‖⁻¹ • (x : E) := by
  exact homeomorphUnitSphereProd_apply_fst_coe E x

private theorem polarBack_snd (x : polarTargetOpen (E := E)) :
    (polarBack x).2 = ‖(x : E)‖ := by
  exact homeomorphUnitSphereProd_apply_snd_coe E x

private theorem polarBack_smooth :
    ContMDiff 𝓘(ℝ, E) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ (polarBack (E := E)) := by
  have hn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun x : polarTargetOpen (E := E) => ‖(x : E)‖) := by
    intro x
    apply (contMDiffAt_subtype_iff (U := polarTargetOpen (E := E))).mpr
    exact (contDiffAt_norm ℝ (Set.mem_compl_singleton_iff.mp x.2)).contMDiffAt
  have hnorm (x : polarTargetOpen (E := E)) : ‖(x : E)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp x.2)
  have hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun x : polarTargetOpen (E := E) => ‖(x : E)‖⁻¹) := hn.inv₀ hnorm
  have hamb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (fun x : polarTargetOpen (E := E) => ((polarBack x).1 : E)) := by
    simp_rw [polarBack_fst_val]
    exact hi.smul (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := polarTargetOpen (E := E)))
  have hdir : ContMDiff 𝓘(ℝ, E) (𝓡 n) ∞
      (fun x : polarTargetOpen (E := E) => (polarBack x).1) :=
    ContMDiff.codRestrict_sphere hamb (fun x => (polarBack x).1.2)
  have hrad : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun x : polarTargetOpen (E := E) => (polarBack x).2) := by
    simpa only [polarBack_snd] using hn
  exact hdir.prodMk hrad

noncomputable def polarDefault [Nontrivial E] : sphere (0 : E) 1 × ℝ :=
  (Classical.choice (NormedSpace.sphere_nonempty_rclike ℝ
    (E := E) (r := (1 : ℝ)) zero_le_one), 0)

noncomputable def polarInverse [Nontrivial E] (x : E) : sphere (0 : E) 1 × ℝ := by
  classical
  exact if hx : x ≠ 0 then polarBack ⟨x, hx⟩ else polarDefault

private theorem polarInverse_of_ne_zero [Nontrivial E] {x : E} (hx : x ≠ 0) :
    polarInverse x = polarBack ⟨x, hx⟩ := dite_eq_left hx

def euclideanPolarDiffeomorph [Nontrivial E] :
    PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E)
      (sphere (0 : E) 1 × ℝ) E ∞ where
  toFun := euclideanPolarMap
  invFun := polarInverse
  source := {q | 0 < q.2}
  target := {0}ᶜ
  map_source' := fun q hq => euclideanPolarMap_ne_zero hq
  map_target' := fun x hx => by
    rw [polarInverse_of_ne_zero hx]
    change 0 < (polarBack ⟨x, hx⟩).2
    rw [polarBack_snd]
    exact norm_pos_iff.mpr hx
  left_inv' := fun q hq => by
    rw [polarInverse_of_ne_zero (euclideanPolarMap_ne_zero hq)]
    exact congrArg (fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) => (z.1, (z.2 : ℝ)))
      ((homeomorphUnitSphereProd E).apply_symm_apply (q.1, ⟨q.2, hq⟩))
  right_inv' := fun x hx => by
    rw [polarInverse_of_ne_zero hx]
    exact congrArg Subtype.val
      ((homeomorphUnitSphereProd E).symm_apply_apply ⟨x, hx⟩)
  open_source := isOpen_Ioi.preimage continuous_snd
  open_target := isOpen_compl_singleton
  contMDiffOn_toFun := (euclideanPolarMap_smooth (n := n)).contMDiffOn
  contMDiffOn_invFun := by
    intro x hx
    have hsub : ContMDiffAt 𝓘(ℝ, E) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
        (fun y : polarTargetOpen (E := E) => polarInverse (y : E)) ⟨x, hx⟩ := by
      have heq : (fun y : polarTargetOpen (E := E) => polarInverse (y : E)) =
          polarBack := by
        funext y
        exact polarInverse_of_ne_zero (Set.mem_compl_singleton_iff.mp y.2)
      rw [heq]
      exact (polarBack_smooth (n := n)).contMDiffAt
    exact (contMDiffAt_subtype_iff (U := polarTargetOpen (E := E))).mp hsub
      |>.contMDiffWithinAt

@[simp] theorem euclideanPolarDiffeomorph_apply [Nontrivial E]
    (q : sphere (0 : E) 1 × ℝ) :
    euclideanPolarDiffeomorph (n := n) q = euclideanPolarMap q := rfl

@[simp] theorem euclideanPolarDiffeomorph_source [Nontrivial E] :
    (euclideanPolarDiffeomorph (E := E) (n := n)).source = {q | 0 < q.2} := rfl

@[simp] theorem euclideanPolarDiffeomorph_target [Nontrivial E] :
    (euclideanPolarDiffeomorph (E := E) (n := n)).target = {0}ᶜ := rfl

theorem euclideanPolarDiffeomorph_symm_fst_val [Nontrivial E] {x : E} (hx : x ≠ 0) :
    (((euclideanPolarDiffeomorph (n := n)).symm x).1 : E) = ‖x‖⁻¹ • x := by
  change ((polarInverse x).1 : E) = _
  rw [polarInverse_of_ne_zero hx, polarBack_fst_val]

theorem euclideanPolarDiffeomorph_symm_snd [Nontrivial E] {x : E} (hx : x ≠ 0) :
    ((euclideanPolarDiffeomorph (n := n)).symm x).2 = ‖x‖ := by
  change (polarInverse x).2 = _
  rw [polarInverse_of_ne_zero hx, polarBack_snd]

theorem euclideanPolarMap_injOn :
    InjOn (euclideanPolarMap (E := E)) {q | 0 < q.2} := by
  intro q hq q' hq' h
  have hh : (⟨euclideanPolarMap q, euclideanPolarMap_ne_zero hq⟩ :
      polarTargetOpen (E := E)) = ⟨euclideanPolarMap q', euclideanPolarMap_ne_zero hq'⟩ :=
    Subtype.ext h
  have h1 : polarBack ⟨euclideanPolarMap q, euclideanPolarMap_ne_zero hq⟩ = q :=
    congrArg (fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) => (z.1, (z.2 : ℝ)))
      ((homeomorphUnitSphereProd E).apply_symm_apply (q.1, ⟨q.2, hq⟩))
  have h2 : polarBack ⟨euclideanPolarMap q', euclideanPolarMap_ne_zero hq'⟩ = q' :=
    congrArg (fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) => (z.1, (z.2 : ℝ)))
      ((homeomorphUnitSphereProd E).apply_symm_apply (q'.1, ⟨q'.2, hq'⟩))
  simpa only [h1, h2] using congrArg polarBack hh

theorem euclideanPolarMap_bijOn :
    BijOn (euclideanPolarMap (E := E)) {q | 0 < q.2} {0}ᶜ := by
  refine ⟨fun q hq => euclideanPolarMap_ne_zero hq, euclideanPolarMap_injOn, ?_⟩
  intro x hx
  refine ⟨polarBack ⟨x, hx⟩, ?_,
    congrArg Subtype.val ((homeomorphUnitSphereProd E).symm_apply_apply ⟨x, hx⟩)⟩
  change 0 < (polarBack ⟨x, hx⟩).2
  rw [polarBack_snd]
  exact norm_pos_iff.mpr hx

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

theorem metric_polar_pullback
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (psi : ℝ → ℝ)
    (hg : ∀ x : E, x ≠ 0 → ∀ v w : E,
      g.inner x v w = DifferentialGeometry.Geometry.Metric.radialBilinearField psi x v w)
    (q : Metric.sphere (0 : E) 1 × ℝ) (hq : 0 < q.2)
    (v w : TangentSpace ((𝓡 n).prod 𝓘(ℝ, ℝ)) q) :
    g.inner (DifferentialGeometry.Geometry.Metric.euclideanPolarMap q)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E)
        (DifferentialGeometry.Geometry.Metric.euclideanPolarMap (E := E)) q v)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E)
        (DifferentialGeometry.Geometry.Metric.euclideanPolarMap (E := E)) q w) =
      psi q.2 ^ 2 * (roundMetric (E := E) (n := n)).inner q.1 v.1 w.1 + v.2 * w.2 := by
  rw [DifferentialGeometry.Geometry.Metric.euclideanPolarMap_mfderiv, DifferentialGeometry.Geometry.Metric.euclideanPolarMap_mfderiv]
  change g.inner (q.2 • (q.1 : E))
    (v.2 • (q.1 : E) + q.2 • dIncl (n := n) q.1 v.1)
    (w.2 • (q.1 : E) + q.2 • dIncl (n := n) q.1 w.1) = _
  have hq1 : (q.1 : E) ≠ 0 := by
    intro h
    have hnorm : ‖(q.1 : E)‖ = 1 := norm_eq_of_mem_sphere q.1
    rw [h, norm_zero] at hnorm
    norm_num at hnorm
  rw [hg (q.2 • (q.1 : E)) (smul_ne_zero hq.ne' hq1),
    DifferentialGeometry.Geometry.Metric.radialBilinearField_polar psi (norm_eq_of_mem_sphere q.1)
      (dIncl_orth q.1 v.1) (dIncl_orth q.1 w.1) hq]
  rw [roundMetric_inner (E := E) (n := n) q.1 v.1 w.1]
  ring

end DifferentialGeometry.Geometry.Metric
