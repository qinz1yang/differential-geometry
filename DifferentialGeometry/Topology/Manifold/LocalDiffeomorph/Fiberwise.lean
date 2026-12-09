module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ContDiffOn

public section

open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Manifold

theorem isLocalDiffeomorphAt_prod_of_injective_fderiv
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : P × E → E} {U : Set (P × E)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {z : P × E} (hz : z ∈ U)
    (hinj : Function.Injective (fderiv ℝ (fun y => F (z.1, y)) z.2)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, P × E) 𝓘(ℝ, P × E) ∞ (fun q => (q.1, F q)) z := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hFd : HasFDerivAt F (fderiv ℝ F z) z :=
    ((hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  let A := (ContinuousLinearMap.fst ℝ P E).prod (fderiv ℝ F z)
  have hA : HasFDerivAt (fun q => (q.1, F q)) A z := (hasFDerivAt_fst (p := z)).prodMk hFd
  have hs : HasFDerivAt (fun y => F (z.1, y))
      ((fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ P E)) z.2 := by
    convert! hFd.comp (f := fun y : E => (z.1, y)) z.2
      ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2)) using 1
  have hAi : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro v hv
    have hv₁ : v.1 = 0 := congrArg Prod.fst hv
    have hv₂ : fderiv ℝ F z v = 0 := congrArg Prod.snd hv
    have hslice : fderiv ℝ (fun y => F (z.1, y)) z.2 v.2 = 0 := by
      rw [hs.fderiv]
      change fderiv ℝ F z (0, v.2) = 0
      simpa only [← hv₁] using hv₂
    have hv₂zero : v.2 = 0 := hinj (hslice.trans (map_zero _).symm)
    exact Prod.ext hv₁ hv₂zero
  have hAs : Function.Surjective A := by
    intro q
    have hsE : Function.Surjective (fderiv ℝ (fun y => F (z.1, y)) z.2) :=
      LinearMap.injective_iff_surjective.mp hinj
    obtain ⟨v, hv⟩ := hsE (q.2 - fderiv ℝ F z (q.1, 0))
    rw [hs.fderiv] at hv
    change fderiv ℝ F z (0, v) = q.2 - fderiv ℝ F z (q.1, 0) at hv
    refine ⟨(q.1, v), Prod.ext rfl ?_⟩
    change fderiv ℝ F z (q.1, v) = q.2
    rw [show (q.1, v) = (q.1, 0) + (0, v) from by simp, map_add, hv]
    exact add_sub_cancel _ _
  let L : (P × E) ≃L[ℝ] (P × E) := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hAi)
    (LinearMap.range_eq_top.mpr hAs)
  exact isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    (fun q => (q.1, F q)) (contDiff_fst.contDiffOn.prodMk hF).contMDiffOn hU z hz L
      hA.hasMFDerivAt

theorem mfderiv_prodMk_fst {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {h : M × Circle → Circle} {p : M × Circle}
    (hh : MDifferentiableAt (I.prod (𝓡 1)) (𝓡 1) h p) (v : E × EuclideanSpace ℝ (Fin 1)) :
    (mfderiv (I.prod (𝓡 1)) (I.prod (𝓡 1)) (fun q => (q.1, h q)) p v).1 = v.1 := by
  rw [mfderiv_prodMk mdifferentiableAt_fst hh, mfderiv_fst]
  rfl

theorem mfderiv_prodMk_vert {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {h : M × Circle → Circle} {p : M × Circle}
    (hh : MDifferentiableAt (I.prod (𝓡 1)) (𝓡 1) h p) (w : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (I.prod (𝓡 1)) (I.prod (𝓡 1)) (fun q => (q.1, h q)) p ((0 : E), w) =
      ((0 : E), mfderiv (𝓡 1) (𝓡 1) (fun z => h (p.1, z)) p.2 w) := by
  rw [mfderiv_prodMk mdifferentiableAt_fst hh, mfderiv_fst]
  refine Prod.ext rfl ?_
  have hsum := mfderiv_prod_eq_add_apply (I := I) (I' := 𝓡 1) (I'' := 𝓡 1) (f := h) (p := p)
    (v := ((0 : E), w)) hh
  refine hsum.trans ?_
  have h0 : mfderiv I (𝓡 1) (fun z => h (z, p.2)) p.1
      (((0 : E), w) : E × EuclideanSpace ℝ (Fin 1)).1 = 0 := map_zero _
  rw [h0, zero_add]

end DifferentialGeometry.Topology.Manifold
