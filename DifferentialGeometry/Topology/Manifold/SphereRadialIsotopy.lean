module

public import DifferentialGeometry.Topology.Manifold.SphereRadialDiffeomorph
public import DifferentialGeometry.Analysis.Calculus.Derivative.DeterminantSign

@[expose] public section

noncomputable section
open Set Metric Manifold Module Function
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

theorem det_fderiv_sphereRadialExtension_pos_of_isotopy
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    (D : ℝ → Diffeomorph (𝓡 n) (𝓡 n) (sphere (0 : E) 1) (sphere (0 : E) 1) ∞)
    (hD : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun q : ℝ × sphere (0 : E) 1 ↦ D q.1 q.2))
    (hzero : D 0 = Diffeomorph.refl (𝓡 n) _ ∞) (p : ℝ) {x : E} (hx : x ≠ 0) :
    0 < (fderiv ℝ (sphereRadialExtension (D p)) x).toLinearMap.det := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ n
  let F : ℝ × E → E := fun q ↦ sphereRadialExtension (D q.1) q.2
  let U : Set (ℝ × E) := {q | q.2 ≠ 0}
  have hU : IsOpen U := isOpen_compl_singleton.preimage continuous_snd
  have hF : ContDiffOn ℝ ∞ F U :=
    contDiffOn_sphereRadialExtension_family (n := n) (fun t ↦ (D t : _ → _)) hD
  have hder (t : ℝ) : fderiv ℝ (sphereRadialExtension (D t)) x =
      (fderiv ℝ F (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    have hd := ((hF.contDiffAt (hU.mem_nhds (show (t, x) ∈ U from hx))).differentiableAt
      (by simp)).hasFDerivAt
    exact (hd.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv
  have hcF : Continuous (fun t : ℝ ↦ fderiv ℝ F (t, x)) :=
    (hF.continuousOn_fderiv_of_isOpen hU (by simp)).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ ↦ hx)
  have hBij (t : ℝ) : Bijective (fderiv ℝ (sphereRadialExtension (D t)) x) := by
    have hdet := det_fderiv_sphereRadialExtension_ne_zero (D t) hx
    have hker : LinearMap.ker (fderiv ℝ (sphereRadialExtension (D t)) x).toLinearMap = ⊥ := by
      by_contra h
      exact hdet ((LinearMap.det_eq_zero_iff_ker_ne_bot).mpr h)
    have hinj : Function.Injective (fderiv ℝ (sphereRadialExtension (D t)) x) :=
      LinearMap.ker_eq_bot.mp hker
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let L : ℝ → E ≃L[ℝ] E := fun t =>
    ContinuousLinearEquiv.ofBijective (fderiv ℝ (sphereRadialExtension (D t)) x)
      (LinearMap.ker_eq_bot.mpr (hBij t).1)
      (LinearMap.range_eq_top.mpr (hBij t).2)
  have hL : Continuous fun t => (L t : E →L[ℝ] E) := by
    simpa [L, ContinuousLinearEquiv.coe_ofBijective, hder] using
      (hcF.clm_comp continuous_const)
  have hL0 : L 0 = ContinuousLinearEquiv.refl ℝ E := by
    ext y
    change (L 0 : E →L[ℝ] E) y = y
    dsimp [L]
    change fderiv ℝ (sphereRadialExtension (D 0)) x y = y
    rw [hzero]
    change fderiv ℝ (sphereRadialExtension id) x y = y
    rw [sphereRadialExtension_id]
    simp
  have hpos := DifferentialGeometry.Analysis.det_pos_of_continuous_of_eq_refl hL hL0
  simpa [L, ContinuousLinearMap.det, ContinuousLinearEquiv.coe_ofBijective] using hpos p

end DifferentialGeometry.Topology.Manifold
