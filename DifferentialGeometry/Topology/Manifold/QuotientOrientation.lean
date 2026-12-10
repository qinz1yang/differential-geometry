module

public import DifferentialGeometry.Geometry.Exponential.Flat.DeckTranslation

public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E H V M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem det_pos_of_orientation_of_quotient_eq
    {q : V → M} (hq : ContMDiff 𝓘(ℝ, V) I ∞ q)
    (hbij : ∀ z : V, Function.Bijective (mfderiv 𝓘(ℝ, V) I q z))
    (oM : SmoothOrientation I M)
    {T : V → V} (hT : MDifferentiable 𝓘(ℝ, V) 𝓘(ℝ, V) T)
    (hTq : ∀ z : V, q (T z) = q z) (z : V) :
    0 < LinearMap.det ((fderiv ℝ T z : V →L[ℝ] V) : V →ₗ[ℝ] V) := by
  classical
  set D : V →L[ℝ] V := fderiv ℝ T z with hD
  have hcomp : q ∘ T = q := funext hTq
  have hchain : ∀ v, mfderiv 𝓘(ℝ, V) I q (T z) (D v) = mfderiv 𝓘(ℝ, V) I q z v := by
    intro v
    have h := mfderiv_comp z ((hq (T z)).mdifferentiableAt (by simp)) (hT z)
    rw [hcomp] at h
    rw [h]
    exact congrArg (mfderiv 𝓘(ℝ, V) I q (T z))
      (congrArg (fun L : V →L[ℝ] V => L v) (mfderiv_eq_fderiv (f := T) (x := z))).symm
  have hinj : Function.Injective D := by
    intro a b hab
    apply (hbij z).1
    rw [← hchain a, ← hchain b, hab]
  have hsurj : Function.Surjective (D : V →ₗ[ℝ] V) := LinearMap.injective_iff_surjective.mp hinj
  let G : V ≃ₗ[ℝ] V := LinearEquiv.ofBijective (D : V →ₗ[ℝ] V) ⟨hinj, hsurj⟩
  let dF := differentialEquivOfBijective 𝓘(ℝ, V) I q hbij
  let O := pullbackSmoothOrientation 𝓘(ℝ, V) I q hq hbij oM
  have hO : ∀ w, O.val w = tangentOrientationEquiv (dF w).symm.toLinearEquiv (oM.val (q w)) :=
    fun w => pullbackSmoothOrientation_apply 𝓘(ℝ, V) I q hq hbij oM w
  have hdiff : (dF z).symm.toLinearEquiv = (dF (T z)).symm.toLinearEquiv.trans G.symm := by
    apply LinearEquiv.ext
    intro w
    apply (dF z).injective
    change dF z ((dF z).symm w) = dF z (G.symm ((dF (T z)).symm w))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change w = mfderiv 𝓘(ℝ, V) I q z (G.symm ((dF (T z)).symm w))
    rw [← hchain]
    have hG : D (G.symm ((dF (T z)).symm w)) = (dF (T z)).symm w :=
      G.apply_symm_apply ((dF (T z)).symm w)
    rw [hG]
    exact ((dF (T z)).apply_symm_apply w).symm
  have hkey : O.val z = Orientation.map _ G.symm (O.val (T z)) := by
    rw [hO z, hO (T z), hdiff, tangentOrientationEquiv_trans, tangentOrientationEquiv_self, hTq z]
  have hconst : O.val (T z) = O.val z := DifferentialGeometry.Geometry.Exponential.Flat.smoothOrientation_model_apply_eq O (T z) z
  rw [hconst] at hkey
  have hfix : Orientation.map (Fin (Module.finrank ℝ V)) G (O.val z) = O.val z := by
    conv_lhs => rw [hkey]
    rw [← Orientation.map_symm]
    exact Equiv.apply_symm_apply _ _
  have hpos := (Orientation.map_eq_iff_det_pos (O.val z) G (by simp)).mp hfix
  have hGD : (G : V →ₗ[ℝ] V) = (D : V →ₗ[ℝ] V) := rfl
  rwa [hGD] at hpos

theorem exists_manifoldOrientation_of_covering {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {n : ℕ} {p : X → M}
    (hsurj : Function.Surjective p) (hp : IsLocalDiffeomorph I I ∞ p)
    (hdeck : ∀ x y, p x = p y → ∃ φ : X ≃ₘ⟮I, I⟯ X, p ∘ φ = p ∧ φ x = y)
    (o : ManifoldOrientation I X n)
    (hor : ∀ φ : X ≃ₘ⟮I, I⟯ X, p ∘ φ = p → φ.preservesOrientation o o) :
    ∃ oM : ManifoldOrientation I M n, ∀ x, Orientation.map (Fin n)
      ((hp x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv (o.orientation x) =
        oM.orientation (p x) := by
  obtain rfl : Module.finrank ℝ E = n := o.dimension_eq
  have hbij : ∀ x : X, Bijective (mfderiv I I p x) := fun x =>
    ((hp x).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hdeck_eq : ∀ x y, p x = p y →
      tangentOrientationEquiv (differentialEquivOfBijective I I p hbij x).toLinearEquiv
          ((smoothOrientationOfManifoldOrientation I o).val x) =
        tangentOrientationEquiv (differentialEquivOfBijective I I p hbij y).toLinearEquiv
          ((smoothOrientationOfManifoldOrientation I o).val y) := by
    intro x y hxy
    obtain ⟨φ, hφp, rfl⟩ := hdeck x y hxy
    let Dφ : E ≃ₗ[ℝ] E := (φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    have hφ : Orientation.map (Fin (Module.finrank ℝ E)) Dφ
        ((smoothOrientationOfManifoldOrientation I o).val x) =
          (smoothOrientationOfManifoldOrientation I o).val (φ x) :=
      hor φ hφp x
    have hchain : Dφ.trans (differentialEquivOfBijective I I p hbij (φ x)).toLinearEquiv =
        (differentialEquivOfBijective I I p hbij x).toLinearEquiv := by
      apply LinearEquiv.ext
      intro v
      have h := mfderiv_comp_apply x ((hp (φ x)).mdifferentiableAt (by simp))
        (φ.mdifferentiable (by simp) x) v
      rw [hφp] at h
      have hDφ : Dφ v = mfderiv I I φ x v :=
        DFunLike.congr_fun (φ.mfderivToContinuousLinearEquiv_coe (by simp) (x := x)) v
      simp only [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
        differentialEquivOfBijective_apply]
      rw [hDφ]
      exact h.symm
    rw [← hφ, ← tangentOrientationEquiv_self, ← tangentOrientationEquiv_trans, hchain]
  obtain ⟨oM, hoM⟩ : ∃ oM : M → Orientation ℝ E (Fin (Module.finrank ℝ E)),
      ∀ x, oM (p x) =
        tangentOrientationEquiv (differentialEquivOfBijective I I p hbij x).toLinearEquiv
          ((smoothOrientationOfManifoldOrientation I o).val x) :=
    ⟨fun m => tangentOrientationEquiv
        (differentialEquivOfBijective I I p hbij (hsurj m).choose).toLinearEquiv
        ((smoothOrientationOfManifoldOrientation I o).val (hsurj m).choose),
      fun x => hdeck_eq _ _ (hsurj (p x)).choose_spec⟩
  have hloc : ∀ x : X, ∀ᶠ y in 𝓝 (p x), ∀ hy : y ∈ (chartAt H (p x)).source,
      Orientation.map _ (preferredChartTangentEquiv I (p x) y hy).toLinearEquiv (oM y) =
        Orientation.map _ (preferredChartTangentEquiv I (p x) (p x)
          (mem_chart_source H (p x))).toLinearEquiv (oM (p x)) := by
    intro x
    let S := orientationPullbackChartDomain I I p hp.contMDiff x
    let xS := orientationPullbackChartPoint I I p hp.contMDiff x
    let C : S → E ≃L[ℝ] E := coordinateDifferentialEquiv I I p hbij x
    let r : S → Orientation ℝ E (Fin (Module.finrank ℝ E)) := fun z =>
      Orientation.map _ (preferredChartTangentEquiv I x z.val z.property.1).toLinearEquiv
        ((smoothOrientationOfManifoldOrientation I o).val z.val)
    let g : S → Orientation ℝ E (Fin (Module.finrank ℝ E)) := fun z =>
      Orientation.map _ (preferredChartTangentEquiv I (p x) (p z.val) z.property.2).toLinearEquiv
        (oM (p z.val))
    have hgr : ∀ z : S, tangentOrientationEquiv (C z).symm.toLinearEquiv (g z) = r z := by
      intro z
      calc tangentOrientationEquiv (C z).symm.toLinearEquiv (g z)
          = Orientation.map _ (preferredChartTangentEquiv I x z.val z.property.1).toLinearEquiv
              (tangentOrientationEquiv
                (differentialEquivOfBijective I I p hbij z.val).symm.toLinearEquiv
                (oM (p z.val))) :=
            coordinateDifferentialEquiv_orientation_pullback I I p hbij x z (oM (p z.val))
        _ = r z := by
            rw [hoM z.val]
            exact congrArg
              (Orientation.map _ (preferredChartTangentEquiv I x z.val z.property.1).toLinearEquiv)
              (tangentOrientationEquiv_symm
                (differentialEquivOfBijective I I p hbij z.val).toLinearEquiv
                ((smoothOrientationOfManifoldOrientation I o).val z.val))
    have hgr' : ∀ z : S, g z = tangentOrientationEquiv (C z).toLinearEquiv (r z) := by
      intro z
      rw [← hgr z]
      exact (tangentOrientationEquiv_symm (C z).symm.toLinearEquiv (g z)).symm
    have hC : ContinuousAt (fun z : S => (C z : E →L[ℝ] E)) xS :=
      continuousAt_coordinateDifferentialEquiv I I p hp.contMDiff hbij x
    have hr : ∀ᶠ z in 𝓝 xS, r z = r xS :=
      (((smoothOrientationOfManifoldOrientation I o).property x).comp_continuous
        (continuous_subtype_val.subtype_mk fun z : S => z.property.1)).eventually_eq xS
    have hg : ∀ᶠ z in 𝓝 xS, g z = g xS := by
      filter_upwards [hr, tangentOrientationEquiv_eventually_eq C xS hC (r xS)] with z hz hz'
      rw [hgr' z, hgr' xS, hz, hz']
    have hW : Subtype.val '' {z : S | g z = g xS} ∈ 𝓝 x :=
      S.isOpen.isOpenMap_subtype_val.image_mem_nhds hg
    filter_upwards [hp.isOpenMap.image_mem_nhds hW] with y hy hyS
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hy
    exact hz
  have hrep : ∀ m : M, ∃ U : TopologicalSpace.Opens M,
      ∃ hU : (U : Set M) ⊆ (chartAt H m).source, m ∈ U ∧ IsLocallyConstant (fun y : U =>
        Orientation.map _ (preferredChartTangentEquiv I m y.val (hU y.property)).toLinearEquiv
          (oM y.val)) := by
    intro m
    obtain ⟨x, rfl⟩ := hsurj m
    let S : TopologicalSpace.Opens M := ⟨(chartAt H (p x)).source, (chartAt H (p x)).open_source⟩
    let mS : S := ⟨p x, mem_chart_source H (p x)⟩
    let G : S → Orientation ℝ E (Fin (Module.finrank ℝ E)) := fun y =>
      Orientation.map _ (preferredChartTangentEquiv I (p x) y.val y.property).toLinearEquiv
        (oM y.val)
    have hG : ∀ᶠ y in 𝓝 mS, G y = G mS := by
      filter_upwards [(continuous_subtype_val.tendsto mS).eventually (hloc x)] with y hy
      exact hy y.property
    obtain ⟨U, hU, hmU, hUc⟩ := locallyConstant_neighborhood_of_eventually_eq S mS G hG
    exact ⟨U, hU, hmU, hUc⟩
  obtain ⟨O, hO⟩ := exists_manifoldOrientation_eq_of_smoothOrientation I
    (smoothOrientationOfLocalRepresentations I oM hrep)
  refine ⟨O, fun x => ?_⟩
  have hdp : ((hp x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv =
      (differentialEquivOfBijective I I p hbij x).toLinearEquiv :=
    LinearEquiv.ext fun _ => rfl
  rw [hdp, hO]
  change Orientation.map (Fin (Module.finrank ℝ E))
      (differentialEquivOfBijective I I p hbij x).toLinearEquiv
      ((smoothOrientationOfManifoldOrientation I o).val x) = oM (p x)
  rw [← tangentOrientationEquiv_self, hoM x]

end DifferentialGeometry.Topology.Manifold
