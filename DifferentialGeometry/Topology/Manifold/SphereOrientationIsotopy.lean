module

public import DifferentialGeometry.Analysis.ODE.Flow.Planar.CompactPointMotion
public import DifferentialGeometry.Analysis.ODE.Flow.Planar.PlanarIsotopyJacobian
public import DifferentialGeometry.Topology.Manifold.ChartCentering
public import DifferentialGeometry.Topology.Manifold.ChartSupportedExtension
public import DifferentialGeometry.Topology.Manifold.CompactPlanarIsotopy
public import DifferentialGeometry.Topology.Manifold.PlanarChartGermIsotopy
public import DifferentialGeometry.Topology.Manifold.SpherePlanarChart
public import DifferentialGeometry.Topology.Manifold.SpherePointIsotopy
public import DifferentialGeometry.Topology.Manifold.SphereRadialChartSign
public import DifferentialGeometry.Topology.Manifold.SphereRadialIsotopy

@[expose] public section

noncomputable section
open Set Metric Filter Topology Manifold Module
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

section ChartSupportedDiffeomorph

open Set Manifold
open scoped ContDiff

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ F H}

theorem exists_compactly_supported_chart_representative
    (e : OpenPartialHomeomorph M E) (htarget : e.target = univ)
    (he : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target)
    (f : Diffeomorph I I M M ∞) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ e.source)
    (hfix : ∀ x, x ∉ K → f x = x) :
    ∃ g : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      (∀ z, g z = e (f (e.symm z))) ∧
      (∀ z, g.symm z = e (f.symm (e.symm z))) ∧
      HasCompactSupport (fun z ↦ g z - z) ∧
      ∀ x ∈ e.source, e.symm (g (e x)) = f x := by
  have hfixi (x : M) (hx : x ∉ K) : f.symm x = x := by
    apply f.injective
    exact (f.apply_symm_apply x).trans (hfix x hx).symm
  have hmaps (x : M) (hx : x ∈ e.source) : f x ∈ e.source := by
    by_contra h
    have hfx : f x ∉ K := fun hk ↦ h (hKs hk)
    have heq : f x = x := f.injective (hfix (f x) hfx)
    exact h (heq.symm ▸ hx)
  have hmapsi (x : M) (hx : x ∈ e.source) : f.symm x ∈ e.source := by
    by_contra h
    have hfx : f.symm x ∉ K := fun hk ↦ h (hKs hk)
    have heq : f.symm x = x := f.symm.injective (hfixi (f.symm x) hfx)
    exact h (heq.symm ▸ hx)
  have hes (z : E) : e.symm z ∈ e.source := e.map_target (htarget ▸ mem_univ z)
  have hi : ContMDiff 𝓘(ℝ, E) I ∞ e.symm := contMDiffOn_univ.mp (htarget ▸ hei)
  have hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z ↦ e (f (e.symm z))) := by
    intro z
    exact (he.contMDiffAt (e.open_source.mem_nhds (hmaps _ (hes z)))).comp z
      (f.contMDiff.contMDiffAt.comp z hi.contMDiffAt)
  have hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z ↦ e (f.symm (e.symm z))) := by
    intro z
    exact (he.contMDiffAt (e.open_source.mem_nhds (hmapsi _ (hes z)))).comp z
      (f.symm.contMDiff.contMDiffAt.comp z hi.contMDiffAt)
  let g : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    { toEquiv :=
        { toFun := fun z ↦ e (f (e.symm z))
          invFun := fun z ↦ e (f.symm (e.symm z))
          left_inv := fun z ↦ by
            change e (f.symm (e.symm (e (f (e.symm z))))) = z
            rw [e.left_inv (hmaps _ (hes z)), f.symm_apply_apply,
              e.right_inv (htarget ▸ mem_univ z)]
          right_inv := fun z ↦ by
            change e (f (e.symm (e (f.symm (e.symm z))))) = z
            rw [e.left_inv (hmapsi _ (hes z)), f.apply_symm_apply,
              e.right_inv (htarget ▸ mem_univ z)] }
      contMDiff_toFun := hF
      contMDiff_invFun := hG }
  refine ⟨g, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · apply HasCompactSupport.intro (K := e '' K)
      (hK.image_of_continuousOn (he.continuousOn.mono hKs))
    intro z hz
    have hzK : e.symm z ∉ K := fun h ↦ hz ⟨e.symm z, h, e.right_inv (htarget ▸ mem_univ z)⟩
    change e (f (e.symm z)) - z = 0
    rw [hfix _ hzK, e.right_inv (htarget ▸ mem_univ z), sub_self]
  · intro x hx
    change e.symm (e (f (e.symm (e x)))) = f x
    rw [e.left_inv hx, e.left_inv (hmaps x hx)]

end ChartSupportedDiffeomorph

section ChartSupportedIsotopy

open Set Manifold
open scoped ContDiff

variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {I : ModelWithCorners ℝ F H}

theorem exists_isotopy_of_support_in_planar_chart
    (e : OpenPartialHomeomorph M ℂ) (htarget : e.target = univ)
    (he : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ e.symm e.target)
    (f : Diffeomorph I I M M ∞) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ e.source)
    (hfix : ∀ x, x ∉ K → f x = x) :
    ∃ J : ℝ → Diffeomorph I I M M ∞,
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun q : ℝ × M ↦ J q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun q : ℝ × M ↦ (J q.1).symm q.2) ∧
      J 0 = f ∧ J 1 = Diffeomorph.refl I M ∞ ∧
      ∃ C : Set M, IsCompact C ∧ C ⊆ e.source ∧
        ∀ p x, x ∉ C → J p x = x ∧ (J p).symm x = x := by
  obtain ⟨g, _, _, hgsupport, hgf⟩ :=
    exists_compactly_supported_chart_representative e htarget he hei f hK hKs hfix
  obtain ⟨D, hD, hDi, hD0, hD1, L, hL, hDfix⟩ :=
    exists_compactly_supported_planar_isotopy g hgsupport
  obtain ⟨J, hJ, hJi, hJe, hJL, hJLs, hJfix⟩ :=
    exists_diffeomorph_extension_of_chart_family e htarget he hei D hD hDi hL hDfix
  refine ⟨J, hJ, hJi, ?_, ?_, e.symm '' L, hJL, hJLs, hJfix⟩
  · apply Diffeomorph.ext
    intro x
    rw [(hJe 0 x).1, hD0]
    by_cases hx : x ∈ e.source
    · exact (show extendChartById e g x = e.symm (g (e x)) from ite_eq_left hx).trans (hgf x hx)
    · exact (show extendChartById e g x = x from ite_eq_right hx).trans
        (hfix x (fun hk ↦ hx (hKs hk))).symm
  · apply Diffeomorph.ext
    intro x
    rw [(hJe 1 x).1, hD1]
    change extendChartById e (id : ℂ → ℂ) x = x
    by_cases hx : x ∈ e.source
    · exact (show extendChartById e id x = e.symm (e x) from ite_eq_left hx).trans (e.left_inv hx)
    · exact ite_eq_right hx

end ChartSupportedIsotopy

section SphereRelativeIsotopy

open Set Metric Filter Manifold
open scoped ContDiff

theorem exists_sphere_isotopy_of_identity_near_point
    (f : Diffeomorph (𝓡 2) (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hfix : (f : _ → _) =ᶠ[𝓝 v] id) :
    ∃ J : ℝ → Diffeomorph (𝓡 2) (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞,
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ J q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (J q.1).symm q.2) ∧
      J 0 = f ∧ J 1 = Diffeomorph.refl (𝓡 2) _ ∞ ∧
      ∃ U : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        IsOpen U ∧ v ∈ U ∧ ∀ p x, x ∈ U → J p x = x ∧ (J p).symm x = x := by
  obtain ⟨N, hNfix, hN, hvN⟩ := _root_.mem_nhds_iff.mp hfix
  obtain ⟨e, hes, het, he, hei⟩ := exists_smooth_planar_chart_sphere v
  have hK : IsCompact Nᶜ := hN.isClosed_compl.isCompact
  have hKs : Nᶜ ⊆ e.source := by
    intro x hx
    rw [hes]
    intro h
    exact hx (mem_singleton_iff.mp h ▸ hvN)
  obtain ⟨J, hJ, hJi, hJ0, hJ1, C, hC, hCs, hJfix⟩ :=
    exists_isotopy_of_support_in_planar_chart e het he hei f hK hKs
      (fun x hx ↦ hNfix (not_not.mp hx))
  refine ⟨J, hJ, hJi, hJ0, hJ1, Cᶜ, hC.isClosed.isOpen_compl, ?_, hJfix⟩
  intro hvC
  have hvs := hCs hvC
  rw [hes] at hvs
  exact hvs (mem_singleton v)

end SphereRelativeIsotopy

section SphereFixedPointIsotopy

open Set Metric Filter Manifold
open scoped ContDiff

theorem exists_sphere_isotopy_of_positive_fixed_point_chart
    (e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ)
    (htarget : e.target = univ)
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target)
    (f : Diffeomorph (𝓡 2) (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hv : v ∈ e.source) (hev : e v = 0) (hfv : f v = v)
    (hpos : 0 < (fderiv ℝ (fun z ↦ e (f (e.symm z))) 0).toLinearMap.det) :
    ∃ J : ℝ → Diffeomorph (𝓡 2) (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞,
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ J q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (J q.1).symm q.2) ∧
      J 0 = f ∧ J 1 = Diffeomorph.refl (𝓡 2) _ ∞ := by
  obtain ⟨B, hB, hBi, hB0, hBg, _⟩ :=
    exists_isotopy_realizing_positive_chart_germ e htarget he hei f v hv hev hfv hpos
  let g := f.trans (B 1).symm
  have hg : (g : _ → _) =ᶠ[𝓝 v] id := by
    filter_upwards [hBg] with x hx
    change (B 1).symm (f x) = x
    rw [← hx, (B 1).symm_apply_apply]
  obtain ⟨H, hH, hHi, hH0, hH1, _⟩ := exists_sphere_isotopy_of_identity_near_point g v hg
  let J (p : ℝ) := (H p).trans (B (1 - p))
  have ht : ContMDiff (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ 1 - q.1) :=
    contMDiff_const.sub contMDiff_fst
  have hJ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ J q.1 q.2) :=
    hB.comp (ht.prodMk hH)
  have hJi : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (J q.1).symm q.2) :=
    hHi.comp (contMDiff_fst.prodMk (hBi.comp (ht.prodMk contMDiff_snd)))
  refine ⟨J, hJ, hJi, ?_, ?_⟩
  · apply Diffeomorph.ext
    intro x
    change B (1 - 0) (H 0 x) = f x
    rw [sub_zero, hH0]
    exact (B 1).apply_symm_apply (f x)
  · apply Diffeomorph.ext
    intro x
    change B (1 - 1) (H 1 x) = x
    rw [sub_self, hB0, hH1]
    rfl

end SphereFixedPointIsotopy

section SphereChartIsotopy

open Set Metric Filter Manifold
open scoped ContDiff

theorem exists_sphere_isotopy_of_positive_chart_derivative
    (e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ)
    (htarget : e.target = univ)
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target)
    (f : Diffeomorph (𝓡 2) (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hv : v ∈ e.source) (hev : e v = 0) (hfv : f v ∈ e.source)
    (hpos : 0 < (fderiv ℝ (fun z ↦ e (f (e.symm z))) 0).toLinearMap.det) :
    ∃ J : ℝ → Diffeomorph (𝓡 2) (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞,
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ J q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (J q.1).symm q.2) ∧
      J 0 = f ∧ J 1 = Diffeomorph.refl (𝓡 2) _ ∞ := by
  have hiv : e.symm 0 = v := by rw [← hev]; exact e.left_inv hv
  have hi : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm := contMDiffOn_univ.mp (htarget ▸ hei)
  obtain ⟨D, hD, hDi, hD0, hmove, K, hK, hDfix⟩ :=
    DifferentialGeometry.Analysis.exists_compact_isotopy_moving_point (e (f v)) (0 : ℂ)
  obtain ⟨B, hB, hBi, hBe, _, _, _⟩ :=
    exists_diffeomorph_extension_of_chart_family e htarget he hei D hD hDi hK hDfix
  have hB0 : B 0 = Diffeomorph.refl (𝓡 2) _ ∞ := by
    apply Diffeomorph.ext
    intro x
    rw [(hBe 0 x).1, hD0]
    change extendChartById e (id : ℂ → ℂ) x = x
    by_cases hx : x ∈ e.source
    · exact (show extendChartById e id x = e.symm (e x) from ite_eq_left hx).trans (e.left_inv hx)
    · exact ite_eq_right hx
  let g := f.trans (B 1)
  have hgv : g v = v := by
    change B 1 (f v) = v
    rw [(hBe 1 (f v)).1]
    have hx : extendChartById e (D 1) (f v) = e.symm (D 1 (e (f v))) := ite_eq_left hfv
    rw [hx, hmove, hiv]
  let F : ℂ → ℂ := fun z ↦ e (f (e.symm z))
  let G : ℂ → ℂ := fun z ↦ e (g (e.symm z))
  let U : Set ℂ := (fun z ↦ f (e.symm z)) ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage (f.continuous.comp hi.continuous)
  have h0U : (0 : ℂ) ∈ U := by
    change f (e.symm 0) ∈ e.source
    simpa only [hiv] using hfv
  have hF : ContDiffOn ℝ ∞ F U :=
    (he.comp (f.contMDiff.comp hi).contMDiffOn (fun _ hz ↦ hz)).contDiffOn
  have hGeq : G =ᶠ[𝓝 0] (D 1) ∘ F := by
    filter_upwards [hU.mem_nhds h0U] with z hz
    change e (B 1 (f (e.symm z))) = D 1 (F z)
    rw [(hBe 1 (f (e.symm z))).1]
    have hx : extendChartById e (D 1) (f (e.symm z)) =
        e.symm (D 1 (e (f (e.symm z)))) := ite_eq_left hz
    rw [hx, e.right_inv (htarget ▸ mem_univ _)]
  have hGpos : 0 < (fderiv ℝ G 0).toLinearMap.det := by
    have hFA := ((hF.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt
    have hDA := ((D 1).contMDiff.contDiff.differentiable (by simp) (F 0)).hasFDerivAt
    have hGA := (hDA.comp 0 hFA).congr_of_eventuallyEq hGeq
    rw [hGA.fderiv]
    change 0 < ((fderiv ℝ (D 1) (F 0)).toLinearMap.comp
      (fderiv ℝ F 0).toLinearMap).det
    rw [LinearMap.det_comp]
    exact mul_pos (DifferentialGeometry.Analysis.det_fderiv_pos_of_planar_isotopy D hD hD0 1 (F 0)) hpos
  obtain ⟨H, hH, hHi, hH0, hH1⟩ :=
    exists_sphere_isotopy_of_positive_fixed_point_chart e htarget he hei g v hv hev hgv hGpos
  let J (p : ℝ) := (H p).trans (B (1 - p)).symm
  have ht : ContMDiff (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ 1 - q.1) :=
    contMDiff_const.sub contMDiff_fst
  have hJ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ J q.1 q.2) :=
    hBi.comp (ht.prodMk hH)
  have hJi : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (J q.1).symm q.2) :=
    hHi.comp (contMDiff_fst.prodMk (hB.comp (ht.prodMk contMDiff_snd)))
  refine ⟨J, hJ, hJi, ?_, ?_⟩
  · apply Diffeomorph.ext
    intro x
    change (B (1 - 0)).symm (H 0 x) = f x
    rw [sub_zero, hH0]
    exact (B 1).symm_apply_apply (f x)
  · apply Diffeomorph.ext
    intro x
    change (B (1 - 1)).symm (H 1 x) = x
    rw [sub_self, hB0, hH1]
    rfl

end SphereChartIsotopy

section SphereOrientationIsotopy

theorem sphere_isotopy_iff_positive_radial_derivative
    (f : Diffeomorph (𝓡 2) (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ J : ℝ → Diffeomorph (𝓡 2) (𝓡 2)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞,
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ J q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (J q.1).symm q.2) ∧
      J 0 = f ∧ J 1 = Diffeomorph.refl (𝓡 2) _ ∞) ↔
    0 < (fderiv ℝ (sphereRadialExtension f) (v : EuclideanSpace ℝ (Fin 3))).toLinearMap.det := by
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  constructor
  · rintro ⟨J, hJ, _, hJ0, hJ1⟩
    let D (p : ℝ) := J (1 - p)
    have ht : ContMDiff (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ 1 - q.1) :=
      contMDiff_const.sub contMDiff_fst
    have hD : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ D q.1 q.2) :=
      hJ.comp (ht.prodMk contMDiff_snd)
    have hD0 : D 0 = Diffeomorph.refl (𝓡 2) _ ∞ := by simpa [D] using hJ1
    have hp := det_fderiv_sphereRadialExtension_pos_of_isotopy D hD hD0 1
      (ne_zero_of_mem_unit_sphere v)
    simpa only [D, sub_self, hJ0] using hp
  · intro hp
    obtain ⟨e₀, hv₀, hfv₀, het₀, he₀, hei₀⟩ := exists_smooth_planar_chart_containing_pair v (f v)
    obtain ⟨e, hes, het, hev, _, he, hei⟩ :=
      exists_smooth_chart_centered e₀ het₀ he₀ hei₀ v hv₀
    have hv : v ∈ e.source := hes ▸ hv₀
    have hfv : f v ∈ e.source := hes ▸ hfv₀
    have hc := (det_radial_pos_iff_det_chart_pos e het he hei f v hv hfv).mp hp
    rw [hev] at hc
    exact exists_sphere_isotopy_of_positive_chart_derivative e het he hei f v hv hev hfv hc

end SphereOrientationIsotopy

end DifferentialGeometry.Topology.Manifold
