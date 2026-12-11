module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import DifferentialGeometry.Analysis.Integration.RadialIntegralSmoothness
public import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
public import Mathlib.Geometry.Manifold.Sheaf.Basic

@[expose] public section

section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Heat.Parametrix

theorem contMDiffOn_radialIntegral_joint
    {EP E F : Type*}
    [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    [IP.Boundaryless] {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    (n : ℕ∞) [IsManifold IP n P]
    (k : ℕ) {S : Set P} {U : Set E} (hS : IsOpen S) (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) {f : P → E → F}
    (hf : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, F) n
      (Function.uncurry f) (S ×ˢ U)) :
    ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, F) n
      (fun p : P × E => Integration.radialIntegral k (f p.1) p.2) (S ×ˢ U) := by
  intro z hz
  let V : Set EP := (extChartAt IP z.1).target ∩ (extChartAt IP z.1).symm ⁻¹' S
  have hV : IsOpen V := (continuousOn_extChartAt_symm z.1).isOpen_inter_preimage
    (isOpen_extChartAt_target z.1) hS
  have hcoord : ContMDiffOn (𝓘(ℝ, EP).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) n
      (fun w : EP × E => f ((extChartAt IP z.1).symm w.1) w.2) (V ×ˢ U) := by
    change ContMDiffOn _ _ n (Function.uncurry f ∘
      fun w : EP × E => ((extChartAt IP z.1).symm w.1, w.2)) _
    apply hf.comp
    · exact ((contMDiffOn_extChartAt_symm (I := IP) z.1).comp contMDiffOn_fst
        (fun w hw => by exact hw.1.1)).prodMk contMDiffOn_snd
    · intro w hw
      exact ⟨hw.1.2, hw.2⟩
  have hcoord' : ContMDiffOn (𝓘(ℝ, EP × E)) 𝓘(ℝ, F) n
      (Function.uncurry (fun p x => f ((extChartAt IP z.1).symm p) x)) (V ×ˢ U) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hcoord
  have hint := DifferentialGeometry.Analysis.Integration.contDiffOn_radialIntegral_joint n k hV hU hstar
    (f := fun p x => f ((extChartAt IP z.1).symm p) x) hcoord'.contDiffOn
  let W := (S ∩ (extChartAt IP z.1).source) ×ˢ U
  have hW : IsOpen W := (hS.inter (isOpen_extChartAt_source z.1)).prod hU
  have hzW : z ∈ W := ⟨⟨hz.1, mem_extChartAt_source z.1⟩, hz.2⟩
  have harg : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, EP × E) n
      (fun w : P × E => (extChartAt IP z.1 w.1, w.2)) W := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ((contMDiffOn_extChartAt (I := IP) (x := z.1)).comp contMDiffOn_fst
      (fun w hw => by simpa only [mem_preimage, extChartAt_source] using hw.1.2)).prodMk contMDiffOn_snd
  have hmaps : MapsTo (fun w : P × E => (extChartAt IP z.1 w.1, w.2)) W (V ×ˢ U) := by
    intro w hw
    refine ⟨⟨(extChartAt IP z.1).map_source hw.1.2, ?_⟩, hw.2⟩
    change (extChartAt IP z.1).symm (extChartAt IP z.1 w.1) ∈ S
    rw [(extChartAt IP z.1).left_inv hw.1.2]
    exact hw.1.1
  have hresult := hint.contMDiffOn.comp harg hmaps
  have hfinal : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, F) n
      (fun w : P × E => Integration.radialIntegral k (f w.1) w.2) W := by
    apply hresult.congr
    intro w hw
    simp only [Function.comp_apply, (extChartAt IP z.1).left_inv hw.1.2]
  exact (hfinal.contMDiffAt (hW.mem_nhds hzW)).contMDiffWithinAt

end DifferentialGeometry.Analysis.Heat.Parametrix
end
end

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Heat.Parametrix

open Geometry.Connection Geometry.Operator
open DifferentialGeometry.Analysis.Integration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def heatParametrixCoefficientInCoordinates (g : SmoothRiemannianMetric I M)
    (Φ : E → M) (Ψ : M → E) (J : E → ℝ) : ℕ → M → ℝ
  | 0, q => (Real.sqrt (J (Ψ q)))⁻¹
  | k + 1, q => (Real.sqrt (J (Ψ q)))⁻¹ *
      radialIntegral k (fun v : E => Real.sqrt (J v) *
        laplacian (leviCivitaConnection g) g (heatParametrixCoefficientInCoordinates g Φ Ψ J k) (Φ v)) (Ψ q)

theorem heatParametrixCoefficientInCoordinates_comp_linearEquiv
    (g : SmoothRiemannianMetric I M) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (L : E ≃ₗ[ℝ] E) (k : ℕ) :
    heatParametrixCoefficientInCoordinates g (Φ ∘ L) (L.symm ∘ Ψ) (J ∘ L) k =
      heatParametrixCoefficientInCoordinates g Φ Ψ J k := by
  induction k with
  | zero =>
      funext q
      simp only [heatParametrixCoefficientInCoordinates, Function.comp_apply,
        LinearEquiv.apply_symm_apply]
  | succ k ih =>
      funext q
      simp only [heatParametrixCoefficientInCoordinates, ih, Function.comp_apply,
        LinearEquiv.apply_symm_apply]
      congr 1
      exact (radialIntegral_comp_linear k (fun v => Real.sqrt (J v) *
        laplacian (leviCivitaConnection g) g (heatParametrixCoefficientInCoordinates g Φ Ψ J k) (Φ v))
        L.toLinearMap (L.symm (Ψ q))).trans (congrArg _ (L.apply_symm_apply (Ψ q)))

variable [I.Boundaryless] [T2Space M]

theorem contMDiffOn_heatParametrixCoefficientInCoordinates
    (g : SmoothRiemannianMetric I M) {Φ : E → M} {Ψ : M → E} {J : E → ℝ}
    {U : Set E} {V : Set M} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, E) I ∞ Φ U) (hΨ : ContMDiffOn I 𝓘(ℝ, E) ∞ Ψ V)
    (hΦV : MapsTo Φ U V) (hΨU : MapsTo Ψ V U)
    (hJ : ContDiffOn ℝ ∞ J U) (hJpos : ∀ v ∈ U, 0 < J v) (k : ℕ) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (heatParametrixCoefficientInCoordinates g Φ Ψ J k) V := by
  have hsqrt : ContDiffOn ℝ ∞ (fun v => Real.sqrt (J v)) U :=
    hJ.sqrt (fun v hv => (hJpos v hv).ne')
  have hinv : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun q => (Real.sqrt (J (Ψ q)))⁻¹) V :=
    (hsqrt.inv (fun v hv => (Real.sqrt_pos.mpr (hJpos v hv)).ne')).contMDiffOn.comp hΨ hΨU
  induction k with
  | zero => exact hinv
  | succ k ih =>
    have hΔ := contMDiffOn_laplacian_leviCivita g hV ih
    have hin : ContDiffOn ℝ ∞ (fun v => Real.sqrt (J v) *
        laplacian (leviCivitaConnection g) g (heatParametrixCoefficientInCoordinates g Φ Ψ J k) (Φ v)) U :=
      hsqrt.mul (contMDiffOn_iff_contDiffOn.mp (hΔ.comp hΦ hΦV))
    have hrad := contDiffOn_radialIntegral (⊤ : ℕ∞) k hU hstar hin
    exact hinv.mul (hrad.contMDiffOn.comp hΨ hΨU)

theorem heatParametrixCoefficientInCoordinates_congrOn
    (g : SmoothRiemannianMetric I M)
    {Φ₁ Φ₂ : E → M} {Ψ₁ Ψ₂ : M → E} {J₁ J₂ : E → ℝ}
    {U : Set E} {V : Set M} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, E) I ∞ Φ₁ U) (hΨ : ContMDiffOn I 𝓘(ℝ, E) ∞ Ψ₁ V)
    (hΦV : MapsTo Φ₁ U V) (hΨU : MapsTo Ψ₁ V U)
    (hJ : ContDiffOn ℝ ∞ J₁ U) (hJpos : ∀ v ∈ U, 0 < J₁ v)
    (hΦeq : EqOn Φ₁ Φ₂ U) (hΨeq : EqOn Ψ₁ Ψ₂ V) (hJeq : EqOn J₁ J₂ U)
    (k : ℕ) :
    EqOn (heatParametrixCoefficientInCoordinates g Φ₁ Ψ₁ J₁ k)
      (heatParametrixCoefficientInCoordinates g Φ₂ Ψ₂ J₂ k) V := by
  have hs (j : ℕ) := contMDiffOn_heatParametrixCoefficientInCoordinates g
    hU hstar hV hΦ hΨ hΦV hΨU hJ hJpos j
  induction k with
  | zero =>
    intro q hq
    change (Real.sqrt (J₁ (Ψ₁ q)))⁻¹ = (Real.sqrt (J₂ (Ψ₂ q)))⁻¹
    rw [hJeq (hΨU hq), hΨeq hq]
  | succ k ih =>
    have hΔ : EqOn
        (laplacian (leviCivitaConnection g) g (heatParametrixCoefficientInCoordinates g Φ₁ Ψ₁ J₁ k))
        (laplacian (leviCivitaConnection g) g (heatParametrixCoefficientInCoordinates g Φ₂ Ψ₂ J₂ k)) V := by
      intro q hq
      have heq : heatParametrixCoefficientInCoordinates g Φ₁ Ψ₁ J₁ k =ᶠ[nhds q]
          heatParametrixCoefficientInCoordinates g Φ₂ Ψ₂ J₂ k :=
        Filter.eventuallyEq_of_mem (hV.mem_nhds hq) ih
      have h₁ := (hs k q hq).contMDiffAt (hV.mem_nhds hq)
      exact laplacian_congr_of_eventuallyEq (leviCivitaConnection g) g h₁
        (h₁.congr_of_eventuallyEq heq.symm) heq
    intro q hq
    simp only [heatParametrixCoefficientInCoordinates]
    rw [hJeq (hΨU hq), ← hΨeq hq]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le zero_le_one] using hs
    have hx := hstar.smul_mem (hΨU hq) hs01.1 hs01.2
    change s ^ k • (Real.sqrt (J₁ (s • Ψ₁ q)) * _) =
      s ^ k • (Real.sqrt (J₂ (s • Ψ₁ q)) * _)
    rw [hJeq hx, hΔ (hΦV hx), hΦeq hx]

end DifferentialGeometry.Analysis.Heat.Parametrix

namespace DifferentialGeometry.Analysis.Heat.Parametrix

open DifferentialGeometry.Analysis.Integration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

private theorem contMDiffOn_sqrt_joint
    {S : Set P} {U : Set E} {J : P → E → ℝ}
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (S ×ˢ U))
    (hJpos : ∀ z ∈ S ×ˢ U, 0 < J z.1 z.2) :
    ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun z : P × E => Real.sqrt (J z.1 z.2)) (S ×ˢ U) := by
  intro z hz
  have hsqrt : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.sqrt (J z.1 z.2) :=
    (Real.contDiffAt_sqrt (hJpos z hz).ne').contMDiffAt
  exact hsqrt.comp_contMDiffWithinAt z (hJ z hz)

variable [IsManifold I ∞ M] [I.Boundaryless]
  [IsManifold IP ∞ P] [IP.Boundaryless]

omit [IsManifold I ∞ M] [I.Boundaryless] in
private theorem contMDiffOn_weighted_radial_integral_comp
    {Φ : P → E → M} {Ψ : P → M → E} {J : P → E → ℝ} {F : P → M → ℝ}
    {S : Set P} {U : Set E} {D : Set (P × M)}
    (hS : IsOpen S) (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) I ∞ (Function.uncurry Φ) (S ×ˢ U))
    (hΨ : ContMDiffOn (IP.prod I) 𝓘(ℝ, E) ∞ (Function.uncurry Ψ) D)
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (S ×ˢ U))
    (hJpos : ∀ z ∈ S ×ˢ U, 0 < J z.1 z.2)
    (hΦD : MapsTo (fun z : P × E => (z.1, Φ z.1 z.2)) (S ×ˢ U) D)
    (hΨU : MapsTo (fun z : P × M => (z.1, Ψ z.1 z.2)) D (S ×ˢ U))
    (k : ℕ)
    (hF : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry F) D) :
    ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : P × M => (Real.sqrt (J z.1 (Ψ z.1 z.2)))⁻¹ *
        radialIntegral k (fun v => Real.sqrt (J z.1 v) * F z.1 (Φ z.1 v)) (Ψ z.1 z.2)) D := by
  have hsqrt := contMDiffOn_sqrt_joint hJ hJpos
  have hA : ContMDiffOn (IP.prod 𝓘(ℝ, E)) (IP.prod I) ∞
      (fun z : P × E => (z.1, Φ z.1 z.2)) (S ×ˢ U) :=
    contMDiffOn_fst.prodMk hΦ
  have hFA : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun z : P × E => F z.1 (Φ z.1 z.2)) (S ×ˢ U) := hF.comp hA hΦD
  let f : P → E → ℝ := fun p v => Real.sqrt (J p v) * F p (Φ p v)
  have hf : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry f) (S ×ˢ U) :=
    hsqrt.mul hFA
  have hrad : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun z : P × E => radialIntegral k (f z.1) z.2) (S ×ˢ U) :=
    contMDiffOn_radialIntegral_joint (IP := IP) (⊤ : ℕ∞) k hS hU hstar hf
  have hB : ContMDiffOn (IP.prod I) (IP.prod 𝓘(ℝ, E)) ∞
      (fun z : P × M => (z.1, Ψ z.1 z.2)) D :=
    contMDiffOn_fst.prodMk hΨ
  have hInv : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun z : P × E => (Real.sqrt (J z.1 z.2))⁻¹) (S ×ˢ U) :=
    hsqrt.inv₀ (fun z hz => (Real.sqrt_pos.mpr (hJpos z hz)).ne')
  have hinvB : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : P × M => (Real.sqrt (J z.1 (Ψ z.1 z.2)))⁻¹) D := hInv.comp hB hΨU
  have hradB : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : P × M => radialIntegral k (f z.1) (Ψ z.1 z.2)) D := hrad.comp hB hΨU
  exact hinvB.mul hradB

omit [I.Boundaryless] in
private theorem contMDiffOn_coefficient_succ_engine
    [FiniteDimensional ℝ E]
    (g : SmoothRiemannianMetric I M)
    {Φ : P → E → M} {Ψ : P → M → E} {J : P → E → ℝ}
    {S : Set P} {U : Set E} {D : Set (P × M)}
    (hS : IsOpen S) (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) I ∞ (Function.uncurry Φ) (S ×ˢ U))
    (hΨ : ContMDiffOn (IP.prod I) 𝓘(ℝ, E) ∞ (Function.uncurry Ψ) D)
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (S ×ˢ U))
    (hJpos : ∀ z ∈ S ×ˢ U, 0 < J z.1 z.2)
    (hΦD : MapsTo (fun z : P × E => (z.1, Φ z.1 z.2)) (S ×ˢ U) D)
    (hΨU : MapsTo (fun z : P × M => (z.1, Ψ z.1 z.2)) D (S ×ˢ U))
    (k : ℕ)
    (hDelta : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : P × M => Geometry.Operator.laplacian (Geometry.Connection.leviCivitaConnection g) g
        (heatParametrixCoefficientInCoordinates g (Φ z.1) (Ψ z.1) (J z.1) k) z.2) D) :
    ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : P × M => heatParametrixCoefficientInCoordinates g
        (Φ z.1) (Ψ z.1) (J z.1) (k + 1) z.2) D :=
  contMDiffOn_weighted_radial_integral_comp
    (F := fun p q => Geometry.Operator.laplacian (Geometry.Connection.leviCivitaConnection g) g
      (heatParametrixCoefficientInCoordinates g (Φ p) (Ψ p) (J p) k) q)
    hS hU hstar hΦ hΨ hJ hJpos hΦD hΨU k hDelta

theorem contMDiffOn_heatParametrixCoefficientInCoordinates_prod
    [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ EP] [T2Space P]
    (g : SmoothRiemannianMetric I M)
    {Φ : P → E → M} {Ψ : P → M → E} {J : P → E → ℝ}
    {S : Set P} {U : Set E} {D : Set (P × M)}
    (hD : IsOpen D) (hS : IsOpen S) (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) I ∞ (Function.uncurry Φ) (S ×ˢ U))
    (hΨ : ContMDiffOn (IP.prod I) 𝓘(ℝ, E) ∞ (Function.uncurry Ψ) D)
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (S ×ˢ U))
    (hJpos : ∀ z ∈ S ×ˢ U, 0 < J z.1 z.2)
    (hΦD : MapsTo (fun z : P × E => (z.1, Φ z.1 z.2)) (S ×ˢ U) D)
    (hΨU : MapsTo (fun z : P × M => (z.1, Ψ z.1 z.2)) D (S ×ˢ U))
    (k : ℕ) :
    ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : P × M => heatParametrixCoefficientInCoordinates g
        (Φ z.1) (Ψ z.1) (J z.1) k z.2) D := by
  induction k with
  | zero =>
    have hsqrt := contMDiffOn_sqrt_joint hJ hJpos
    have hInv : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun z : P × E => (Real.sqrt (J z.1 z.2))⁻¹) (S ×ˢ U) :=
      hsqrt.inv₀ (fun z hz => (Real.sqrt_pos.mpr (hJpos z hz)).ne')
    exact hInv.comp (contMDiffOn_fst.prodMk hΨ) hΨU
  | succ k ih =>
    let a : P → M → ℝ := fun p => heatParametrixCoefficientInCoordinates g (Φ p) (Ψ p) (J p) k
    have ha : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry a) D := ih
    have hDelta : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : P × M => Geometry.Operator.laplacian (Geometry.Connection.leviCivitaConnection g) g
          (a z.1) z.2) D :=
      Geometry.Operator.contMDiffOn_laplacian_leviCivita_prod_of_isOpen
        (IP := IP) (I := I) (f := a) g hD ha
    exact contMDiffOn_coefficient_succ_engine g hS hU hstar hΦ hΨ hJ hJpos hΦD hΨU k hDelta

end DifferentialGeometry.Analysis.Heat.Parametrix
