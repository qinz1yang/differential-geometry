module

public import DifferentialGeometry.Topology.VectorBundle.DiscCoreTransport
public import DifferentialGeometry.Topology.Manifold.RegularLevel.SublevelTransfer
public import DifferentialGeometry.Topology.Manifold.RegularLevel.SublevelEmbedding
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphInterior
public import DifferentialGeometry.Topology.VectorBundle.DiscBundle
public import DifferentialGeometry.Topology.Manifold.TransportedCarrier
public import DifferentialGeometry.Geometry.Operator.Gradient.RegularSublevel
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Topology.VectorBundle

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Manifold.RegularLevel

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

section Carrier

variable {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [CompactSpace B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [IsContMDiffRiemannianBundle IB ∞ F V]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

omit [FiniteDimensional ℝ F] [CompactSpace B] in
private theorem exists_partialDiffeomorph_discCore_interior_local
    (e : Diffeomorph (IB.prod 𝓘(ℝ, F)) IN (TotalSpace F V) N ∞) {T : ℝ} (hT : 0 < T) :
    ∃ Ψ : PartialDiffeomorph IN (IB.prod 𝓘(ℝ, F)) N (TotalSpace F V) ∞,
      Ψ.source = interior {x : N | ‖(e.symm x).2‖ ≤ T} ∧ Ψ.target = univ := by
  have hcont : Continuous (fun z : TotalSpace F V => ‖z.2‖) := by
    have h := (contMDiff_fiberRadiusSquared (IB := IB) (F := F) (V := V)).continuous.sqrt
    simpa only [fiberRadiusSquared, ← norm_eq_sqrt_real_inner] using h
  let Q : TotalSpace F V → ℝ := fun z => (T⁻¹) ^ 2 * fiberRadiusSquared z
  have hQ : ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞ Q :=
    contMDiff_const.mul (contMDiff_fiberRadiusSquared (IB := IB) (F := F) (V := V))
  have hQ0 : ∀ z, 0 ≤ Q z := fun z =>
    mul_nonneg (sq_nonneg _) (real_inner_self_nonneg (x := z.2))
  have hQsmul : ∀ (c : ℝ) (z : TotalSpace F V), Q ⟨z.proj, c • z.snd⟩ = c ^ 2 * Q z := by
    intro c z
    change (T⁻¹) ^ 2 * inner ℝ (c • z.2) (c • z.2) = c ^ 2 * ((T⁻¹) ^ 2 * inner ℝ z.2 z.2)
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  obtain ⟨Ψ₀, hΨ₀s, hΨ₀t, -, -⟩ :=
    DifferentialGeometry.VectorBundle.exists_openDisk_partialDiffeomorph Q hQ hQ0 hQsmul
  have hQdisc : {z : TotalSpace F V | Q z < 1} = {z | ‖z.2‖ < T} := by
    ext z
    change (T⁻¹) ^ 2 * inner ℝ z.2 z.2 < 1 ↔ ‖z.2‖ < T
    rw [real_inner_self_eq_norm_sq, ← mul_pow, inv_mul_eq_div]
    constructor
    · intro h
      have h1 : ‖z.2‖ / T < 1 := by
        by_contra hge
        push Not at hge
        nlinarith
      rwa [div_lt_one hT] at h1
    · intro h
      have h1 : ‖z.2‖ / T < 1 := (div_lt_one hT).mpr h
      have h0 : 0 ≤ ‖z.2‖ / T := div_nonneg (norm_nonneg _) hT.le
      nlinarith
  set O : Set N := interior {x : N | ‖(e.symm x).2‖ ≤ T} with hOdef
  have hOimg : e.symm '' O = {z : TotalSpace F V | ‖z.2‖ < T} := by
    have hpre : {x : N | ‖(e.symm x).2‖ ≤ T} = e.symm ⁻¹' {z : TotalSpace F V | ‖z.2‖ ≤ T} :=
      rfl
    have hint : interior (e.symm ⁻¹' {z : TotalSpace F V | ‖z.2‖ ≤ T}) =
        e.symm ⁻¹' interior {z : TotalSpace F V | ‖z.2‖ ≤ T} :=
      (e.symm.toHomeomorph.preimage_interior _).symm
    rw [hOdef, hpre, hint,
      DifferentialGeometry.VectorBundle.interior_closedDisc_eq_openDisc hcont hT]
    exact image_preimage_eq _ e.symm.surjective
  obtain ⟨Φ₀, hΦ₀s, hΦ₀t, hΦ₀⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_restrict
      e.symm.toPartialDiffeomorph isOpen_interior (subset_univ O)
  refine ⟨Φ₀.trans Ψ₀, ?_, ?_⟩
  · rw [PartialDiffeomorph.trans_source, hΦ₀s, hΨ₀s, hQdisc]
    refine inter_eq_left.mpr fun x hx => ?_
    change Φ₀ x ∈ {z : TotalSpace F V | ‖z.2‖ < T}
    rw [hΦ₀, ← hOimg]
    exact ⟨x, hx, rfl⟩
  · apply eq_univ_of_forall
    intro w
    have hw : w ∈ Ψ₀.target := by rw [hΨ₀t]; exact mem_univ w
    refine ⟨hw, ?_⟩
    change Ψ₀.symm w ∈ Φ₀.target
    have h1 : Ψ₀.symm w ∈ Ψ₀.source := Ψ₀.toPartialEquiv.map_target hw
    have hOimg' : e.symm.toPartialDiffeomorph '' O = {z : TotalSpace F V | ‖z.2‖ < T} := hOimg
    rw [hΦ₀t, hOimg', ← hQdisc, ← hΨ₀s]
    exact h1

theorem transportedCarrier_disc_core_data [IsManifold (IB.prod 𝓘(ℝ, F)) ∞ (TotalSpace F V)]
    {N : Type*} [TopologicalSpace N] (e : TotalSpace F V ≃ₜ N) :
    let D := TransportedCarrier.diffeomorph (IX := IB.prod 𝓘(ℝ, F)) e
    Continuous (fun y => ‖(D.symm y).2‖) ∧ (∀ T, IsCompact {y | ‖(D.symm y).2‖ ≤ T}) ∧
      ContMDiffOn (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞ (fun y => ‖(D.symm y).2‖)
        {y | 0 < ‖(D.symm y).2‖} ∧
      ∀ T : ℝ, 0 < T → ∃ Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F))
          (TransportedCarrier e) (TransportedCarrier e) ∞,
        Ψ.source = interior {y | ‖(D.symm y).2‖ ≤ T} ∧ Ψ.target = univ := by
  intro D
  have hcont : Continuous (fun y => ‖(D.symm y).2‖) := by
    have h := (contMDiff_fiberRadiusSquared (IB := IB) (F := F) (V := V)).comp D.symm.contMDiff
    have hc := h.continuous.sqrt
    simpa only [Function.comp_def, fiberRadiusSquared, ← norm_eq_sqrt_real_inner] using hc
  refine ⟨hcont, isCompact_discCore D, ?_, ?_⟩
  · exact (contMDiffOn_discCoreRadius_off_zero D).mono fun y hy => norm_pos_iff.mp hy
  · intro T hT
    obtain ⟨Ψ, hΨs, hΨt⟩ := exists_partialDiffeomorph_discCore_interior_local D hT
    refine ⟨Ψ.trans D.toPartialDiffeomorph, ?_, ?_⟩
    · rw [PartialDiffeomorph.trans_source, hΨs]
      exact inter_eq_left.mpr fun x _ => mem_univ _
    · apply eq_univ_of_forall
      intro y
      refine ⟨mem_univ y, ?_⟩
      change D.symm y ∈ Ψ.target
      rw [hΨt]
      exact mem_univ _

theorem discCore_regularity_and_interiorCharts
    (D : Diffeomorph (IB.prod 𝓘(ℝ, F)) IN (TotalSpace F V) N ∞) :
    Continuous (fun y => ‖(D.symm y).2‖) ∧ (∀ T, IsCompact {y | ‖(D.symm y).2‖ ≤ T}) ∧
      (∀ y, 0 ≤ ‖(D.symm y).2‖) ∧
      ContMDiffOn IN 𝓘(ℝ, ℝ) ∞ (fun y => ‖(D.symm y).2‖) {y | 0 < ‖(D.symm y).2‖} ∧
      ∀ T : ℝ, 0 < T → ∃ Ψ : PartialDiffeomorph IN IN N N ∞,
        Ψ.source = interior {y | ‖(D.symm y).2‖ ≤ T} ∧ Ψ.target = univ := by
  have hcont : Continuous (fun y => ‖(D.symm y).2‖) := by
    have h := (contMDiff_fiberRadiusSquared (IB := IB) (F := F) (V := V)).comp D.symm.contMDiff
    simpa only [Function.comp_def, fiberRadiusSquared, ← norm_eq_sqrt_real_inner] using h.continuous.sqrt
  have hsub : {y : N | 0 < ‖(D.symm y).2‖} ⊆ {y : N | (D.symm y).2 ≠ 0} :=
    fun y hy => norm_pos_iff.mp hy
  refine ⟨hcont, isCompact_discCore D, fun y => norm_nonneg _,
    (contMDiffOn_discCoreRadius_off_zero D).mono hsub, fun T hT => ?_⟩
  obtain ⟨Ψ, hΨs, hΨt⟩ := exists_partialDiffeomorph_discCore_interior_local D hT
  refine ⟨Ψ.trans D.toPartialDiffeomorph, ?_, ?_⟩
  · rw [PartialDiffeomorph.trans_source, hΨs]
    exact inter_eq_left.mpr fun x _ => mem_univ _
  · apply eq_univ_of_forall
    intro y
    refine ⟨mem_univ y, ?_⟩
    change D.symm y ∈ Ψ.target
    rw [hΨt]
    exact mem_univ _

end Carrier

section Injectivity

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E'']
  [NormedSpace ℝ E''] {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace H''] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {I'' : ModelWithCorners ℝ E'' H''} {X Y Z : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y] [TopologicalSpace Z]
  [ChartedSpace H'' Z]

private theorem mfderiv_comp_injective_local {f : X → Y} {g : Y → Z} {x : X}
    (hf : MDifferentiableAt I I' f x) (hg : MDifferentiableAt I' I'' g (f x))
    (hfi : Injective (mfderiv I I' f x)) (hgi : Injective (mfderiv I' I'' g (f x))) :
    Injective (mfderiv I I'' (g ∘ f) x) := by
  rw [mfderiv_comp x hg hf]
  exact hgi.comp hfi

private theorem diffeomorph_mfderiv_injective_local (Φ : X ≃ₘ⟮I, I'⟯ Y) (x : X) :
    Injective (mfderiv I I' Φ x) := by
  have h1 : MDifferentiableAt I I' Φ x := Φ.contMDiff.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I' I Φ.symm (Φ x) := Φ.symm.contMDiff.mdifferentiableAt (by simp)
  have hid : mfderiv I I (Φ.symm ∘ Φ) x = mfderiv I I (@id X) x := by
    congr 1
    funext y
    exact Φ.symm_apply_apply y
  rw [mfderiv_comp x h2 h1, mfderiv_id] at hid
  intro v w hvw
  have := congrArg (mfderiv I' I Φ.symm (Φ x)) hvw
  have h3 := congrArg (fun L => L v) hid
  have h4 := congrArg (fun L => L w) hid
  simp only [ContinuousLinearMap.comp_apply] at h3 h4
  exact h3.symm.trans (this.trans h4)

end Injectivity

section DiscCoreVal

variable {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V IB]
  [IsContMDiffRiemannianBundle IB ∞ F V]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

theorem discCore_val_mfderiv_injective
    (D : Diffeomorph (IB.prod 𝓘(ℝ, F)) IN (TotalSpace F V) N ∞) {m : ℕ}
    (hd : Module.finrank ℝ (EB × F) = m + 1) (T : ℝ) (hT : 0 < T)
    (x : {x : N // ‖(D.symm x).2‖ ≤ T}) :
    let := discCoreChartedSpace D hd T hT
    Injective (mfderiv (morseModelWithCornersHalfSpace m) IN
      (Subtype.val : {x : N // ‖(D.symm x).2‖ ≤ T} → N) x) := by
  let := normClosedDiscBundleChartedSpace (IB := IB) (V := V) hd T hT
  let := closedDiscBundleChartedSpace (IB := IB) (V := V) hd T hT
  let := closedDiscBundle_isManifold (IB := IB) (V := V) hd T hT
  let := normClosedDiscBundle_isManifold (IB := IB) (V := V) hd T hT
  let := discCoreChartedSpace D hd T hT
  have hf : ContMDiff ((IB.prod 𝓘(ℝ, F)).transContinuousLinearEquiv (bundleRadiusBoundaryEquiv hd))
      𝓘(ℝ, ℝ) ∞ (fiberRadiusSquared (F := F) (V := V)) :=
    (bundleRadiusBoundaryEquiv hd).contMDiff_transContinuousLinearEquiv_left.mpr
      contMDiff_fiberRadiusSquared
  have hr : ∀ z : TotalSpace F V, fiberRadiusSquared z = T ^ 2 →
      mfderiv ((IB.prod 𝓘(ℝ, F)).transContinuousLinearEquiv (bundleRadiusBoundaryEquiv hd))
        𝓘(ℝ, ℝ) (fiberRadiusSquared (F := F) (V := V)) z ≠ 0 := by
    intro z hz hzero
    apply mfderiv_fiberRadiusSquared_level_ne_zero (IB := IB) hT z hz
    exact (isCriticalPointAt_transContinuousLinearEquiv_iff (IB.prod 𝓘(ℝ, F))
      (bundleRadiusBoundaryEquiv hd) (fiberRadiusSquared (F := F) (V := V)) z).mp hzero
  have hemb := DifferentialGeometry.Manifold.RegularLevel.isSmoothEmbedding_sublevel_val
    (J := IB.prod 𝓘(ℝ, F)) (e := bundleRadiusBoundaryEquiv hd) hf hr
  let Φ : Diffeomorph (morseModelWithCornersHalfSpace m) (morseModelWithCornersHalfSpace m)
      {x : N // ‖(D.symm x).2‖ ≤ T}
      {z : TotalSpace F V // fiberRadiusSquared z ≤ T ^ 2} ∞ :=
    (discCoreDiffeomorph D hd T hT).symm.trans
      (DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph
        (I := morseModelWithCornersHalfSpace m) (n := ∞)
        (normClosedDiscSublevelHomeomorph (F := F) (V := V) T hT))
  have hfun : (Subtype.val : {x : N // ‖(D.symm x).2‖ ≤ T} → N) =
      D ∘ ((Subtype.val : {z : TotalSpace F V // fiberRadiusSquared z ≤ T ^ 2} → TotalSpace F V) ∘
        Φ) := by
    funext y
    have hΦy : (Φ y).val = D.symm y.val := rfl
    simp only [Function.comp_apply, hΦy, D.apply_symm_apply]
  rw [hfun]
  have h1 : Injective (mfderiv (morseModelWithCornersHalfSpace m) (IB.prod 𝓘(ℝ, F))
      ((Subtype.val : {z : TotalSpace F V // fiberRadiusSquared z ≤ T ^ 2} → TotalSpace F V) ∘
        Φ) x) :=
    mfderiv_comp_injective_local (Φ.contMDiff.mdifferentiableAt (by simp))
      (hemb.contMDiff.mdifferentiableAt (by simp)) (diffeomorph_mfderiv_injective_local Φ x)
      (hemb.isImmersion.mfderiv_injective (by simp) _)
  exact mfderiv_comp_injective_local
    ((hemb.contMDiff.comp Φ.contMDiff).mdifferentiableAt (by simp))
    (D.contMDiff.mdifferentiableAt (by simp)) h1 (diffeomorph_mfderiv_injective_local D _)

end DiscCoreVal

section Frontier

variable {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [IsContMDiffRiemannianBundle IB ∞ F V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
  {Nc : Type*} [TopologicalSpace Nc] [ChartedSpace E3 Nc]

theorem image_frontier_discCore
    (D : Diffeomorph (IB.prod 𝓘(ℝ, F)) I3 (TotalSpace F V) Nc ∞) {T₀ : ℝ} (hT₀ : 0 < T₀)
    (Ψ : PartialDiffeomorph I3 I3 M Nc ∞) {A : Set M} (hA : IsClosed A) (hAs : A ⊆ Ψ.source)
    (hΨA : Ψ '' A = {y | ‖(D.symm y).2‖ ≤ T₀}) :
    Ψ '' frontier A = {y : Nc | ‖(D.symm y).2‖ = T₀} := by
  have hu : Continuous fun y : Nc => ‖(D.symm y).2‖ := by
    have h := (contMDiff_fiberRadiusSquared (IB := IB) (F := F) (V := V)).comp D.symm.contMDiff
    have hc := h.continuous.sqrt
    simpa only [Function.comp_def, fiberRadiusSquared, ← norm_eq_sqrt_real_inner] using hc
  have hcl : IsClosed (Ψ '' A) := by
    rw [hΨA]
    exact isClosed_le hu continuous_const
  rw [DifferentialGeometry.Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source
    Ψ hA hAs hcl, hΨA]
  exact DifferentialGeometry.Geometry.Operator.frontier_discCore_eq D.toHomeomorph hu hT₀

end Frontier

section Sublevel

variable {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V IB]
  [IsContMDiffRiemannianBundle IB ∞ F V]

theorem exists_closedDisc_diffeomorph_sublevel {m : ℕ}
    (hd : Module.finrank ℝ (EB × F) = m + 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (eM : E ≃L[ℝ] MorseModel (m + 1))
    (Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, F)) I (TotalSpace F V) M ∞)
    (hdisc : {z : TotalSpace F V | ‖z.2‖ ≤ 1} ⊆ Ψ.source)
    {f : M → ℝ} {a : ℝ}
    (hf : ContMDiff (I.transContinuousLinearEquiv eM) 𝓘(ℝ, ℝ) ∞ f)
    (hr : ∀ x, f x = a → mfderiv (I.transContinuousLinearEquiv eM) 𝓘(ℝ, ℝ) f x ≠ 0)
    (himg : (Ψ : TotalSpace F V → M) '' {z | ‖z.2‖ ≤ 1} = {x | f x ≤ a}) :
    let _ := normClosedDiscBundleChartedSpace (IB := IB) (V := V) hd 1 one_pos
    let _ := sublevelChartedSpace (I.transContinuousLinearEquiv eM) hf hr
    ∃ Φ : Diffeomorph (morseModelWithCornersHalfSpace m) (morseModelWithCornersHalfSpace m)
      {z : TotalSpace F V // ‖z.2‖ ≤ 1} {x : M // f x ≤ a} ∞, ∀ z, (Φ z : M) = Ψ z := by
  let J := bundleRadiusBoundaryModel (IB := IB) hd
  let I' := I.transContinuousLinearEquiv eM
  have hf₁ : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fiberRadiusSquared (F := F) (V := V)) :=
    (bundleRadiusBoundaryEquiv hd).contMDiff_transContinuousLinearEquiv_left.mpr
      contMDiff_fiberRadiusSquared
  have hr₁ : ∀ z : TotalSpace F V, fiberRadiusSquared z = 1 ^ 2 →
      mfderiv J 𝓘(ℝ, ℝ) (fiberRadiusSquared (F := F) (V := V)) z ≠ 0 := by
    intro z hz hzero
    apply mfderiv_fiberRadiusSquared_level_ne_zero (IB := IB) one_pos z hz
    exact (isCriticalPointAt_transContinuousLinearEquiv_iff (IB.prod 𝓘(ℝ, F))
      (bundleRadiusBoundaryEquiv hd) (fiberRadiusSquared (F := F) (V := V)) z).mp hzero
  have hrad : ∀ z : TotalSpace F V, fiberRadiusSquared z ≤ 1 ^ 2 ↔ ‖z.2‖ ≤ 1 := by
    intro z
    rw [fiberRadiusSquared, real_inner_self_eq_norm_sq]
    exact sq_le_sq₀ (norm_nonneg _) zero_le_one
  have hS₂ : {y | f y ≤ a} ⊆ Ψ.target := by
    rw [← himg]
    rintro y ⟨z, hz, rfl⟩
    exact Ψ.map_source (hdisc hz)
  have hψ : ContMDiffOn J I' ∞ Ψ Ψ.source :=
    (bundleRadiusBoundaryEquiv hd).contMDiffOn_transContinuousLinearEquiv_left.mpr
      (eM.contMDiffOn_transContinuousLinearEquiv_right.mpr Ψ.contMDiffOn)
  have hφ : ContMDiffOn I' J ∞ Ψ.symm Ψ.target :=
    eM.contMDiffOn_transContinuousLinearEquiv_left.mpr
      ((bundleRadiusBoundaryEquiv hd).contMDiffOn_transContinuousLinearEquiv_right.mpr
        Ψ.symm.contMDiffOn)
  have hψS : ∀ z : TotalSpace F V, fiberRadiusSquared z ≤ 1 ^ 2 → f (Ψ z) ≤ a := by
    intro z hz
    have h : Ψ z ∈ (Ψ : TotalSpace F V → M) '' {z | ‖z.2‖ ≤ 1} := ⟨z, (hrad z).1 hz, rfl⟩
    rw [himg] at h
    exact h
  have hφS : ∀ y, f y ≤ a → fiberRadiusSquared (Ψ.symm y) ≤ 1 ^ 2 := by
    intro y hy
    have h : y ∈ (Ψ : TotalSpace F V → M) '' {z | ‖z.2‖ ≤ 1} := by rw [himg]; exact hy
    obtain ⟨z, hz, rfl⟩ := h
    rw [Ψ.symm_apply_apply (hdisc hz)]
    exact (hrad z).2 hz
  obtain ⟨Φ₀, hΦ₀⟩ := exists_sublevel_diffeomorph_of_contMDiffOn J I' hf₁ hr₁ hf hr
    Ψ.open_source Ψ.open_target (fun z hz => hdisc ((hrad z).1 hz)) hS₂ hψ hφ hψS hφS
    (fun z hz => Ψ.symm_apply_apply (hdisc ((hrad z).1 hz)))
    (fun y hy => Ψ.apply_symm_apply (hS₂ hy))
  let _ := closedDiscBundleChartedSpace (IB := IB) (V := V) hd 1 one_pos
  have := closedDiscBundle_isManifold (IB := IB) (V := V) hd 1 one_pos
  let _ := sublevelChartedSpace I' hf hr
  let h := normClosedDiscSublevelHomeomorph (F := F) (V := V) 1 one_pos
  let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
    (H := MorseHalfSpace m) h
  let D := DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph
    (I := morseModelWithCornersHalfSpace m) (n := ∞) h
  refine ⟨D.trans Φ₀, fun z => ?_⟩
  change (Φ₀ (h z) : M) = Ψ z
  exact hΦ₀ (h z)

end Sublevel

section ClosedImage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [CompactSpace B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V IB]
  [IsContMDiffRiemannianBundle IB ∞ F V]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [IsManifold IB ∞ B]
  [ContMDiffVectorBundle ∞ F V IB] in
theorem isClosed_image_closedUnitDisc {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    (j : PartialDiffeomorph I I N M ∞)
    (eN : PartialDiffeomorph (IB.prod 𝓘(ℝ, F)) I (TotalSpace F V) N ∞)
    (hdisc : {z : TotalSpace F V | ‖z.2‖ ≤ 1} ⊆ eN.source)
    (hDN : (eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1} ⊆ j.source) :
    IsClosed ((j : N → M) '' ((eN : TotalSpace F V → N) '' {z | ‖z.2‖ ≤ 1})) := by
  obtain ⟨gB, hgB, heq⟩ := (inferInstance : IsContMDiffRiemannianBundle IB ∞ F V).exists_contMDiff
  have : IsContinuousRiemannianBundle F V := ⟨gB, hgB.continuous, heq⟩
  have hc : IsCompact {z : TotalSpace F V | ‖z.2‖ ≤ 1} := isCompact_closedDiscBundle 1
  have hc' := hc.image_of_continuousOn (eN.contMDiffOn.continuousOn.mono hdisc)
  exact (hc'.image_of_continuousOn (j.contMDiffOn.continuousOn.mono hDN)).isClosed

end ClosedImage


end DifferentialGeometry.Topology.VectorBundle
