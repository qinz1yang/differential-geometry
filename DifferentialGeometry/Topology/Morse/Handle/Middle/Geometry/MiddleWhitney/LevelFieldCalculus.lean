module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.TietzeExtension
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleLevels
public import DifferentialGeometry.Topology.Morse.Level.EmbeddedSlices

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart
  recombine)
open scoped Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.Topology
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ}

theorem exists_levelField_chartDir (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ} {m : ℕ}
    {φ : (Fin m → ℝ) → M} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hφ : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) I ∞ φ U)
    (himm : ∀ z ∈ U, Function.Injective (mfderiv 𝓘(ℝ, Fin m → ℝ) I φ z)) (hinj : InjOn φ U)
    (hlev : ∀ z ∈ U, f (φ z) = c) (hreg : ∀ z ∈ U, mfderiv I 𝓘(ℝ, ℝ) f (φ z) ≠ 0)
    (hopen : ∀ V ⊆ U, IsOpen V → ∃ G : Set M, IsOpen G ∧ φ '' V = G ∩ f ⁻¹' {c})
    (e : Fin m → ℝ) {K : Set (Fin m → ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (X : LevelField I f) (V : Set (Fin m → ℝ)), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ∀ z ∈ V, X.Y (φ z) = mfderiv 𝓘(ℝ, Fin m → ℝ) I φ z e := by
  classical
  have hloc : ∀ z₀ ∈ U, ∃ (O : Set M) (Y : (x : M) → TangentSpace I x), IsOpen O ∧ φ z₀ ∈ O ∧
      ContMDiffOn I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)) O ∧
      (∀ x ∈ O, dfV I f Y x = 0) ∧
      ∀ w ∈ U, φ w ∈ O → Y (φ w) = mfderiv 𝓘(ℝ, Fin m → ℝ) I φ w e := by
    intro z₀ hz₀
    obtain ⟨ψ, i₀, r, hr, hball, hψ0, hψs, hψis, hψf⟩ :=
      Morse.exists_levelChart hf (x₀ := φ z₀) (hreg z₀ hz₀)
    have hfx₀ : f (φ z₀) = c := hlev z₀ hz₀
    set D : Set (Fin m → ℝ) := U ∩ φ ⁻¹' ψ.target with hDdef
    have hDo : IsOpen D := hφ.continuousOn.isOpen_inter_preimage hU ψ.open_target
    have hz₀D : z₀ ∈ D :=
      ⟨hz₀, by rw [mem_preimage, ← hψ0]; exact ψ.map_source (hball (Metric.mem_ball_self hr))⟩
    have hDU : D ⊆ U := inter_subset_left
    set g : (Fin m → ℝ) → (Fin n → ℝ) := fun w => ψ.symm (φ w) with hgdef
    have hgs : ContDiffOn ℝ ∞ g D :=
      contMDiffOn_iff_contDiffOn.1 (hψis.comp (hφ.mono hDU) (fun w hw => hw.2))
    have hgd : ∀ w ∈ D, HasFDerivAt g (fderiv ℝ g w) w := fun w hw =>
      ((hgs.contDiffAt (hDo.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
    have hg0 : ∀ w ∈ D, g w i₀ = 0 := by
      intro w hw
      have h1 := hψf (g w) (ψ.map_target hw.2)
      rw [ψ.right_inv hw.2, hlev w hw.1, hfx₀] at h1
      linarith
    have hgi₀ : ∀ w ∈ D, ∀ a, fderiv ℝ g w a i₀ = 0 := by
      intro w hw a
      have h1 : HasFDerivAt (fun w => g w i₀)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀).comp (fderiv ℝ g w)) w :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀).hasFDerivAt.comp w (hgd w hw)
      have h2 : HasFDerivAt (fun w => g w i₀) (0 : (Fin m → ℝ) →L[ℝ] ℝ) w :=
        (hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hDo.mem_nhds hw) fun w' hw' => hg0 w' hw')
      have := congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ => L a) (h1.unique h2)
      simpa using this
    have hψd : ∀ y ∈ ψ.source, MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I ψ y := fun y hy =>
      (hψs.contMDiffAt (ψ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have hdφ : ∀ w ∈ D, ∀ a, mfderiv 𝓘(ℝ, Fin m → ℝ) I φ w a =
        mfderiv 𝓘(ℝ, Fin n → ℝ) I ψ (g w) (fderiv ℝ g w a) := by
      intro w hw a
      have h1 : HasMFDerivAt 𝓘(ℝ, Fin m → ℝ) I (ψ ∘ g) w
          ((mfderiv 𝓘(ℝ, Fin n → ℝ) I ψ (g w)).comp (fderiv ℝ g w)) :=
        (hψd (g w) (ψ.map_target hw.2)).hasMFDerivAt.comp w (hgd w hw).hasMFDerivAt
      have h2 : HasMFDerivAt 𝓘(ℝ, Fin m → ℝ) I φ w
          ((mfderiv 𝓘(ℝ, Fin n → ℝ) I ψ (g w)).comp (fderiv ℝ g w)) :=
        h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hDo.mem_nhds hw) fun w' hw' =>
          (ψ.right_inv hw'.2).symm)
      rw [h2.mfderiv]
      rfl
    set A : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) := fderiv ℝ g z₀ with hAdef
    have hAinj : Function.Injective A := by
      intro a b hab
      apply himm z₀ hz₀
      rw [hdφ z₀ hz₀D a, hdφ z₀ hz₀D b]
      exact congrArg _ hab
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range (A : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
    have : CompleteSpace ((Fin m → ℝ) × C) := FiniteDimensional.complete ℝ _
    set Gf : (Fin m → ℝ) × C → (Fin n → ℝ) := fun p => g p.1 + (p.2 : Fin n → ℝ) with hGfdef
    set Lp : (Fin m → ℝ) × C → ((Fin m → ℝ) × C →L[ℝ] (Fin n → ℝ)) := fun p =>
      (fderiv ℝ g p.1).comp (ContinuousLinearMap.fst ℝ _ _) +
        C.subtypeL.comp (ContinuousLinearMap.snd ℝ _ _) with hLpdef
    have hGd : ∀ p : (Fin m → ℝ) × C, p.1 ∈ D → HasFDerivAt Gf (Lp p) p := by
      intro p hp
      exact ((hgd p.1 hp).comp p (hasFDerivAt_fst)).add
        (C.subtypeL.hasFDerivAt.comp p hasFDerivAt_snd)
    have hD' : IsOpen (Prod.fst ⁻¹' D : Set ((Fin m → ℝ) × C)) := hDo.preimage continuous_fst
    have hGs : ContDiffOn ℝ ∞ Gf (Prod.fst ⁻¹' D) :=
      (hgs.comp contDiff_fst.contDiffOn (fun p hp => hp)).add
        (C.subtypeL.contDiff.comp contDiff_snd).contDiffOn
    have hbij : Function.Bijective (Lp (z₀, 0)) := by
      constructor
      · intro p q hpq
        have h1 : A (p.1 - q.1) = -((p.2 : Fin n → ℝ) - q.2) := by
          simp only [hLpdef, add_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            Submodule.subtypeL_apply] at hpq
          rw [map_sub]
          change fderiv ℝ g z₀ p.1 + _ = fderiv ℝ g z₀ q.1 + _ at hpq
          linear_combination hpq
        have h2 : A (p.1 - q.1) ∈ LinearMap.range (A : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ⊓ C := by
          refine ⟨⟨p.1 - q.1, rfl⟩, ?_⟩
          rw [h1]
          exact C.neg_mem (C.sub_mem p.2.2 q.2.2)
        rw [hC.inf_eq_bot, Submodule.mem_bot] at h2
        have h3 : p.1 = q.1 := sub_eq_zero.1 (hAinj (by rw [h2, map_zero]))
        have h4 : (p.2 : Fin n → ℝ) = q.2 := by
          rw [h2, eq_comm, neg_eq_zero, sub_eq_zero] at h1
          exact h1
        exact Prod.ext h3 (Subtype.ext h4)
      · intro y
        have hy : y ∈ LinearMap.range (A : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ⊔ C := by
          rw [hC.sup_eq_top]; trivial
        obtain ⟨a, ⟨b, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.1 hy
        exact ⟨(b, ⟨u, hu⟩), rfl⟩
    set Le : ((Fin m → ℝ) × C) ≃L[ℝ] (Fin n → ℝ) :=
      (LinearEquiv.ofBijective ((Lp (z₀, 0)) : ((Fin m → ℝ) × C) →ₗ[ℝ] (Fin n → ℝ))
        hbij).toContinuousLinearEquiv with hLedef
    have hLe : (Le : ((Fin m → ℝ) × C) →L[ℝ] (Fin n → ℝ)) = Lp (z₀, 0) := by
      exact ContinuousLinearMap.ext fun p => rfl
    have hz₀D' : ((z₀, (0 : C)) : (Fin m → ℝ) × C) ∈ Prod.fst ⁻¹' D := hz₀D
    have hGc₀ : ContDiffAt ℝ ∞ Gf (z₀, 0) := hGs.contDiffAt (hD'.mem_nhds hz₀D')
    have hGd₀ : HasFDerivAt Gf (Le : ((Fin m → ℝ) × C) →L[ℝ] (Fin n → ℝ)) (z₀, 0) := by
      rw [hLe]; exact hGd _ hz₀D
    set P := hGc₀.toOpenPartialHomeomorph Gf hGd₀ (by simp) with hPdef
    have hPcoe : (P : (Fin m → ℝ) × C → (Fin n → ℝ)) = Gf := rfl
    have hz₀P : ((z₀, (0 : C)) : (Fin m → ℝ) × C) ∈ P.source :=
      hGc₀.mem_toOpenPartialHomeomorph_source hGd₀ (by simp)
    set S : Set ((Fin m → ℝ) × C) := P.source ∩ (Prod.fst ⁻¹' D ∩
      (fun p => fderiv ℝ Gf p) ⁻¹' range
        (ContinuousLinearEquiv.toContinuousLinearMap (R₁ := ℝ) (R₂ := ℝ)
          (M₁ := (Fin m → ℝ) × C) (M₂ := Fin n → ℝ))) with hSdef
    have hSo : IsOpen S := P.open_source.inter
      ((hGs.continuousOn_fderiv_of_isOpen hD' (by simp)).isOpen_inter_preimage hD'
        ContinuousLinearEquiv.isOpen)
    have hz₀S : ((z₀, (0 : C)) : (Fin m → ℝ) × C) ∈ S :=
      ⟨hz₀P, hz₀D', ⟨Le, (hGd₀.fderiv).symm⟩⟩
    set T : Set (Fin n → ℝ) := P '' S with hTdef
    have hTo : IsOpen T := P.isOpen_image_of_subset_source hSo inter_subset_left
    have hPT : ∀ y ∈ T, P.symm y ∈ S ∧ y ∈ P.target := by
      rintro _ ⟨p, hp, rfl⟩
      rw [P.left_inv hp.1]
      exact ⟨hp, P.map_source hp.1⟩
    have hPsymm : ContDiffOn ℝ ∞ P.symm T := by
      intro y hy
      obtain ⟨hyS, hyt⟩ := hPT y hy
      obtain ⟨L, hL⟩ := hyS.2.2
      refine (P.contDiffAt_symm (f₀' := L) hyt ?_ ?_).contDiffWithinAt
      · rw [hL]
        exact (hGs.contDiffAt (hD'.mem_nhds hyS.2.1)).differentiableAt (by simp) |>.hasFDerivAt
      · exact hGs.contDiffAt (hD'.mem_nhds hyS.2.1)
    set N : Set (Fin m → ℝ) := {w | ((w, (0 : C)) : (Fin m → ℝ) × C) ∈ S} with hNdef
    have hNo : IsOpen N := hSo.preimage (continuous_id.prodMk continuous_const)
    have hND : N ⊆ D := fun w hw => hw.2.1
    obtain ⟨Gs, hGso, hGseq⟩ := hopen N (hND.trans hDU) hNo
    set O₁ : Set M := ψ.target ∩ ψ.symm ⁻¹' T with hO₁def
    have hO₁o : IsOpen O₁ := ψ.isOpen_inter_preimage_symm hTo
    set v : M → (Fin n → ℝ) := fun x => fderiv ℝ g (P.symm (ψ.symm x)).1 e with hvdef
    have hfd : ContDiffOn ℝ ∞ (fun w => fderiv ℝ g w e) D :=
      (hgs.fderiv_of_isOpen hDo (by simp)).clm_apply contDiffOn_const
    have hvT : ContDiffOn ℝ ∞ (fun y => fderiv ℝ g (P.symm y).1 e) T :=
      hfd.comp (contDiff_fst.comp_contDiffOn hPsymm) (fun y hy => (hPT y hy).1.2.1)
    have hv : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ v O₁ :=
      (contMDiffOn_iff_contDiffOn.2 hvT).comp (hψis.mono inter_subset_left) (fun x hx => hx.2)
    have hPw : ∀ w ∈ N, P.symm (g w) = (w, 0) := by
      intro w hw
      have h1 : P (w, 0) = g w := by
        rw [hPcoe]; simp [hGfdef]
      rw [← h1, P.left_inv hw.1]
    refine ⟨O₁ ∩ Gs, fun x => (mfderiv 𝓘(ℝ, Fin n → ℝ) I ψ (ψ.symm x) (v x) : TangentSpace I x),
      hO₁o.inter hGso, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨hz₀D.2, ?_⟩, ?_⟩
      · refine ⟨(z₀, 0), hz₀S, ?_⟩
        rw [hPcoe]; simp [hGfdef, hgdef]
      · have h1 : φ z₀ ∈ φ '' N := ⟨z₀, hz₀S, rfl⟩
        rw [hGseq] at h1
        exact h1.1
    · have h1 := hψs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) ψ.open_source.uniqueMDiffOn
      have h2 : ContMDiffOn I (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x =>
          (⟨ψ.symm x, v x⟩ : TangentBundle 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ))) O₁ := by
        intro x hx
        rw [Bundle.contMDiffWithinAt_totalSpace]
        refine ⟨(hψis.mono inter_subset_left) x hx, ?_⟩
        simp only [mfld_simps]
        exact hv x hx
      refine ((h1.comp h2 ?_).congr ?_).mono inter_subset_left
      · intro x hx
        exact ψ.map_target hx.1
      · intro x hx
        have hs : ψ.symm x ∈ ψ.source := ψ.map_target hx.1
        simp only [Function.comp, tangentMapWithin, mfderivWithin_of_isOpen ψ.open_source hs]
        exact Bundle.TotalSpace.ext (ψ.right_inv hx.1).symm HEq.rfl
    · intro x hx
      set y := ψ.symm x with hydef
      have hy : y ∈ ψ.source := ψ.map_target hx.1.1
      have hxy : ψ y = x := ψ.right_inv hx.1.1
      have hwD : (P.symm y).1 ∈ D := (hPT _ hx.1.2).1.2.1
      have hcomp : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (f ∘ ψ) y
          ((mfderiv I 𝓘(ℝ, ℝ) f (ψ y)).comp (mfderiv 𝓘(ℝ, Fin n → ℝ) I ψ y)) :=
        (hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp y (hψd y hy).hasMFDerivAt
      have hlin : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (f ∘ ψ) y
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀) := by
        have h1 : HasFDerivAt (fun y : Fin n → ℝ => f (φ z₀) + y i₀)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀) y :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀).hasFDerivAt.const_add _
        exact h1.hasMFDerivAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem (ψ.open_source.mem_nhds hy) fun y' hy' => hψf y' hy')
      have heq := hcomp.mfderiv.symm.trans hlin.mfderiv
      have h2 : mfderiv I 𝓘(ℝ, ℝ) f (ψ y) (mfderiv 𝓘(ℝ, Fin n → ℝ) I ψ y (v x)) = 0 :=
        (congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (v x)) heq).trans (hgi₀ _ hwD e)
      unfold dfV
      change NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, ℝ) f x
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I ψ y (v x))) = 0
      rw [← hxy] at h2 ⊢
      rw [h2]
      simp
    · intro w hw hwO
      have h1 : φ w ∈ φ '' N := by
        rw [hGseq]; exact ⟨hwO.2, hlev w hw⟩
      obtain ⟨w', hw'N, hw'⟩ := h1
      have hww' : w' = w := hinj (hDU (hND hw'N)) hw hw'
      subst hww'
      have hPw' := hPw w' hw'N
      change mfderiv 𝓘(ℝ, Fin n → ℝ) I ψ (g w') (fderiv ℝ g (P.symm (g w')).1 e) = _
      rw [hPw', hdφ w' (hND hw'N) e]
  have hloc' : ∀ z : Fin m → ℝ, ∃ (O : Set M) (Y : (x : M) → TangentSpace I x), IsOpen O ∧
      (z ∈ U → φ z ∈ O) ∧
      ContMDiffOn I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)) O ∧
      (∀ x ∈ O, dfV I f Y x = 0) ∧
      ∀ w ∈ U, φ w ∈ O → Y (φ w) = mfderiv 𝓘(ℝ, Fin m → ℝ) I φ w e := by
    intro z
    by_cases hz : z ∈ U
    · obtain ⟨O, Y, h1, h2, h3, h4, h5⟩ := hloc z hz
      exact ⟨O, Y, h1, fun _ => h2, h3, h4, h5⟩
    · exact ⟨∅, fun _ => 0, isOpen_empty, fun h => absurd h hz, contMDiffOn_empty,
        fun x hx => absurd hx (notMem_empty x), fun w _ hw => absurd hw (notMem_empty _)⟩
  choose O Y hO hzO hYs hYl hYe using hloc'
  have hKc : IsCompact (φ '' K) := hK.image_of_continuousOn (hφ.continuousOn.mono hKU)
  obtain ⟨t, χ, hχs, -, hχc, hχO, -, -, hχ1⟩ := exists_finite_smoothPartition (I := I) hKc hO
    (by rintro _ ⟨z, hz, rfl⟩; exact mem_iUnion.2 ⟨z, hzO z (hKU hz)⟩)
  have hZ : ∀ z, ∃ Z : LevelField I f, ∀ x, Z.Y x = χ z x • Y z x := fun z =>
    LevelField.exists_smul_of_contMDiffOn (hO z) (hYs z) (hYl z) (hχs z) (hχc z) (hχO z)
  choose Z hZ using hZ
  obtain ⟨X, hX⟩ := LevelField.exists_sum_smul t (χ := fun _ _ => (1 : ℝ))
    (fun _ _ => contMDiff_const) Z
  obtain ⟨S, hSo, hKS, hS1⟩ := mem_nhdsSet_iff_exists.1 hχ1
  refine ⟨X, U ∩ φ ⁻¹' S, hφ.continuousOn.isOpen_inter_preimage hU hSo,
    fun z hz => ⟨hKU hz, hKS ⟨z, hz, rfl⟩⟩, inter_subset_left, ?_⟩
  rintro z ⟨hzU, hzS⟩
  rw [hX]
  have hterm : ∀ i ∈ t, (1 : ℝ) • (Z i).Y (φ z) =
      χ i (φ z) • (mfderiv 𝓘(ℝ, Fin m → ℝ) I φ z e : TangentSpace I (φ z)) := by
    intro i _
    rw [one_smul, hZ]
    by_cases h : φ z ∈ tsupport (χ i)
    · rw [hYe i z hzU (hχO i h)]
    · rw [image_eq_zero_of_notMem_tsupport h, zero_smul, zero_smul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, hS1 hzS, one_smul]

theorem LevelField.flow_eq_of_chartDir (X : LevelField I f) {m : ℕ} {φ : (Fin m → ℝ) → M}
    {V : Set (Fin m → ℝ)} (hV : IsOpen V) (hφ : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) I ∞ φ V)
    {e : Fin m → ℝ} (hX : ∀ z ∈ V, X.Y (φ z) = mfderiv 𝓘(ℝ, Fin m → ℝ) I φ z e)
    {z : Fin m → ℝ} {s : ℝ} (hseg : ∀ τ ∈ uIcc 0 s, z + τ • e ∈ V) :
    X.flow s (φ z) = φ (z + s • e) := by
  classical
  have hAo : IsOpen {τ : ℝ | z + τ • e ∈ V} :=
    hV.preimage (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨δ, hδ, hδA⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := s)).exists_thickening_subset_open
    hAo (fun τ hτ => hseg τ hτ)
  have hab : min 0 s ≤ max 0 s := min_le_max
  have hIoo : Ioo (min 0 s - δ) (max 0 s + δ) ⊆ {τ : ℝ | z + τ • e ∈ V} := by
    intro τ hτ
    apply hδA
    rw [Metric.mem_thickening_iff]
    refine ⟨max (min 0 s) (min τ (max 0 s)), ?_, ?_⟩
    · rw [uIcc]
      exact ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    · rw [Real.dist_eq, abs_sub_lt_iff]
      obtain ⟨h1, h2⟩ := hτ
      constructor <;> rcases max_cases (min 0 s) (min τ (max 0 s)) with h | h <;>
        rcases min_cases τ (max 0 s) with h' | h' <;> linarith [h.1, h'.1]
  have hγ : IsMIntegralCurveOn (fun τ : ℝ => φ (z + τ • e)) X.Y (Ioo (min 0 s - δ) (max 0 s + δ)) := by
    intro τ hτ
    have hw : z + τ • e ∈ V := hIoo hτ
    have hφd : HasMFDerivAt 𝓘(ℝ, Fin m → ℝ) I φ (z + τ • e)
        (mfderiv 𝓘(ℝ, Fin m → ℝ) I φ (z + τ • e)) :=
      ((hφ.contMDiffAt (hV.mem_nhds hw)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin m → ℝ) (fun τ : ℝ => z + τ • e) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight e) := by
      have h0 : HasFDerivAt (fun τ : ℝ => z + τ • e) ((1 : ℝ →L[ℝ] ℝ).smulRight e) τ := by
        have h1 := (((hasDerivAt_id τ).smul_const e).const_add z).hasFDerivAt
        simp only [id, one_smul] at h1
        exact h1
      exact hasMFDerivAt_iff_hasFDerivAt.mpr h0
    have hc := hφd.comp τ hlin
    have heq : (mfderiv 𝓘(ℝ, Fin m → ℝ) I φ (z + τ • e)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight e) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (X.Y (φ (z + τ • e))) := by
      rw [hX _ hw]
      ext
      simp only [ContinuousLinearMap.comp_apply]
      refine (congrArg (mfderiv 𝓘(ℝ, Fin m → ℝ) I φ (z + τ • e))
        (show ((1 : ℝ →L[ℝ] ℝ).smulRight e) 1 = e by simp)).trans ?_
      simp
    exact (hc.congr_mfderiv heq).hasMFDerivWithinAt
  have hflow : IsMIntegralCurveOn (fun τ : ℝ => X.flow τ (φ z)) X.Y
      (Ioo (min 0 s - δ) (max 0 s + δ)) :=
    (DifferentialGeometry.Analysis.ODE.curveAt_integralCurve X.Y _ (φ z)).isMIntegralCurveOn _
  have h0 : (0 : ℝ) ∈ Ioo (min 0 s - δ) (max 0 s + δ) :=
    ⟨by linarith [min_le_left (0 : ℝ) s], by linarith [le_max_left (0 : ℝ) s]⟩
  have hs : s ∈ Ioo (min 0 s - δ) (max 0 s + δ) :=
    ⟨by linarith [min_le_right (0 : ℝ) s], by linarith [le_max_right (0 : ℝ) s]⟩
  have hv1 : ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) 1 (fun x => (⟨x, X.Y x⟩ : TangentBundle I M)) :=
    X.smooth.of_le (by norm_num)
  have hEq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0 hv1 hflow hγ
    (by
      simp only [zero_smul, add_zero]
      exact DifferentialGeometry.Analysis.ODE.curveAt_zero X.Y _ (φ z))
  exact hEq hs

theorem LevelField.comp_flow (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (X : LevelField I f) (t : ℝ)
    (x : M) : f (X.flow t x) = f x := by
  obtain ⟨-, hlev, -⟩ := flowChart_spec (d := 0) (r := 1) (m := 1) hf rfl ![X]
    (fun _ => x) (Ω := Set.univ) isOpen_univ contMDiffOn_const
  have h := hlev ![t]
  have heq : flowChart 0 1 ![X] (fun _ => x) (m := 1) ![t] = X.flow t x := by
    simp [flowChart, coordN, List.finRange_succ]
  rw [heq] at h
  exact h

theorem LevelField.eventually_flow_eq_of_chartDir (X : LevelField I f) {m : ℕ}
    {φ : (Fin m → ℝ) → M} {V : Set (Fin m → ℝ)} (hV : IsOpen V)
    (hφ : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) I ∞ φ V) {e : Fin m → ℝ}
    (hX : ∀ z ∈ V, X.Y (φ z) = mfderiv 𝓘(ℝ, Fin m → ℝ) I φ z e) {z₀ : Fin m → ℝ} (hz₀ : z₀ ∈ V) :
    ∀ᶠ p : (Fin m → ℝ) × ℝ in 𝓝 (z₀, 0),
      p.1 + p.2 • e ∈ V ∧ X.flow p.2 (φ p.1) = φ (p.1 + p.2 • e) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV z₀ hz₀
  have hc : (0 : ℝ) < r / 2 / (‖e‖ + 1) := by positivity
  have h1 : ∀ᶠ p : (Fin m → ℝ) × ℝ in 𝓝 (z₀, 0), dist p.1 z₀ < r / 2 :=
    (continuous_fst.tendsto (z₀, (0 : ℝ))) (Metric.ball_mem_nhds z₀ (by positivity))
  have h2 : ∀ᶠ p : (Fin m → ℝ) × ℝ in 𝓝 (z₀, 0), dist p.2 0 < r / 2 / (‖e‖ + 1) :=
    (continuous_snd.tendsto (z₀, (0 : ℝ))) (Metric.ball_mem_nhds (0 : ℝ) hc)
  filter_upwards [h1, h2] with p hp1 hp2
  have hseg : ∀ τ ∈ uIcc 0 p.2, p.1 + τ • e ∈ V := by
    intro τ hτ
    apply hball
    rw [Metric.mem_ball]
    have hτ' : |τ| ≤ |p.2| := by
      rcases le_total 0 p.2 with h | h
      · rw [uIcc_of_le h] at hτ
        rw [abs_of_nonneg hτ.1, abs_of_nonneg h]; exact hτ.2
      · rw [uIcc_of_ge h] at hτ
        rw [abs_of_nonpos hτ.2, abs_of_nonpos h]; linarith [hτ.1]
    have hp2' : |p.2| < r / 2 / (‖e‖ + 1) := by
      simpa [Real.dist_eq] using hp2
    have hne : ‖τ • e‖ < r / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have he : 0 ≤ ‖e‖ := norm_nonneg e
      have hlt : |p.2| * (‖e‖ + 1) < r / 2 := by
        rwa [lt_div_iff₀ (by positivity)] at hp2'
      nlinarith [abs_nonneg τ, abs_nonneg p.2]
    calc dist (p.1 + τ • e) z₀ ≤ dist p.1 z₀ + ‖τ • e‖ := by
          rw [dist_eq_norm, dist_eq_norm]
          calc ‖p.1 + τ • e - z₀‖ = ‖(p.1 - z₀) + τ • e‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
      _ < r / 2 + r / 2 := add_lt_add hp1 hne
      _ = r := by ring
  refine ⟨hseg p.2 right_mem_uIcc, ?_⟩
  exact X.flow_eq_of_chartDir hV hφ hX hseg

theorem LevelField.exists_flow_mem (X : LevelField I f) {γ : ℝ → M} (hγ : Continuous γ)
    {J : Set ℝ} (hJ : IsCompact J) {O : Set M} (hO : IsOpen O) (hJO : ∀ t ∈ J, γ t ∈ O) :
    ∃ η > 0, ∀ t t' : ℝ, t' ∈ J → |t - t'| < η → ∀ s : ℝ, |s| < η → X.flow s (γ t) ∈ O := by
  have hF : Continuous (fun p : ℝ × ℝ => X.flow p.2 (γ p.1)) := by
    have hΦ := (DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_compactSupport
      X.Y X.smooth X.compact).continuous
    exact hΦ.comp (continuous_snd.prodMk (hγ.comp continuous_fst))
  have hP : IsOpen ((fun p : ℝ × ℝ => X.flow p.2 (γ p.1)) ⁻¹' O) := hO.preimage hF
  have hK : IsCompact (J ×ˢ ({0} : Set ℝ)) := hJ.prod isCompact_singleton
  have hKP : J ×ˢ ({0} : Set ℝ) ⊆ (fun p : ℝ × ℝ => X.flow p.2 (γ p.1)) ⁻¹' O := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    simp only [Set.mem_singleton_iff] at hs
    subst hs
    have h0 : X.flow 0 (γ t) = γ t :=
      DifferentialGeometry.Analysis.ODE.curveAt_zero _ _ (γ t)
    simp only [Set.mem_preimage, h0]
    exact hJO t ht
  obtain ⟨δ, hδ, hδP⟩ := hK.exists_thickening_subset_open hP hKP
  refine ⟨δ, hδ, fun t t' ht' htt' s hs => ?_⟩
  have hmem : (t, s) ∈ Metric.thickening δ (J ×ˢ ({0} : Set ℝ)) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(t', 0), ⟨ht', rfl⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt htt' hs
  exact hδP hmem

end DifferentialGeometry.Topology
end
