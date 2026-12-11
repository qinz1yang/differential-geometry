module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.Clamp.Smooth
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.LinearEquiv
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Smoothness
public import DifferentialGeometry.Geometry.Comparison.Variation.ExponentialEndpoint

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Variation




open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [I.Boundaryless] in
lemma ContMDiffAt.smul_tangentBundleAlong
    {gamma : ℝ → M} {a : ℝ → ℝ}
    {V : ∀ t, TangentSpace I (gamma t)} {t : ℝ} {n : WithTop ℕ∞}
    (ha : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n a t)
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n
      (fun s : ℝ ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma s) (V s) : TangentBundle I M)) t) :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n
      (fun s : ℝ ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma s) (a s • V s) : TangentBundle I M)) t := by
  rw [Bundle.contMDiffAt_totalSpace_iff] at hV ⊢
  refine ⟨hV.1, ?_⟩
  let e := trivializationAt E (TangentSpace I) (gamma t)
  apply (ha.smul hV.2).congr_of_eventuallyEq
  have he : ∀ᶠ s in 𝓝 t, gamma s ∈ e.baseSet := by
    apply hV.1.continuousAt
    exact e.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (gamma t))
  filter_upwards [he] with s hs
  change (e ⟨gamma s, a s • V s⟩).2 = a s • (e ⟨gamma s, V s⟩).2
  exact (e.linear ℝ hs).map_smul (a s) (V s)

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_smooth_parallel_unit_field_with_terminal
    (g : SmoothRiemannianMetric I M)
    (gamma : ℝ → M)
    (hgamma : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma)
    (L : ℝ) (hL : 0 < L)
    (vL : TangentSpace I (gamma L))
    (hvL : g.inner (gamma L) vL vL = 1) :
    ∃ (Gamma : ℝ → M) (V : ∀ t, TangentSpace I (Gamma t)),
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ (TotalSpace.mk' E
          (E := (TangentSpace I : M → Type _)) (Gamma t) (V t) :
            TangentBundle I M)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L, Gamma t = gamma t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L, Gamma =ᶠ[𝓝 t] gamma) ∧
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (Gamma L) (V L) : TangentBundle I M) =
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma L) vL : TangentBundle I M) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L,
        DifferentiableAt ℝ (chartRepAt (I := I) Gamma V t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L,
        covDerivAlong (I := I) g Gamma V t = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L,
        g.inner (Gamma t) (V t) (V t) = 1) ∧
      ∃ W : ∀ t, TangentSpace I (Gamma t),
        ContMDiff 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
          (fun t ↦ (TotalSpace.mk' E
            (E := (TangentSpace I : M → Type _)) (Gamma t) (W t) :
              TangentBundle I M)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) L, W t = (t / L) • V t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) L,
          covDerivAlong (I := I) g Gamma W t = (1 / L) • V t) ∧
        ∃ K : Set (TangentBundle I M), IsCompact K ∧
          ∀ t : ℝ,
            (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
              (Gamma t) (W t) : TangentBundle I M) ∈ K := by
  classical
  let hgamma2 : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) gamma :=
    hgamma.of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  let e := Connection.ParallelTransport.Construction.parallelTransportLinearEquivOnIcc (I := I) g gamma hgamma2 hL
  let v0 : TangentSpace I (gamma 0) := e.symm vL
  obtain ⟨delta, hdelta, P, hP0, hPdiff, hPpar, hPsmooth⟩ :=
    Connection.ParallelTransport.Construction.parallelTransport_section_contMDiffOn_Ioo (I := I) g gamma hgamma hL v0
  have hIcc_sub : Set.Icc (0 : ℝ) L ⊆ Set.Ioo (-delta) (L + delta) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  let Q : ∀ t, TangentSpace I (gamma t) :=
    Connection.ParallelTransport.Construction.parallelTransportSectionOnIcc (I := I) g gamma hgamma2 hL v0
  have hPQ : ∀ t ∈ Set.Icc (0 : ℝ) L, P t = Q t := by
    apply Connection.ParallelTransport.Construction.parallel_transport_unique_of_eq_at_point (I := I) g gamma
      (N := 2) le_rfl hgamma2 P Q
    · intro t ht
      exact hPdiff t (hIcc_sub ht)
    · intro t ht
      exact Connection.ParallelTransport.Construction.parallelTransportSectionOnIcc_differentiableAt
        (I := I) g gamma hgamma2 hL v0 ht
    · intro t ht
      exact hPpar t (hIcc_sub ht)
    · intro t ht
      exact Connection.ParallelTransport.Construction.parallelTransportSectionOnIcc_covDerivAlong
        (I := I) g gamma hgamma2 hL v0 ht
    · exact ⟨le_rfl, hL.le⟩
    · exact hP0.trans
        (Connection.ParallelTransport.Construction.parallelTransportSectionOnIcc_initial
          (I := I) g gamma hgamma2 hL v0).symm
  have hPL : P L = vL := by
    rw [hPQ L ⟨hL.le, le_rfl⟩]
    change e v0 = vL
    exact e.apply_symm_apply vL
  have hPunit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (gamma t) (P t) (P t) = 1 := by
    intro t ht
    have hconst := Connection.ParallelTransport.Construction.parallel_transport_preserves_inner_product
      (I := I) g gamma (N := 2) le_rfl hgamma2 P P
      (fun s hs ↦ hPdiff s (hIcc_sub hs))
      (fun s hs ↦ hPdiff s (hIcc_sub hs))
      (fun s hs ↦ hPpar s (hIcc_sub hs))
      (fun s hs ↦ hPpar s (hIcc_sub hs))
    have ht0 := hconst t ht
    have hL0 := hconst L ⟨hL.le, le_rfl⟩
    have hinit : g.inner (gamma 0) (P 0) (P 0) = 1 := by
      rw [← hL0, hPL, hvL]
    exact ht0.trans hinit
  obtain ⟨rho, hrho, hrho_id, hrho_deriv, hrho_range⟩ :=
    DifferentialGeometry.exists_smooth_time_clamp
      (-delta / 4) (L + delta / 4) (delta / 4)
      (by linarith) (by positivity)
  have hrho_mem : ∀ t : ℝ, rho t ∈ Set.Ioo (-delta) (L + delta) := by
    intro t
    have ht := hrho_range t
    constructor <;> linarith [ht.1, ht.2, hdelta]
  have hcore : Set.Icc (0 : ℝ) L ⊆
      Set.Icc (-delta / 4) (L + delta / 4) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2, hdelta]
  let Gamma : ℝ → M := fun t ↦ gamma (rho t)
  let V : ∀ t, TangentSpace I (Gamma t) := fun t ↦ P (rho t)
  have hrhoM : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ rho := by
    rwa [contMDiff_iff_contDiff]
  have htotal : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (Gamma t) (V t) :
          TangentBundle I M)) := by
    have hcomp := hPsmooth.comp (s := Set.univ) hrhoM.contMDiffOn
      (fun t _ht ↦ hrho_mem t)
    rw [contMDiffOn_univ] at hcomp
    change ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      ((fun t ↦ (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (gamma t) (P t) :
          TangentBundle I M)) ∘ rho)
    exact hcomp
  have hGamma : ∀ t ∈ Set.Icc (0 : ℝ) L, Gamma t = gamma t := by
    intro t ht
    simp only [Gamma, hrho_id t (hcore ht)]
  have hGammaGerm : ∀ t ∈ Set.Icc (0 : ℝ) L, Gamma =ᶠ[𝓝 t] gamma := by
    intro t ht
    have htOpen : t ∈ Set.Ioo (-delta / 4) (L + delta / 4) := by
      constructor <;> linarith [ht.1, ht.2, hdelta]
    filter_upwards [isOpen_Ioo.mem_nhds htOpen] with s hs
    change gamma (rho s) = gamma s
    rw [hrho_id s ⟨hs.1.le, hs.2.le⟩]
  have hterminal :
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (Gamma L) (V L) : TangentBundle I M) =
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma L) vL : TangentBundle I M) := by
    change
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma (rho L)) (P (rho L)) : TangentBundle I M) =
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma L) vL : TangentBundle I M)
    rw [show rho L = L from hrho_id L (hcore ⟨hL.le, le_rfl⟩)]
    exact congrArg
      (fun w : TangentSpace I (gamma L) ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma L) w : TangentBundle I M)) hPL
  have hVdiff : ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (chartRepAt (I := I) Gamma V t) t := by
    intro t _ht
    exact Connection.ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two (I := I)
      ((htotal.contMDiffAt (x := t)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))))
  have hVpar : ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g Gamma V t = 0 := by
    intro t ht
    have hcomp := Connection.ParallelTransport.Derivative.covDerivAlong_comp (I := I) g gamma P rho t
      (hgamma.mdifferentiableAt (by simp))
      (hPdiff (rho t) (hrho_mem t))
      ((hrho.differentiable (by simp)) t)
    have hPzero := hPpar (rho t) (hrho_mem t)
    rw [hPzero, smul_zero] at hcomp
    simpa only [Gamma, V] using hcomp
  have hVunit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (Gamma t) (V t) (V t) = 1 := by
    intro t ht
    change g.inner (gamma (rho t)) (P (rho t)) (P (rho t)) = 1
    rw [show rho t = t from hrho_id t (hcore ht)]
    exact hPunit t ht
  let scalar : ℝ → ℝ := fun t ↦ rho t / L
  let W : ∀ t, TangentSpace I (Gamma t) := fun t ↦ scalar t • V t
  have hscalar : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ scalar := by
    exact hrhoM.div_const L
  have hWtotalInf : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (Gamma t) (W t) :
          TangentBundle I M)) := by
    exact hscalar.smul_bundle htotal
  have hWtotal : ContMDiff 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
      (fun t ↦ (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (Gamma t) (W t) :
          TangentBundle I M)) :=
    hWtotalInf.of_le
      (WithTop.coe_le_coe.mpr (le_top : (8 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have hWradial : ∀ t ∈ Set.Icc (0 : ℝ) L, W t = (t / L) • V t := by
    intro t ht
    change (rho t / L) • V t = (t / L) • V t
    rw [hrho_id t (hcore ht)]
  have hWcov : ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g Gamma W t = (1 / L) • V t := by
    intro t ht
    have hscalarDeriv : HasDerivAt scalar (1 / L) t := by
      change HasDerivAt (fun s : ℝ ↦ rho s / L) (1 / L) t
      convert (hrho_deriv t (hcore ht)).div_const L using 1
    have hcov := Connection.ParallelTransport.Derivative.covDerivAlong_smulFun (I := I) g Gamma scalar V t
      hscalarDeriv.differentiableAt (hVdiff t ht)
    rw [hscalarDeriv.deriv, hVpar t ht, smul_zero, add_zero] at hcov
    simpa only [W] using hcov
  let carrierMap : ℝ → TangentBundle I M := fun s ↦
    (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
      (gamma s) ((s / L) • P s) : TangentBundle I M)
  let carrier : Set (TangentBundle I M) :=
    carrierMap '' Set.Icc (-delta / 2) (L + delta / 2)
  have hcarrierSub :
      Set.Icc (-delta / 2) (L + delta / 2) ⊆
        Set.Ioo (-delta) (L + delta) := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2, hdelta]
  have hcarrierSmooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ carrierMap
      (Set.Icc (-delta / 2) (L + delta / 2)) := by
    have hcoeff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun s : ℝ ↦ s / L) :=
      contMDiff_id.div_const L
    intro s hs
    have hPat := (hPsmooth s (hcarrierSub hs)).contMDiffAt
      (isOpen_Ioo.mem_nhds (hcarrierSub hs))
    exact ContMDiffAt.smul_tangentBundleAlong (I := I)
      hcoeff.contMDiffAt hPat |>.contMDiffWithinAt
  have hcarrierCompact : IsCompact carrier :=
    isCompact_Icc.image_of_continuousOn hcarrierSmooth.continuousOn
  have hWmem : ∀ t : ℝ,
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (Gamma t) (W t) : TangentBundle I M) ∈ carrier := by
    intro t
    refine ⟨rho t, ?_, ?_⟩
    · have ht := hrho_range t
      constructor <;> linarith [ht.1, ht.2]
    rfl
  exact ⟨Gamma, V, htotal, hGamma, hGammaGerm, hterminal, hVdiff, hVpar, hVunit,
    W, hWtotal, hWradial, hWcov, carrier, hcarrierCompact, hWmem⟩




end DifferentialGeometry.Geometry.Comparison.Variation

end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Variation




open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem exists_smooth_parallel_field_with_terminal
    (g : SmoothRiemannianMetric I M)
    (gamma : ℝ → M)
    (hgamma : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma)
    (L : ℝ) (hL : 0 < L)
    (vL : TangentSpace I (gamma L)) :
    ∃ (Gamma : ℝ → M) (V : ∀ t, TangentSpace I (Gamma t)),
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ (TotalSpace.mk' E
          (E := (TangentSpace I : M → Type _)) (Gamma t) (V t) :
            TangentBundle I M)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L, Gamma t = gamma t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L, Gamma =ᶠ[𝓝 t] gamma) ∧
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (Gamma L) (V L) : TangentBundle I M) =
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma L) vL : TangentBundle I M) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L,
        DifferentiableAt ℝ (chartRepAt (I := I) Gamma V t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L,
        covDerivAlong (I := I) g Gamma V t = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) L,
        g.inner (Gamma t) (V t) (V t) = g.inner (gamma L) vL vL) ∧
      ∃ W : ∀ t, TangentSpace I (Gamma t),
        ContMDiff 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
          (fun t ↦ (TotalSpace.mk' E
            (E := (TangentSpace I : M → Type _)) (Gamma t) (W t) :
              TangentBundle I M)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) L, W t = (t / L) • V t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) L,
          covDerivAlong (I := I) g Gamma W t = (1 / L) • V t) ∧
        ∃ K : Set (TangentBundle I M), IsCompact K ∧
          ∀ t : ℝ,
            (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
              (Gamma t) (W t) : TangentBundle I M) ∈ K := by
  classical
  let hgamma2 : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) gamma :=
    hgamma.of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  let e := Connection.ParallelTransport.Construction.parallelTransportLinearEquivOnIcc (I := I) g gamma hgamma2 hL
  let v0 : TangentSpace I (gamma 0) := e.symm vL
  obtain ⟨delta, hdelta, P, hP0, hPdiff, hPpar, hPsmooth⟩ :=
    Connection.ParallelTransport.Construction.parallelTransport_section_contMDiffOn_Ioo (I := I) g gamma hgamma hL v0
  have hIcc_sub : Set.Icc (0 : ℝ) L ⊆ Set.Ioo (-delta) (L + delta) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  let Q : ∀ t, TangentSpace I (gamma t) :=
    Connection.ParallelTransport.Construction.parallelTransportSectionOnIcc (I := I) g gamma hgamma2 hL v0
  have hPQ : ∀ t ∈ Set.Icc (0 : ℝ) L, P t = Q t := by
    apply Connection.ParallelTransport.Construction.parallel_transport_unique_of_eq_at_point (I := I) g gamma
      (N := 2) le_rfl hgamma2 P Q
    · intro t ht
      exact hPdiff t (hIcc_sub ht)
    · intro t ht
      exact Connection.ParallelTransport.Construction.parallelTransportSectionOnIcc_differentiableAt
        (I := I) g gamma hgamma2 hL v0 ht
    · intro t ht
      exact hPpar t (hIcc_sub ht)
    · intro t ht
      exact Connection.ParallelTransport.Construction.parallelTransportSectionOnIcc_covDerivAlong
        (I := I) g gamma hgamma2 hL v0 ht
    · exact ⟨le_rfl, hL.le⟩
    · exact hP0.trans
        (Connection.ParallelTransport.Construction.parallelTransportSectionOnIcc_initial
          (I := I) g gamma hgamma2 hL v0).symm
  have hPL : P L = vL := by
    rw [hPQ L ⟨hL.le, le_rfl⟩]
    change e v0 = vL
    exact e.apply_symm_apply vL
  have hPnorm : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (gamma t) (P t) (P t) = g.inner (gamma L) vL vL := by
    intro t ht
    have hconst := Connection.ParallelTransport.Construction.parallel_transport_preserves_inner_product
      (I := I) g gamma (N := 2) le_rfl hgamma2 P P
      (fun s hs ↦ hPdiff s (hIcc_sub hs))
      (fun s hs ↦ hPdiff s (hIcc_sub hs))
      (fun s hs ↦ hPpar s (hIcc_sub hs))
      (fun s hs ↦ hPpar s (hIcc_sub hs))
    have ht0 := hconst t ht
    have hL0 := hconst L ⟨hL.le, le_rfl⟩
    exact ht0.trans (by simpa only [hPL] using hL0.symm)
  obtain ⟨rho, hrho, hrho_id, hrho_deriv, hrho_range⟩ :=
    DifferentialGeometry.exists_smooth_time_clamp
      (-delta / 4) (L + delta / 4) (delta / 4)
      (by linarith) (by positivity)
  have hrho_mem : ∀ t : ℝ, rho t ∈ Set.Ioo (-delta) (L + delta) := by
    intro t
    have ht := hrho_range t
    constructor <;> linarith [ht.1, ht.2, hdelta]
  have hcore : Set.Icc (0 : ℝ) L ⊆
      Set.Icc (-delta / 4) (L + delta / 4) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2, hdelta]
  let Gamma : ℝ → M := fun t ↦ gamma (rho t)
  let V : ∀ t, TangentSpace I (Gamma t) := fun t ↦ P (rho t)
  have hrhoM : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ rho := by
    rwa [contMDiff_iff_contDiff]
  have htotal : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (Gamma t) (V t) :
          TangentBundle I M)) := by
    have hcomp := hPsmooth.comp (s := Set.univ) hrhoM.contMDiffOn
      (fun t _ht ↦ hrho_mem t)
    rw [contMDiffOn_univ] at hcomp
    change ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      ((fun t ↦ (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (gamma t) (P t) :
          TangentBundle I M)) ∘ rho)
    exact hcomp
  have hGamma : ∀ t ∈ Set.Icc (0 : ℝ) L, Gamma t = gamma t := by
    intro t ht
    simp only [Gamma, hrho_id t (hcore ht)]
  have hGammaGerm : ∀ t ∈ Set.Icc (0 : ℝ) L, Gamma =ᶠ[𝓝 t] gamma := by
    intro t ht
    have htOpen : t ∈ Set.Ioo (-delta / 4) (L + delta / 4) := by
      constructor <;> linarith [ht.1, ht.2, hdelta]
    filter_upwards [isOpen_Ioo.mem_nhds htOpen] with s hs
    change gamma (rho s) = gamma s
    rw [hrho_id s ⟨hs.1.le, hs.2.le⟩]
  have hterminal :
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (Gamma L) (V L) : TangentBundle I M) =
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma L) vL : TangentBundle I M) := by
    change
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma (rho L)) (P (rho L)) : TangentBundle I M) =
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma L) vL : TangentBundle I M)
    rw [show rho L = L from hrho_id L (hcore ⟨hL.le, le_rfl⟩)]
    exact congrArg
      (fun w : TangentSpace I (gamma L) ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma L) w : TangentBundle I M)) hPL
  have hVdiff : ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (chartRepAt (I := I) Gamma V t) t := by
    intro t _ht
    exact Connection.ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two (I := I)
      ((htotal.contMDiffAt (x := t)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))))
  have hVpar : ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g Gamma V t = 0 := by
    intro t ht
    have hcomp := Connection.ParallelTransport.Derivative.covDerivAlong_comp (I := I) g gamma P rho t
      (hgamma.mdifferentiableAt (by simp))
      (hPdiff (rho t) (hrho_mem t))
      ((hrho.differentiable (by simp)) t)
    have hPzero := hPpar (rho t) (hrho_mem t)
    rw [hPzero, smul_zero] at hcomp
    simpa only [Gamma, V] using hcomp
  have hVnorm : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (Gamma t) (V t) (V t) = g.inner (gamma L) vL vL := by
    intro t ht
    change g.inner (gamma (rho t)) (P (rho t)) (P (rho t)) = g.inner (gamma L) vL vL
    rw [show rho t = t from hrho_id t (hcore ht)]
    exact hPnorm t ht
  let scalar : ℝ → ℝ := fun t ↦ rho t / L
  let W : ∀ t, TangentSpace I (Gamma t) := fun t ↦ scalar t • V t
  have hscalar : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ scalar := by
    exact hrhoM.div_const L
  have hWtotalInf : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (Gamma t) (W t) :
          TangentBundle I M)) := by
    exact hscalar.smul_bundle htotal
  have hWtotal : ContMDiff 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
      (fun t ↦ (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (Gamma t) (W t) :
          TangentBundle I M)) :=
    hWtotalInf.of_le
      (WithTop.coe_le_coe.mpr (le_top : (8 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have hWradial : ∀ t ∈ Set.Icc (0 : ℝ) L, W t = (t / L) • V t := by
    intro t ht
    change (rho t / L) • V t = (t / L) • V t
    rw [hrho_id t (hcore ht)]
  have hWcov : ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g Gamma W t = (1 / L) • V t := by
    intro t ht
    have hscalarDeriv : HasDerivAt scalar (1 / L) t := by
      change HasDerivAt (fun s : ℝ ↦ rho s / L) (1 / L) t
      convert (hrho_deriv t (hcore ht)).div_const L using 1
    have hcov := Connection.ParallelTransport.Derivative.covDerivAlong_smulFun (I := I) g Gamma scalar V t
      hscalarDeriv.differentiableAt (hVdiff t ht)
    rw [hscalarDeriv.deriv, hVpar t ht, smul_zero, add_zero] at hcov
    simpa only [W] using hcov
  let carrierMap : ℝ → TangentBundle I M := fun s ↦
    (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
      (gamma s) ((s / L) • P s) : TangentBundle I M)
  let carrier : Set (TangentBundle I M) :=
    carrierMap '' Set.Icc (-delta / 2) (L + delta / 2)
  have hcarrierSub :
      Set.Icc (-delta / 2) (L + delta / 2) ⊆
        Set.Ioo (-delta) (L + delta) := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2, hdelta]
  have hcarrierSmooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ carrierMap
      (Set.Icc (-delta / 2) (L + delta / 2)) := by
    have hcoeff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun s : ℝ ↦ s / L) :=
      contMDiff_id.div_const L
    intro s hs
    have hPat := (hPsmooth s (hcarrierSub hs)).contMDiffAt
      (isOpen_Ioo.mem_nhds (hcarrierSub hs))
    exact ContMDiffAt.smul_tangentBundleAlong (I := I)
      hcoeff.contMDiffAt hPat |>.contMDiffWithinAt
  have hcarrierCompact : IsCompact carrier :=
    isCompact_Icc.image_of_continuousOn hcarrierSmooth.continuousOn
  have hWmem : ∀ t : ℝ,
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (Gamma t) (W t) : TangentBundle I M) ∈ carrier := by
    intro t
    refine ⟨rho t, ?_, ?_⟩
    · have ht := hrho_range t
      constructor <;> linarith [ht.1, ht.2]
    rfl
  exact ⟨Gamma, V, htotal, hGamma, hGammaGerm, hterminal, hVdiff, hVpar, hVnorm,
    W, hWtotal, hWradial, hWcov, carrier, hcarrierCompact, hWmem⟩




end DifferentialGeometry.Geometry.Comparison.Variation

end

end
section

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison.Variation

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Geodesic.Equation
open scoped ContDiff Manifold _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_smooth_tail_variation_with_geodesic_endpoint
    (g : SmoothRiemannianMetric I M) (gamma beta : ℝ → M) {c b : ℝ}
    (hcb : c < b) (hgamma : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma)
    (hbeta : IsGeodesicAt (I := I) g beta 0) (hbeta0 : beta 0 = gamma b)
    :
    ∃ f : ℝ → ℝ → M,
      Coordinates.IsSmoothVariation (I := I) f ∧
      (∀ s ∈ Icc c b, f 0 =ᶠ[𝓝 s] gamma) ∧
      (∀ u, f u c = gamma c) ∧
      (fun u ↦ f u b) =ᶠ[𝓝 (0 : ℝ)] beta := by
  let L := b - c
  have hL : 0 < L := sub_pos.mpr hcb
  let delta : ℝ → M := fun s ↦ gamma (c + s)
  have hdelta : ContMDiff 𝓘(ℝ, ℝ) I ∞ delta :=
    hgamma.comp (contMDiff_const.add contMDiff_id)
  let v : E := mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)
  have hdeltaL : delta L = gamma b := by simp [delta, L]
  obtain ⟨Gamma, V, _hVtotal, hGamma, hGammaGerm, hterminalV,
      _hVdiff, _hVpar, _hVunit, W, hWtotal, hWradial, _hWcov,
      K, hKcompact, hWmem⟩ :=
    exists_smooth_parallel_field_with_terminal
      g delta hdelta L hL v
  obtain ⟨_eta, f0, _hetaSmooth, _hetaId, _hetaBound, hf0, hfcentral,
      _hfField, hfFix, hfTerminal⟩ :=
    exists_clamped_geodesic_variation_on_compactCarrier
      g Gamma (fun s ↦ (W s : E)) L univ K hWtotal hKcompact
      (fun s _ ↦ hWmem s) (mem_univ L)
  have hWL : (W L : E) = v := by
    rw [hWradial L ⟨hL.le, le_rfl⟩]
    have hVL : (V L : E) = v :=
      congrArg (fun q : TangentBundle I M ↦ q.snd) hterminalV
    simpa [hL.ne'] using hVL
  have hW0 : W 0 = 0 := by
    rw [hWradial 0 ⟨le_rfl, hL.le⟩]
    simp
  have hbeta0Gamma : beta 0 = Gamma L :=
    hbeta0.trans (hdeltaL.symm.trans (hGamma L ⟨hL.le, le_rfl⟩).symm)
  obtain ⟨B, hBproj, hBint, hB0⟩ :=
    exists_centered_lift_of_isGeodesicAt g beta (Gamma L) (W L)
      hbeta hbeta0Gamma hWL.symm
  have hterm : (fun u ↦ f0 u L) =ᶠ[𝓝 (0 : ℝ)] beta :=
    hfTerminal beta B hBproj hBint hB0
  let f : ℝ → ℝ → M := fun u s ↦ f0 u (s - c)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · exact hf0.comp (contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const))
  · intro s hs
    have hsc : s - c ∈ Icc 0 L := by
      constructor
      · linarith [hs.1]
      · dsimp [L]
        linarith [hs.2]
    have heq := (hGammaGerm (s - c) hsc).comp_tendsto
      (continuous_id.sub continuous_const).continuousAt
    filter_upwards [heq] with t ht
    change f0 0 (t - c) = gamma t
    change Gamma (t - c) = delta (t - c) at ht
    rw [hfcentral, ht]
    simp [delta]
  · intro u
    change f0 u (c - c) = gamma c
    rw [sub_self, hfFix hW0 u, hGamma 0 ⟨le_rfl, hL.le⟩]
    simp [delta]
  · exact hterm

end DifferentialGeometry.Geometry.Comparison.Variation
end
end
