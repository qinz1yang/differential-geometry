module

public import DifferentialGeometry.Topology.Morse.CriticalImageNull
public import DifferentialGeometry.Topology.Morse.RegularZeroAtlas
public import DifferentialGeometry.Topology.Morse.RelativePerturbationDifferential
public import DifferentialGeometry.Topology.Morse.RegularZeroTangent

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Morse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

omit [FiniteDimensional ℝ E] in
theorem regularPerturbationDomain_regular {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    ∀ q ∈ regularPerturbationDomain φ,
      Surjective (fderiv ℝ (perturbationDifferential f φ) q) :=
  fun q hq => surjective_fderiv_perturbationDifferential hf hφ q hq.2

@[reducible]
def reindexZeroAtlas {Z : Type*} [TopologicalSpace Z] {k l : ℕ} (h : k = l)
    (C : ChartedSpace (Fin k → ℝ) Z) : ChartedSpace (Fin l → ℝ) Z := h ▸ C

@[reducible]
def perturbationZeroChartedSpace {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    ChartedSpace (Fin n → ℝ)
      {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0} :=
  reindexZeroAtlas (perturbationZero_finrank (E := E) (n := n)) (
    regularZeroChartedSpace (isOpen_regularPerturbationDomain hφ)
      ((contDiff_perturbationDifferential hf hφ).of_le (by simp)).contDiffOn
      (fun q hq _ => regularPerturbationDomain_regular hf hφ q hq))

theorem perturbationZeroIsManifold {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    let _ := perturbationZeroChartedSpace hf hφ
    IsManifold 𝓘(ℝ, Fin n → ℝ) 1
      {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0} := by
  let C := regularZeroChartedSpace (isOpen_regularPerturbationDomain hφ)
    ((contDiff_perturbationDifferential hf hφ).of_le (by simp)).contDiffOn
    (fun q hq _ => regularPerturbationDomain_regular hf hφ q hq)
  have hh : ∀ (d : ℕ) (hd : Module.finrank ℝ ((Fin n → ℝ) × E) -
      Module.finrank ℝ (E →L[ℝ] ℝ) = d),
      let _ : ChartedSpace (Fin d → ℝ)
        {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0} := reindexZeroAtlas hd C
      IsManifold 𝓘(ℝ, Fin d → ℝ) 1
        {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0} := by
    intro d hd
    cases hd
    exact regularZeroIsManifold _ _ _
  exact hh n (perturbationZero_finrank (E := E) (n := n))

theorem contMDiff_perturbationZero_inclusion {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    let _ := perturbationZeroChartedSpace hf hφ
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, (Fin n → ℝ) × E) 1
      (Subtype.val : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
        perturbationDifferential f φ q = 0} → (Fin n → ℝ) × E) := by
  let C := regularZeroChartedSpace (isOpen_regularPerturbationDomain hφ)
    ((contDiff_perturbationDifferential hf hφ).of_le (by simp)).contDiffOn
    (fun q hq _ => regularPerturbationDomain_regular hf hφ q hq)
  have hh : ∀ (d : ℕ) (hd : Module.finrank ℝ ((Fin n → ℝ) × E) -
      Module.finrank ℝ (E →L[ℝ] ℝ) = d),
      let _ : ChartedSpace (Fin d → ℝ)
        {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧ perturbationDifferential f φ q = 0} := reindexZeroAtlas hd C
      ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, (Fin n → ℝ) × E) 1
        (Subtype.val : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
          perturbationDifferential f φ q = 0} → (Fin n → ℝ) × E) := by
    intro d hd
    cases hd
    exact contMDiff_regularZero_inclusion _ _ _
  exact hh n (perturbationZero_finrank (E := E) (n := n))

theorem contMDiff_perturbationZero_projection {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) :
    let _ := perturbationZeroChartedSpace hf hφ
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) 1
      (fun q : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
        perturbationDifferential f φ q = 0} => q.val.1) := by
  let _ := perturbationZeroChartedSpace hf hφ
  exact (ContinuousLinearMap.fst ℝ (Fin n → ℝ) E).contDiff.contMDiff.comp
    (contMDiff_perturbationZero_inclusion hf hφ)

private theorem surjective_fst_comp_iff_range
    {V P E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : V →L[ℝ] P × E) :
    Surjective ((ContinuousLinearMap.fst ℝ P E).comp L) ↔
      Surjective (fun k : L.toLinearMap.range => (k : P × E).1) := by
  constructor
  · intro h p
    obtain ⟨v, hv⟩ := h p
    refine ⟨⟨L v, ⟨v, rfl⟩⟩, ?_⟩
    exact hv
  · intro h p
    obtain ⟨k, hk⟩ := h p
    obtain ⟨v, hv⟩ := k.property
    exact ⟨v, by rw [ContinuousLinearMap.comp_apply]; exact (congrArg Prod.fst hv).trans hk⟩

private theorem surjective_fst_ker_iff_inr
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : P × E →L[ℝ] F) (hL : Surjective L) :
    Surjective (fun k : L.toLinearMap.ker => (k : P × E).1) ↔
      Surjective (L.comp (ContinuousLinearMap.inr ℝ P E)) := by
  constructor
  · intro h b
    obtain ⟨w, hw⟩ := hL b
    obtain ⟨k, hk⟩ := h w.1
    refine ⟨w.2 - (k : P × E).2, ?_⟩
    have hk0 : L (k : P × E) = 0 := k.property
    have hwk : w - (k : P × E) = (0, w.2 - (k : P × E).2) := by
      ext <;> simp [hk]
    change L (0, w.2 - (k : P × E).2) = b
    rw [← hwk, map_sub, hw, hk0, sub_zero]
  · intro h p
    obtain ⟨e, he⟩ := h (-L (p, 0))
    refine ⟨⟨(p, e), ?_⟩, rfl⟩
    change L (p, e) = 0
    have he' : L (0, e) = -L (p, 0) := by
      simpa [ContinuousLinearMap.comp_apply] using he
    rw [show (p, e) = (p, 0) + (0, e) from by ext <;> simp, map_add, he', add_neg_cancel]

theorem ae_regularValue_of_regular_on_open
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace P] [BorelSpace P]
    (μ : MeasureTheory.Measure P) [MeasureTheory.Measure.IsAddHaarMeasure μ]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {S : Set (P × E)} (hS : IsOpen S)
    {D : P × E → F} (hD : ContDiff ℝ ∞ D)
    (hreg : ∀ q ∈ S, D q = 0 → Surjective (fderiv ℝ D q)) :
    ∀ᵐ p ∂μ, ∀ x, (p, x) ∈ S → D (p, x) = 0 →
      Surjective (fderiv ℝ (fun y => D (p, y)) x) := by
  let d := Module.finrank ℝ (P × E) - Module.finrank ℝ F
  let Z := {q : P × E // q ∈ S ∧ D q = 0}
  let hD1 : ContDiffOn ℝ 1 D S := (hD.contDiffOn.mono (Set.subset_univ S)).of_le (by simp)
  have hregOn : ∀ x ∈ S, D x = 0 → Surjective (fderiv ℝ D x) :=
    fun x hx hx0 => hreg x hx hx0
  let : ChartedSpace (Fin d → ℝ) Z :=
    regularZeroChartedSpace (A := P × E) (B := F) hS hD1 hregOn
  let : IsManifold 𝓘(ℝ, Fin d → ℝ) 1 Z :=
    regularZeroIsManifold (A := P × E) (B := F) hS hD1 hregOn
  have hdimP : Module.finrank ℝ P = Module.finrank ℝ (Fin d → ℝ) := by
    rw [Module.finrank_fin_fun]
    dsimp only [d]
    rw [Module.finrank_prod, hdim, Nat.add_sub_cancel]
  let e : P ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq hdimP
  let : MeasureTheory.Measure.IsAddHaarMeasure (μ.map e) :=
    MeasureTheory.Measure.MapLinearEquiv.isAddHaarMeasure (μ := μ) e.toLinearEquiv
  have hincl : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, P × E) 1
      (Subtype.val : Z → P × E) :=
    contMDiff_regularZero_inclusion (A := P × E) (B := F) hS hD1 hregOn
  have hinclMD : MDifferentiable 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, P × E)
      (Subtype.val : Z → P × E) :=
    hincl.mdifferentiable one_ne_zero
  have hfstMD : MDifferentiable 𝓘(ℝ, P × E) 𝓘(ℝ, P) (Prod.fst : P × E → P) :=
    (ContinuousLinearMap.fst ℝ P E).mdifferentiable
  have hprojMD : MDifferentiable 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, P) (fun q : Z => q.val.1) :=
    hfstMD.comp hinclMD
  have heMD : MDifferentiable 𝓘(ℝ, P) 𝓘(ℝ, Fin d → ℝ) (e : P → Fin d → ℝ) :=
    (e.toContinuousLinearMap.contDiff.contMDiff (n := 1)).mdifferentiable one_ne_zero
  have hf : MDifferentiable 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
      (fun q : Z => e q.val.1) :=
    heMD.comp hprojMD
  have hae := ae_regular_values (E := Fin d → ℝ) (M := Z)
    (I := 𝓘(ℝ, Fin d → ℝ)) (μ := μ.map e) (f := fun q : Z => e q.val.1) hf
  have hae' := MeasureTheory.ae_of_ae_map e.continuous.measurable.aemeasurable hae
  filter_upwards [hae'] with p hp x hxS hx
  let q : Z := ⟨(p, x), ⟨hxS, hx⟩⟩
  have hq : e q.val.1 = e p := rfl
  have hsurjE : Surjective (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
      (fun q : Z => e q.val.1) q) := hp q hq
  have hmf : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
      (fun q : Z => e q.val.1) q =
      e.toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, P) (fun q : Z => q.val.1) q) :=
    ((e.toContinuousLinearMap.hasMFDerivAt).comp q
      hprojMD.mdifferentiableAt.hasMFDerivAt).mfderiv
  have hsurjπ : Surjective (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, P)
      (fun q : Z => q.val.1) q) := by
    rw [hmf] at hsurjE
    intro y
    obtain ⟨z, hz⟩ := hsurjE (e y)
    exact ⟨z, e.injective hz⟩
  let Lι : (Fin d → ℝ) →L[ℝ] P × E :=
    mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, P × E) (Subtype.val : Z → P × E) q
  have hfstEq : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, P)
      (fun q : Z => q.val.1) q =
      (ContinuousLinearMap.fst ℝ P E).comp Lι :=
    ((ContinuousLinearMap.fst ℝ P E).hasMFDerivAt.comp q
      (hincl.mdifferentiableAt one_ne_zero).hasMFDerivAt).mfderiv
  have hrange := range_mfderiv_regularZero_inclusion (A := P × E) (B := F)
    (S := S) (g := D) hS hD1 hregOn q
  have hker : Surjective (fun k : (fderiv ℝ D q.val).toLinearMap.ker =>
      (k : P × E).1) := by
    have h1 : Surjective (fun k : Lι.toLinearMap.range => (k : P × E).1) := by
      rw [hfstEq] at hsurjπ
      exact (surjective_fst_comp_iff_range Lι).mp hsurjπ
    have hrange : Lι.toLinearMap.range = (fderiv ℝ D q.val).ker := by
      simpa [Lι] using range_mfderiv_regularZero_inclusion (A := P × E) (B := F)
        (S := S) (g := D) hS hD1 hregOn q
    rwa [hrange] at h1
  have hΛ : Surjective (fderiv ℝ D q.val) := hreg q.val q.property.1 hx
  have hinr : Surjective ((fderiv ℝ D q.val).comp (ContinuousLinearMap.inr ℝ P E)) :=
    (surjective_fst_ker_iff_inr (fderiv ℝ D q.val) hΛ).mp hker
  have hslice : fderiv ℝ (fun y => D (p, y)) x =
      (fderiv ℝ D q.val).comp (ContinuousLinearMap.inr ℝ P E) := by
    have hDAt : DifferentiableAt ℝ D q.val := hD.differentiable (by simp) q.val
    have hcomp := (hDAt.hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p x)).fderiv
    change fderiv ℝ (D ∘ (fun y => (p, y))) x = _
    exact hcomp
  rwa [hslice]

theorem ae_regularValue_of_regular_parametricMap
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace P] [BorelSpace P]
    (μ : MeasureTheory.Measure P) [MeasureTheory.Measure.IsAddHaarMeasure μ]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {D : P × E → F} (hD : ContDiff ℝ ∞ D)
    (hreg : ∀ q, D q = 0 → Surjective (fderiv ℝ D q)) :
    ∀ᵐ p ∂μ, ∀ x, D (p, x) = 0 →
      Surjective (fderiv ℝ (fun y => D (p, y)) x) := by
  filter_upwards [ae_regularValue_of_regular_on_open (S := Set.univ) (μ := μ)
    (hdim := hdim) isOpen_univ hD (fun q _ hq => hreg q hq)] with p hp x hx
  exact hp x (Set.mem_univ _) hx

private theorem range_mfderiv_perturbationZero_inclusion_local
    {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (q : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
      perturbationDifferential f φ q = 0}) :
    let _ := perturbationZeroChartedSpace hf hφ
    LinearMap.range (show (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) × E) from
      mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, (Fin n → ℝ) × E)
        (Subtype.val : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
          perturbationDifferential f φ q = 0} → (Fin n → ℝ) × E) q).toLinearMap =
      (fderiv ℝ (perturbationDifferential f φ) q.val).ker := by
  let hr := fun q (hq : q ∈ regularPerturbationDomain φ) (_ : perturbationDifferential f φ q = 0) =>
    surjective_fderiv_perturbationDifferential hf hφ q hq.2
  let C := regularZeroChartedSpace (isOpen_regularPerturbationDomain hφ)
    ((contDiff_perturbationDifferential hf hφ).of_le (by simp)).contDiffOn hr
  have hh : ∀ (d : ℕ) (hd : Module.finrank ℝ ((Fin n → ℝ) × E) -
      Module.finrank ℝ (E →L[ℝ] ℝ) = d),
      let _ : ChartedSpace (Fin d → ℝ)
        {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
          perturbationDifferential f φ q = 0} := hd ▸ C
      LinearMap.range (show (Fin d → ℝ) →L[ℝ] ((Fin n → ℝ) × E) from
        mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, (Fin n → ℝ) × E)
          (Subtype.val : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
            perturbationDifferential f φ q = 0} → (Fin n → ℝ) × E) q).toLinearMap =
        (fderiv ℝ (perturbationDifferential f φ) q.val).ker := by
    intro d hd
    cases hd
    exact range_mfderiv_regularZero_inclusion _ _ _ q
  exact hh n (perturbationZero_finrank (E := E) (n := n))

private theorem surjective_mfderiv_perturbationZero_projection_iff
    {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (q : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
      perturbationDifferential f φ q = 0}) :
    let _ := perturbationZeroChartedSpace hf hφ
    Surjective (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
      (fun y : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
        perturbationDifferential f φ q = 0} => y.val.1) q) ↔
      Surjective (fderiv ℝ (fun y => perturbationDifferential f φ (q.val.1, y)) q.val.2) := by
  let _ := perturbationZeroChartedSpace hf hφ
  let P := Fin n → ℝ
  let Z := {q : P × E // q ∈ regularPerturbationDomain φ ∧
    perturbationDifferential f φ q = 0}
  let L : P →L[ℝ] (P × E) :=
    mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P × E) (Subtype.val : Z → P × E) q
  let Dq := fderiv ℝ (perturbationDifferential f φ) q.val
  have hL : L.toLinearMap.range = Dq.ker := by
    simpa only [L, Dq, P, Z] using
      range_mfderiv_perturbationZero_inclusion_local hf hφ q
  have hproj : mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) (fun y : Z => y.val.1) q =
      (ContinuousLinearMap.fst ℝ P E).comp L :=
    ((ContinuousLinearMap.fst ℝ P E).hasMFDerivAt.comp q
      ((contMDiff_perturbationZero_inclusion hf hφ).mdifferentiableAt one_ne_zero).hasMFDerivAt).mfderiv
  have hDAt : DifferentiableAt ℝ (perturbationDifferential f φ) q.val :=
    (contDiff_perturbationDifferential hf hφ).differentiable (by simp) q.val
  have hslice : fderiv ℝ (fun y => perturbationDifferential f φ (q.val.1, y)) q.val.2 =
      Dq.comp (ContinuousLinearMap.inr ℝ P E) := by
    have hcomp := (hDAt.hasFDerivAt.comp q.val.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.val.1 q.val.2)).fderiv
    change fderiv ℝ ((perturbationDifferential f φ) ∘ fun y => (q.val.1, y)) q.val.2 = _
    exact hcomp
  have hDsurj : Surjective Dq :=
    surjective_fderiv_perturbationDifferential hf hφ q.val q.property.1.2
  have hiff1 : Surjective (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) (fun y : Z => y.val.1) q) ↔
      Surjective ((ContinuousLinearMap.fst ℝ P E).comp L) := by
    rw [hproj]
    rfl
  have hiff2 : Surjective ((ContinuousLinearMap.fst ℝ P E).comp L) ↔
      Surjective (Dq.comp (ContinuousLinearMap.inr ℝ P E)) := by
    rw [surjective_fst_comp_iff_range L, hL]
    exact surjective_fst_ker_iff_inr Dq hDsurj
  have hiff3 : Surjective (Dq.comp (ContinuousLinearMap.inr ℝ P E)) ↔
      Surjective (fderiv ℝ (fun y => perturbationDifferential f φ (q.val.1, y)) q.val.2) := by
    rw [hslice]
  exact hiff1.trans (hiff2.trans hiff3)

theorem ae_regular_perturbationZero_projection {f : E → ℝ} {φ : Fin n → E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    [MeasurableSpace (Fin n → ℝ)] [BorelSpace (Fin n → ℝ)]
    (μ : MeasureTheory.Measure (Fin n → ℝ)) [MeasureTheory.Measure.IsAddHaarMeasure μ] :
    let _ := perturbationZeroChartedSpace hf hφ
    ∀ᵐ p ∂μ, ∀ q : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
        perturbationDifferential f φ q = 0}, q.val.1 = p →
      Surjective (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
        (fun y : {q : (Fin n → ℝ) × E // q ∈ regularPerturbationDomain φ ∧
          perturbationDifferential f φ q = 0} => y.val.1) q) := by
  let _ := perturbationZeroChartedSpace hf hφ
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq).symm
  have hreg : ∀ q ∈ regularPerturbationDomain φ,
      perturbationDifferential f φ q = 0 →
      Surjective (fderiv ℝ (perturbationDifferential f φ) q) :=
    fun q hq _ => surjective_fderiv_perturbationDifferential hf hφ q hq.2
  filter_upwards [ae_regularValue_of_regular_on_open
    (S := regularPerturbationDomain φ) (μ := μ) (hdim := hdim)
    (isOpen_regularPerturbationDomain hφ) (contDiff_perturbationDifferential hf hφ) hreg]
    with p hp q hq
  refine (surjective_mfderiv_perturbationZero_projection_iff hf hφ q).mpr ?_
  subst p
  exact hp q.val.2 q.property.1 q.property.2

end DifferentialGeometry.Morse
