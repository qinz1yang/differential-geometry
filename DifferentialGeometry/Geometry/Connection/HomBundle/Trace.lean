import DifferentialGeometry.Geometry.Connection.HomBundle.Basic
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.LinearAlgebra.Trace
import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Basic

noncomputable section

open Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]


omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle ∞ F V I] in
private theorem cov_finset_sum
    (cov : CovariantDerivative I F V) {ι : Type*} (t : Finset ι)
    (σ : ι → (x : M) → V x) {x : M} (v : TangentSpace I x)
    (hσ : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, σ i y⟩ : TotalSpace F V)) x) :
    cov (t.sum σ) x v = t.sum (fun i => cov (σ i) x v) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp [cov.isCovariantDerivativeOnUniv.zero]
  | insert i t hit ih =>
      have hσi : MDiffAt (T% (σ i)) x := hσ i
      have hsum : MDiffAt (T% (t.sum σ)) x := by
        have hsum_raw := MDifferentiableAt.sum_section (s := t) (t := σ)
          (fun j _ => hσ j)
        simpa using hsum_raw
      calc
        cov ((insert i t).sum σ) x v = cov (σ i + t.sum σ) x v := by
          simp [Finset.sum_insert, hit]
        _ = (cov (σ i) x + cov (t.sum σ) x) v := by
          rw [cov.isCovariantDerivativeOnUniv.add hσi hsum]
        _ = cov (σ i) x v + cov (t.sum σ) x v := by simp
        _ = (insert i t).sum (fun j => cov (σ j) x v) := by
          rw [ih]
          simp [Finset.sum_insert, hit]

omit [IsManifold I ∞ M] [T2Space M] in
private theorem cov_localFrame_coeff_eq_along
    {ι : Type*} [Fintype ι]
    (cov : CovariantDerivative I F V)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι ℝ F)
    {σ : (x : M) → V x} {x : M}
    (hx : x ∈ e.baseSet)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) x)
    (v : TangentSpace I x) (k : ι) :
    e.localFrameCoeff I b k x ((cov σ x) v) =
      mvfderiv I (fun y => e.localFrameCoeff I b k y (σ y)) x v +
        ∑ j, e.localFrameCoeff I b j x (σ x) *
          e.localFrameCoeff I b k x ((cov (e.localFrame b j) x) v) := by
  classical
  let frame : ι → (x : M) → V x := fun j => e.localFrame b j
  let coeff : ι → M → ℝ := fun j y => e.localFrameCoeff I b j y (σ y)
  let term : ι → (x : M) → V x := fun j => coeff j • frame j
  have hframe_diff (j : ι) : MDiffAt (T% (fun y => frame j y)) x := by
    simpa [frame] using
      (contMDiffAt_localFrame_of_mem (I := I) (n := ∞) (b := b) (e := e) j hx).mdifferentiableAt
        (by simp)
  have hcoeff_diff (j : ι) : MDifferentiableAt I 𝓘(ℝ, ℝ) (coeff j) x := by
    simpa [coeff] using
      mdifferentiableAt_localFrameCoeff (I := I) (b := b) (e := e) hx hσ j
  have hterm_diff (j : ι) : MDiffAt (T% (fun y => term j y)) x := by
    simpa [term, frame] using (hcoeff_diff j).smul_section (hframe_diff j)
  have hsum_diff : MDiffAt (T% ((Finset.univ : Finset ι).sum term)) x := by
    simpa using
      MDifferentiableAt.sum_section
        (s := (Finset.univ : Finset ι)) (t := term) (fun j _ => hterm_diff j)
  have hσ_ev :
      ∀ᶠ y in 𝓝 x, σ y = (Finset.univ.sum term) y := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    simpa [term, coeff, frame] using
      e.eq_sum_localFrameCoeff_smul (I := I) (b := b) (s := σ) hy
  have hcov_congr :
      cov σ x = cov ((Finset.univ : Finset ι).sum term) x :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ hsum_diff
      (by simp) hσ_ev
  have hcov_sum (w : TangentSpace I x) :
      (cov σ x) w =
        ∑ j : ι,
          (mvfderiv (I := I) (coeff j) x w • frame j x +
            coeff j x • (cov (frame j) x) w) := by
    calc
      (cov σ x) w
          = (cov ((Finset.univ : Finset ι).sum term) x) w := by
            rw [hcov_congr]
      _ = ∑ j : ι, (cov (term j) x) w := by
            rw [cov_finset_sum cov (Finset.univ : Finset ι) term w
              (fun j => by simpa using hterm_diff j)]
      _ = ∑ j : ι,
          (mvfderiv (I := I) (coeff j) x w • frame j x +
            coeff j x • (cov (frame j) x) w) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hleib := congr($(cov.isCovariantDerivativeOnUniv.leibniz
              (σ := frame j) (g := coeff j) (x := x)
              (hframe_diff j) (hcoeff_diff j)) w)
            simpa [term, coeff, frame, add_comm] using hleib
  have hcoeff_frame (j l : ι) :
      e.localFrameCoeff I b l x (frame j x) = (if j = l then 1 else 0) := by
    rw [e.localFrameCoeff_apply_of_mem_baseSet b hx]
    change ((e.basisAt b hx).repr (e.localFrame b j x)) l = (if j = l then 1 else 0)
    rw [e.localFrame_apply_of_mem_baseSet (b := b) hx]
    rw [(e.basisAt b hx).repr_self]
    simp [Finsupp.single_apply]
  have hbase (w : TangentSpace I x) :
      e.localFrameCoeff I b k x ((cov σ x) w) =
        mvfderiv (I := I) (coeff k) x w +
          ∑ j : ι, coeff j x •
            e.localFrameCoeff I b k x ((cov (frame j) x) w) := by
    rw [hcov_sum w]
    simp only [map_sum, map_add, map_smul, hcoeff_frame]
    rw [Finset.sum_add_distrib]
    have hfirst :
        (∑ j : ι, mvfderiv (I := I) (coeff j) x w •
          (if j = k then 1 else 0)) =
          mvfderiv (I := I) (coeff k) x w := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    rw [hfirst]
  let f : M → ℝ := fun y => e.localFrameCoeff I b k y (σ y)
  let lhs : TangentSpace I x →ₗ[ℝ] ℝ :=
    (e.localFrameCoeff I b k x).comp (cov σ x).toLinearMap
  let rhs : TangentSpace I x →ₗ[ℝ] ℝ :=
    (mvfderiv (I := I) f x).toLinearMap +
      ∑ j : ι,
        coeff j x •
          ((e.localFrameCoeff I b k x).comp (cov (frame j) x).toLinearMap)
  have hlin : lhs = rhs := by
    let bt := Module.finBasis ℝ (TangentSpace I x)
    apply bt.ext
    intro i
    have hbase' := hbase (bt i)
    simpa [lhs, rhs, f, coeff, frame, Finset.sum_apply, smul_eq_mul] using hbase'
  have happly := congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ => L v) hlin
  simpa [lhs, rhs, f, coeff, frame, Finset.sum_apply] using happly

private theorem localFrameCoeff_apply_of_mem_baseSet'
    {ι : Type*}
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι ℝ F)
    {x : M} (hx : x ∈ e.baseSet) (w : V x) (i : ι) :
    e.localFrameCoeff I b i x w = (e.basisAt b hx).repr w i := by
  obtain ⟨s, hs⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := F) (V := V) (n := (⊤ : ℕ∞)) x w
  rw [← hs]
  exact e.localFrameCoeff_apply_of_mem_baseSet b hx s i

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem mvfderiv_congr_eventually_real
    {f g : M → ℝ} {x : M} (v : TangentSpace I x)
    (h : f =ᶠ[𝓝 x] g) :
    mvfderiv (I := I) f x v = mvfderiv (I := I) g x v := by
  have hmf := Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)) h
  have hx : f x = g x := h.eq_of_nhds
  unfold mvfderiv
  rw [hmf, hx]
  rfl

theorem mvfderiv_trace_eq_trace_covariantDerivative
    (cov : CovariantDerivative I F V)
    {A : ∀ y, V y →L[ℝ] V y} {x : M}
    (hA : MDifferentiableAt I (I.prod (modelWithCornersSelf ℝ (F →L[ℝ] F)))
      (fun y => (⟨y, A y⟩ : TotalSpace (F →L[ℝ] F)
        (fun y => V y →L[ℝ] V y))) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y => LinearMap.trace ℝ (V y) (A y).toLinearMap) x v =
      LinearMap.trace ℝ (V x)
        ((DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
          I M F V F V cov cov A x v).toLinearMap) := by
  classical
  let e : Trivialization F (TotalSpace.proj : TotalSpace F V → M) :=
    trivializationAt F V x
  let b : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F := Module.finBasis ℝ F
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  let frame : Fin (Module.finrank ℝ F) → (y : M) → V y := fun i => e.localFrame b i
  let c : Fin (Module.finrank ℝ F) → Fin (Module.finrank ℝ F) → M → ℝ :=
    fun i j y => e.localFrameCoeff I b i y (A y (frame j y))
  let gamma : Fin (Module.finrank ℝ F) → Fin (Module.finrank ℝ F) → ℝ :=
    fun i j => e.localFrameCoeff I b i x ((cov (frame j) x) v)
  have hframe_diff (i : Fin (Module.finrank ℝ F)) :
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% (fun y => frame i y)) x := by
    simpa [frame] using
      (contMDiffAt_localFrame_of_mem (I := I) (n := ∞) (b := b) (e := e) i hx).mdifferentiableAt
        (by simp)
  have hAframe (i : Fin (Module.finrank ℝ F)) :
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y => (⟨y, A y (frame i y)⟩ : TotalSpace F V)) x :=
    hA.clm_bundle_apply (hframe_diff i)
  have hc (i j : Fin (Module.finrank ℝ F)) :
      MDifferentiableAt I 𝓘(ℝ, ℝ) (c i j) x := by
    simpa [c, frame] using
      mdifferentiableAt_localFrameCoeff (I := I) (b := b) (e := e) hx (hAframe j) i
  have htrace_A :
      (fun y => LinearMap.trace ℝ (V y) (A y).toLinearMap) =ᶠ[𝓝 x]
        (fun y => ∑ i, c i i y) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    rw [LinearMap.trace_eq_matrix_trace ℝ (e.basisAt b hy)]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hframe : frame i y = (e.basisAt b hy) i := by
      simp [frame, e.localFrame_apply_of_mem_baseSet (b := b) hy]
    rw [show c i i y = e.localFrameCoeff I b i y (A y (frame i y)) from rfl]
    rw [localFrameCoeff_apply_of_mem_baseSet' (I := I) (e := e) (b := b) hy
      (A y (frame i y)) i, hframe]
    rfl
  have htrace_hom :
      LinearMap.trace ℝ (V x)
        ((DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
          I M F V F V cov cov A x v).toLinearMap) =
        ∑ i, e.localFrameCoeff I b i x
          ((DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V cov cov A x v) (frame i x)) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (e.basisAt b hx)]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hframe : frame i x = (e.basisAt b hx) i := by
      simp [frame, e.localFrame_apply_of_mem_baseSet (b := b) hx]
    have hcoeff := localFrameCoeff_apply_of_mem_baseSet' (I := I) (e := e) (b := b) hx
      ((DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
        I M F V F V cov cov A x v) (frame i x)) i
    rw [hframe] at hcoeff
    rw [hframe]
    exact hcoeff.symm
  have hderiv :
      mvfderiv I (fun y => LinearMap.trace ℝ (V y) (A y).toLinearMap) x v =
        ∑ i, mvfderiv (I := I) (c i i) x v := by
    rw [mvfderiv_congr_eventually_real (I := I) v htrace_A]
    simpa using
      mvfderiv_finset_sum_apply_at (I := I) (t := Finset.univ)
        (f := fun i y => c i i y) (x := x) v (fun i _ => hc i i)
  obtain ⟨Vsec, hVsec⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  let Vext : (y : M) → TangentSpace I y := Vsec
  have hVext : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% Vext) x := by
    simpa [Vext] using Vsec.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hVextx : Vext x = v := by
    simpa [Vext] using hVsec
  have hhom (i : Fin (Module.finrank ℝ F)) :
      (DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
        I M F V F V cov cov A x v) (frame i x) =
        cov (fun y : M => A y (frame i y)) x v - A x (cov (frame i) x v) := by
    have h :=
      DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen_apply_of_mdifferentiableAt
        (I := I) (M := M) (E_U := F) (U := V) (F := F) (V := V)
        (cov_U := cov) (cov_V := cov) (τ := A)
        (V_field := Vext) (Y := frame i) (x := x) hA hVext (hframe_diff i)
    simpa [hVextx] using h
  have hdecomp (w : V x) :
      w = ∑ j : Fin (Module.finrank ℝ F),
        e.localFrameCoeff I b j x w • frame j x := by
    conv_lhs => rw [← (e.basisAt b hx).sum_repr w]
    apply Finset.sum_congr rfl
    intro j _
    rw [localFrameCoeff_apply_of_mem_baseSet' (I := I) (e := e) (b := b) hx w j]
    rw [show frame j x = (e.basisAt b hx) j by
      simp [frame, e.localFrame_apply_of_mem_baseSet (b := b) hx]]
  have hexp (i : Fin (Module.finrank ℝ F)) :
      cov (frame i) x v =
        ∑ j : Fin (Module.finrank ℝ F), gamma j i • frame j x := by
    conv_lhs => rw [hdecomp (cov (frame i) x v)]
  have hsecond (i : Fin (Module.finrank ℝ F)) :
      e.localFrameCoeff I b i x (A x (cov (frame i) x v)) =
        ∑ j : Fin (Module.finrank ℝ F), gamma j i * c i j x := by
    rw [hexp i]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_eq_mul]
  let S : Fin (Module.finrank ℝ F) → ℝ :=
    fun i => ∑ j, c j i x * gamma i j
  let T : Fin (Module.finrank ℝ F) → ℝ :=
    fun i => ∑ j, gamma j i * c i j x
  have hdiag (i : Fin (Module.finrank ℝ F)) :
      e.localFrameCoeff I b i x
        ((DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
          I M F V F V cov cov A x v) (frame i x)) =
        mvfderiv (I := I) (c i i) x v + S i - T i := by
    rw [hhom i, map_sub]
    rw [show e.localFrameCoeff I b i x
        (cov (fun y : M => A y (frame i y)) x v) =
        mvfderiv (I := I) (c i i) x v +
          ∑ j : Fin (Module.finrank ℝ F), c j i x * gamma i j from by
      simpa [c, gamma, frame] using
        cov_localFrame_coeff_eq_along (I := I) (F := F) (V := V)
          cov e b (σ := fun y : M => A y (frame i y)) hx (hAframe i) v i]
    rw [hsecond i]
  have hST : (∑ i, S i) = ∑ i, T i := by
    simp only [S, T]
    calc
      (∑ i, ∑ j, c j i x * gamma i j)
          = ∑ j, ∑ i, c j i x * gamma i j := Finset.sum_comm
      _ = ∑ j, ∑ i, gamma i j * c j i x := by
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = ∑ i, ∑ j, gamma j i * c i j x := by
            rw [Finset.sum_comm]
  rw [hderiv, htrace_hom]
  have hsum :
      (∑ i, (mvfderiv (I := I) (c i i) x v + S i - T i)) =
        ∑ i, mvfderiv (I := I) (c i i) x v := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hST]
    abel
  rw [show (∑ i, e.localFrameCoeff I b i x
        ((DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
          I M F V F V cov cov A x v) (frame i x))) =
      ∑ i, (mvfderiv (I := I) (c i i) x v + S i - T i) by
    apply Finset.sum_congr rfl
    intro i _
    exact hdiag i]
  exact hsum.symm

end DifferentialGeometry.Geometry.Connection
