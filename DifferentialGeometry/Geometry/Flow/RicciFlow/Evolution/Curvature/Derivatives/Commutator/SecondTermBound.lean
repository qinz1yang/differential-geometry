module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Raising
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Orthonormal
public import DifferentialGeometry.Geometry.Curvature.Contractions.CurvatureAction

@[expose] public section

open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section OrthoBasisFrame

omit [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem exists_orthoBasisFrameAt
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x₀ : M) :
    ∃ (n : ℕ) (frame : Fin n → (x : M) → TangentSpace I x)
      (basis : Module.Basis (Fin n) Real (TangentSpace I x₀)),
      (∀ i : Fin n, frame i x₀ = basis i) ∧
      (∀ i j : Fin n,
        (S.family.metric t).inner x₀ (basis i) (basis j) =
          if i = j then (1 : Real) else 0) := by
  classical
  set g := S.family.metric t with hg_def
  let cd : InnerProductSpace.Core Real (TangentSpace I x₀) := g.toRiemannianMetric.toCore x₀
  have hc : ContinuousAt (fun v : TangentSpace I x₀ => cd.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt x₀
  have hbnd : Bornology.IsVonNBounded Real {v : TangentSpace I x₀ |
      RCLike.re (cd.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded x₀
  let nag : NormedAddCommGroup (TangentSpace I x₀) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace Real (TangentSpace I x₀) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  set n : ℕ := Module.finrank Real (TangentSpace I x₀) with hn_def
  set e : OrthonormalBasis (Fin n) Real (TangentSpace I x₀) :=
    stdOrthonormalBasis Real (TangentSpace I x₀) with he_def
  have hinner_eq : ∀ u v : TangentSpace I x₀, (inner Real u v : Real) = g.inner x₀ u v :=
    fun u v => rfl
  refine ⟨n, fun i _x => e i, e.toBasis, ?_, ?_⟩
  · intro i; rw [OrthonormalBasis.coe_toBasis]
  · intro i j
    have horth : Orthonormal Real (fun i : Fin n => e i) := e.orthonormal
    have hite := (orthonormal_iff_ite (𝕜 := Real) (E := TangentSpace I x₀)).mp horth i j
    change (g.inner x₀) (e i) (e j) = if i = j then (1 : Real) else 0
    rw [← hinner_eq (e i) (e j)]
    simpa using hite

end OrthoBasisFrame

section SolutionBound

variable {n : ℕ}

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem abs_nablaLapComm_T2_orthoBasis_le
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x₀ : M)
    (frame : Fin n → (x : M) → TangentSpace I x)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x₀))
    (hframe : ∀ i : Fin n, frame i x₀ = basis i)
    (horth : ∀ i j : Fin n,
      (S.family.metric t).inner x₀ (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b c : Fin n) (m : Fin 4 → Fin n) :
    |curvatureAction0SAt (I := I) (S.base.rm13 t) (nablaRm04Field (I := I) S t x₀)
        (frame a x₀) (frame c x₀)
        (nabla3InnerSlotsF (I := I) frame x₀ b m)| ≤
      (5 : Real) * (Fintype.card (Fin n) : Real) *
        (Real.sqrt (compNormSq4 (fun i j k l : Fin n =>
            S.base.rm04 t x₀ (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))) *
          Real.sqrt (compNormSqMulti (fun idx : Fin 5 → Fin n =>
            nablaRm04Field (I := I) S t x₀ (fun p => basis (idx p))))) := by
  classical
  set sidx : Fin 5 → Fin n := Fin.cons b m with hsidx
  have hslots :
      nabla3InnerSlotsF (I := I) frame x₀ b m =
        (fun p => basis (sidx p)) := by
    funext p
    refine Fin.cases ?_ ?_ p
    · simp [nabla3InnerSlotsF, hframe b, hsidx]
    · intro q
      simp [nabla3InnerSlotsF, frameTuple, hframe (m q), hsidx]
  rw [hframe a, hframe c, hslots]
  have hmain :=
    abs_curvatureAction0SAt_le (I := I) (S.family.metric t)
      (S.base.rm13 t) (S.base.rm04 t x₀)
      (solution_rm04LowersRm13At (I := I) S t x₀)
      basis horth (nablaRm04Field (I := I) S t x₀) a c sidx
  simpa [DifferentialGeometry.RicciFlow.compNormSq4,
    DifferentialGeometry.Geometry.Curvature.compNormSq4] using hmain

theorem sum_pi_fin_succ {Idx : Type*} [Fintype Idx] {k : ℕ}
    (f : (Fin (k + 1) → Idx) → Real) :
    (∑ idx : Fin (k + 1) → Idx, f idx) =
      ∑ a : Idx, ∑ rest : Fin k → Idx, f (Fin.cons a rest) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Idx)).sum_comp f]
  rw [Fintype.sum_prod_type]
  rfl

theorem compNormSqMulti_eq_compNormSq5
    {Idx : Type*} [Fintype Idx] (A : (Fin 5 → Idx) → Real) :
    compNormSqMulti A =
      compNormSq5 (fun m a b c d : Idx => A ![m, a, b, c, d]) := by
  classical
  unfold compNormSqMulti compNormSq5
  rw [sum_pi_fin_succ (fun idx => (A idx) ^ 2)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [sum_pi_fin_succ (fun idx => (A (Fin.cons m idx)) ^ 2)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_pi_fin_succ (fun idx => (A (Fin.cons m (Fin.cons a idx))) ^ 2)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_pi_fin_succ (fun idx => (A (Fin.cons m (Fin.cons a (Fin.cons b idx)))) ^ 2)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_pi_fin_succ (fun idx => (A (Fin.cons m (Fin.cons a (Fin.cons b (Fin.cons c idx))))) ^ 2)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single (default : Fin 0 → Idx)]
  · have htuple :
        (Fin.cons m (Fin.cons a (Fin.cons b (Fin.cons c
          (Fin.cons d (default : Fin 0 → Idx))))) : Fin 5 → Idx) =
          ![m, a, b, c, d] := by
      funext p
      fin_cases p <;> rfl
    rw [htuple]
  · intro y _ hy
    exact absurd (Subsingleton.elim y default) hy
  · intro h; exact absurd (Finset.mem_univ _) h

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem abs_nablaLapComm_T2_orthoFrame_le
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x₀ : M) :
    ∃ (n : ℕ) (frame : Fin n → (x : M) → TangentSpace I x),
      (∀ i j : Fin n,
        (S.family.metric t).inner x₀ (frame i x₀) (frame j x₀) =
          if i = j then (1 : Real) else 0) ∧
      InverseMetricOrthonormalAt (M := M) (Idx := Fin n)
        (deltaInvMetric (M := M)) t x₀ ∧
      ∀ (a b c : Fin n) (m : Fin 4 → Fin n),
        |curvatureAction0SAt (I := I) (S.base.rm13 t) (nablaRm04Field (I := I) S t x₀)
            (frame a x₀) (frame c x₀)
            (nabla3InnerSlotsF (I := I) frame x₀ b m)| ≤
          (5 : Real) * (Fintype.card (Fin n) : Real) *
            (Real.sqrt (rm04NormSqInFrame (I := I) (fun s => S.base.rm04 s)
                (deltaInvMetric (M := M)) frame t x₀) *
              Real.sqrt (compNormSqMulti (fun idx : Fin 5 → Fin n =>
                nablaRm04Field (I := I) S t x₀ (fun p => frame (idx p) x₀)))) := by
  classical
  obtain ⟨n, frame, basis, hframe, horth⟩ := exists_orthoBasisFrameAt (I := I) S t x₀
  refine ⟨n, frame, ?_, deltaInvMetric_orthonormal (M := M) t x₀, ?_⟩
  · intro i j; rw [hframe i, hframe j]; exact horth i j
  · intro a b c m
    have hbnd :=
      abs_nablaLapComm_T2_orthoBasis_le (I := I) S t x₀ frame basis hframe horth a b c m
    have hRm :
        compNormSq4 (fun i j k l : Fin n =>
            S.base.rm04 t x₀ (vec4 (I := I) (basis i) (basis j) (basis k) (basis l))) =
          rm04NormSqInFrame (I := I) (fun s => S.base.rm04 s)
            (deltaInvMetric (M := M)) frame t x₀ := by
      rw [rm04NormSqInFrame_eq_compNormSq4 (I := I) (fun s => S.base.rm04 s)
        (deltaInvMetric (M := M)) frame t x₀ (deltaInvMetric_orthonormal (M := M) t x₀)]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [DifferentialGeometry.Geometry.Curvature.rm04Comp]
      rw [hframe i, hframe j, hframe k, hframe l]
    have hNab :
        compNormSqMulti (fun idx : Fin 5 → Fin n =>
            nablaRm04Field (I := I) S t x₀ (fun p => basis (idx p))) =
          compNormSqMulti (fun idx : Fin 5 → Fin n =>
            nablaRm04Field (I := I) S t x₀ (fun p => frame (idx p) x₀)) := by
      have hpt : ∀ idx : Fin 5 → Fin n,
          nablaRm04Field (I := I) S t x₀ (fun p => basis (idx p)) =
            nablaRm04Field (I := I) S t x₀ (fun p => frame (idx p) x₀) := by
        intro idx
        congr 1
        funext p; rw [hframe (idx p)]
      unfold compNormSqMulti
      refine Finset.sum_congr rfl fun idx _ => ?_
      dsimp only
      rw [hpt idx]
    rw [hRm, hNab] at hbnd
    exact hbnd

end SolutionBound

end DifferentialGeometry.RicciFlow
