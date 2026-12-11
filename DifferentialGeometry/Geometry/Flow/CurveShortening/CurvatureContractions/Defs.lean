module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra

@[expose] public section

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions

inductive CurvatureTensorKind
  | ricci
  | riemann

abbrev CurvatureTensorKind.arity : CurvatureTensorKind → ℕ
  | .ricci => 2
  | .riemann => 4

inductive CurvatureContraction
  | inner (i j k : ℕ)
  | ricci (m : ℕ) (v : Fin (2 + m) → ℕ) (k : ℕ)
  | tensor (kind : CurvatureTensorKind) (m : ℕ)
      (p : Fin (kind.arity + m)) (v : Fin (kind.arity + m) → ℕ)

def CurvatureContraction.derivative : CurvatureContraction → List CurvatureContraction
  | .inner i j k => [.inner (i + 1) j k, .inner i (j + 1) k, .inner i j (k + 1)]
  | .ricci m v k =>
      .ricci (m + 1) (Fin.cons 0 v) k :: .ricci m v (k + 1) ::
        (Finset.univ.toList.map fun i => .ricci m (Function.update v i (v i + 1)) k)
  | .tensor kind m p v =>
      .tensor kind (m + 1) p.succ (Fin.cons 0 v) ::
        ((Finset.univ.erase p).toList.map fun i => .tensor kind m p (Function.update v i (v i + 1)))

def CurvatureContraction.Admissible (w n a : ℕ) : CurvatureContraction → Prop
  | .inner i j k => i + j + k ≤ w ∧ i ≤ n ∧ j ≤ n ∧ k ≤ n
  | .ricci m v k => (∑ i, v i) + k ≤ w ∧ (∀ i, v i ≤ n) ∧ k ≤ n ∧ m ≤ a
  | .tensor _ m p v => (∑ i ∈ Finset.univ.erase p, v i) ≤ w ∧
      (∀ i, i ≠ p → v i ≤ n) ∧ m ≤ a

def CurvatureContraction.derivativeExpansion (L : List (ℝ × CurvatureContraction)) :
    List (ℝ × CurvatureContraction) :=
  L.flatMap fun z => z.2.derivative.map fun A => (z.1, A)

def curvatureForcingIncrement (m : ℕ) : List (ℝ × CurvatureContraction) :=
  [(1, .inner 1 1 (m + 2)), (1, .ricci 0 ![0, 0] (m + 2)),
    (1, .tensor .riemann 0 3 ![1, 0, m + 1, 0]),
    (-1, .tensor .ricci 1 2 ![0, m + 1, 0]),
    (-1, .tensor .ricci 1 2 ![m + 1, 0, 0]),
    (1, .tensor .ricci 1 0 ![0, 0, m + 1])]

def curvatureForcingExpansion : ℕ → List (ℝ × CurvatureContraction)
  | 0 => [(2, .inner 2 1 0), (2, .inner 1 1 1),
      (1, .ricci 1 ![0, 0, 0] 0), (1, .ricci 0 ![1, 0] 0),
      (1, .ricci 0 ![0, 1] 0), (2, .ricci 0 ![0, 0] 1),
      (1, .tensor .riemann 0 3 ![1, 0, 0, 0]),
      (-2, .tensor .ricci 1 2 ![0, 0, 0]), (1, .tensor .ricci 1 0 ![0, 0, 0])]
  | m + 1 => CurvatureContraction.derivativeExpansion (curvatureForcingExpansion m) ++
      curvatureForcingIncrement m

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
def CurvatureTensorKind.field (kind : CurvatureTensorKind) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (m : ℕ) (t : ℝ) : Tensor0SField (I := I) (M := M) (n := ∞) (kind.arity + m) :=
  match kind with
  | .ricci => iterCov (G.metric t) 2 (G.ricci t) m
  | .riemann => iterCov (G.metric t) 4 (G.rm04 t) m

omit [I.Boundaryless] in
def CurvatureContraction.eval (c : CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (W : c.Field (I := I)) (A : CurvatureContraction) (x t : ℝ) : ℝ :=
  let Z := fun d => c.iteratedDs G.metric d (c.unitTangent G.metric) x t
  let ip := (G.metric t).inner (c.lift x t)
  match A with
  | .inner i j k => ip (Z i) (Z j) * ip (Z k) (W x t)
  | .ricci m v k =>
      CurvatureTensorKind.ricci.field G m t (c.lift x t) (fun i => Z (v i)) * ip (Z k) (W x t)
  | .tensor kind m p v =>
      kind.field G m t (c.lift x t) (Function.update (fun i => Z (v i)) p (W x t))

omit [I.Boundaryless] in
def CurvatureContraction.evalExpansion (c : CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (W : c.Field (I := I)) (L : List (ℝ × CurvatureContraction)) (x t : ℝ) : ℝ :=
  (L.map fun z => z.1 * z.2.eval c G W x t).sum

end DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions
