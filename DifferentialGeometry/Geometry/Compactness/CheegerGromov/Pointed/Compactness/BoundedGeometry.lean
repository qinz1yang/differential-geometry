module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.Existence
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalChart.Existence
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.NormalCharts
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Restriction

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed


variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

def metricCompactSeedOfBoundedGeometry
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hgeom : Bounds.SeqBoundedGeometry (I := I) X)
    (hinj : Bounds.BaseInjBound (I := I) X)
    (hconn : ∀ k : Nat,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    Gluing.MetricCompactness.MetricCompactSeed (I := I) X := by
  let hd := BoundedGeometry.InjectivityRadiusDecay.injectivityRadiusDecayOfBoundedGeometry (I := I) X hcomplete hconn hgeom hinj
  let hreal : hd.RealizesDistance :=
    BoundedGeometry.InjectivityRadiusDecay.injectivity_radius_decay_realizes_distance (I := I) X hcomplete hconn hgeom hinj
  let out :=
    Covering.volInputOfBg (I := I) X hgeom hd hreal hcomplete hconn 1
      (by norm_num : (0 : Real) < 1)
  exact
    { decay := hd
      packAll := fun D hD =>
        Covering.packInputOfBg (I := I) X hgeom hd hreal hcomplete hconn D hD
      volume := out.1
      dist_eq := out.2
      realizes := hreal }

def metricCompactnessOfBoundedGeometry
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hgeom : Bounds.SeqBoundedGeometry (I := I) X)
    (hinj : Bounds.BaseInjBound (I := I) X)
    (hconn : ∀ k : Nat,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    Convergence.MetricCompactLimit (I := I) X := by
  let b := metricCompactSeedOfBoundedGeometry (I := I) X hcomplete hgeom hinj hconn
  have hd : Nonempty (BoundedGeometry.NormalChart.BoundedGeometryNormalChartData (I := I) X b.decay) :=
    BoundedGeometry.NormalChart.nonempty_bounded_geometry_normal_chart_data (I := I) X hcomplete hconn hgeom b.decay b.realizes
  exact b.higherRegularityMetricCompactness (Classical.choice hd) hcomplete hconn

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

def metricCompactnessByComponents (S : PointedRiemannianSeq I)
    (hcomplete : SeqMetricComplete S) (hgeom : Bounds.SeqBoundedGeometry S) (hinj : Bounds.BaseInjBound S) :
    Convergence.MetricCompactLimit S := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let R := S.connectedComponent
  let B := metricCompactnessOfBoundedGeometry R hcomplete.connectedComponent
    hgeom.connectedComponent (hinj.connectedComponent hcomplete)
    (fun k => (S.obj k).connectedComponent_connected)
  letI (i : ℕ) : TopologicalSpace (S.obj i).M := (S.obj i).topology
  letI (i : ℕ) : ChartedSpace H (S.obj i).M := (S.obj i).charted
  let U := fun i => connectedComponentOpen (I := I) (S.obj i).basepoint
  exact
    { subseq := B.subseq
      strictMono := B.strictMono
      limit := B.limit
      limit_complete := B.limit_complete
      maps := Convergence.PointedRiemannianConvergenceMaps.liftTargetOpen
        (S := S) (L := B.limit) (subseq := B.subseq) U (fun _ => mem_connectedComponent) B.maps
      convergence := Convergence.PointedRiemannianConverges.liftTargetOpen
        (S := S) (L := B.limit) (subseq := B.subseq) U (fun _ => mem_connectedComponent)
        (Φ := B.maps) B.convergence }

def metricCompactness (S : PointedRiemannianSeq I)
    (hcomplete : SeqMetricComplete S) (hgeom : Bounds.SeqBoundedGeometry S) (hinj : Bounds.BaseInjBound S) :
    Convergence.MetricCompactLimit S := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact if hconn : ∀ k : ℕ,
      letI : TopologicalSpace (S.obj k).M := (S.obj k).topology
      ConnectedSpace (S.obj k).M then
    metricCompactnessOfBoundedGeometry S hcomplete hgeom hinj hconn
  else metricCompactnessByComponents S hcomplete hgeom hinj

theorem metricCompactness_eq_of_connected [CompleteSpace E] (S : PointedRiemannianSeq I)
    (hcomplete : SeqMetricComplete S) (hgeom : Bounds.SeqBoundedGeometry S) (hinj : Bounds.BaseInjBound S)
    (hconn : ∀ k : ℕ,
      letI : TopologicalSpace (S.obj k).M := (S.obj k).topology
      ConnectedSpace (S.obj k).M) :
    metricCompactness S hcomplete hgeom hinj =
      metricCompactnessOfBoundedGeometry S hcomplete hgeom hinj hconn := by
  classical
  simp only [metricCompactness, dite_eq_left hconn]

end


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
