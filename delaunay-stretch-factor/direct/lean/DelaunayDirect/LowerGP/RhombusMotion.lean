module

public import DelaunayDirect.LowerGP.CoreMotion

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set Filter Topology

variable {α : Type*} {l : Filter α}

theorem Face.TendstoPoints.eventually_radius_lt_dist {g : α → Face Site} {G : Face Site}
    (hg : Face.TendstoPoints g l G) (hG : G.Clockwise) {v : α → Point} {x : Point}
    (hv : Tendsto v l (𝓝 x)) (hlt : G.circumcircle.radius < dist x G.circumcenter) :
    ∀ᶠ t in l, (g t).circumcircle.radius < dist (v t) (g t).circumcenter :=
  (hg.circumradius hG).eventually_lt (hv.dist (hg.circumcenter hG)) hlt

theorem Hinge.Strict.eventually {ι : Type*} {J : Hinge ι} {s : ι → Site} {p : α → ι → Site}
    (hs : J.Strict s) (hb : (J.before.map s).Clockwise) (ha : (J.after.map s).Clockwise)
    (hp : ∀ i, Tendsto (fun t => (p t i).point) l (𝓝 (s i).point)) :
    ∀ᶠ t in l, J.Strict (p t) := by
  have h₁ := J.before.tendstoPoints_map hp
  have h₂ := J.after.tendstoPoints_map hp
  have hd := (hb.circumcircle_radius_lt_dist_apex_iff ha (congrArg (Prod.map s s) hs.1)).mpr hs.2
  filter_upwards [h₁.eventually_clockwise hb, h₂.eventually_clockwise ha,
    h₁.eventually_radius_lt_dist hb h₂.apex hd] with t hb' ha' hd'
  exact ⟨hs.1, (hb'.circumcircle_radius_lt_dist_apex_iff ha'
    (congrArg (Prod.map (p t) (p t)) hs.1)).mp hd'⟩

namespace RhombusSort

variable {n k : ℕ} {h : ℝ} {S : CoreStrip n} (D : RhombusSort S)

def motion (e : ℝ) : D.Vertex → Site :=
  Function.extend D.incl (S.coreMotion e) D.site

@[simp] theorem motion_incl (e : ℝ) (i : S.Vertex) :
    D.motion e (D.incl i) = S.coreMotion e i :=
  D.incl.injective.extend_apply _ _ i

theorem motion_of_notMem_range {i : D.Vertex} (hi : i ∉ Set.range D.incl) (e : ℝ) :
    D.motion e i = D.site i :=
  Function.extend_apply' _ _ _ hi

theorem motion_face (e : ℝ) (G : Face S.Vertex) :
    (G.map D.incl).map (D.motion e) = G.map (S.coreMotion e) := by
  simp only [Face.map, motion_incl]

theorem motion_angleSum (e : ℝ) (J : Hinge S.Vertex) :
    (J.map D.incl).angleSum (D.motion e) = J.angleSum (S.coreMotion e) := by
  simp only [Hinge.angleSum, Hinge.map, motion_face]

def withPoints (x : D.Vertex → Point) (i : D.Vertex) : Site :=
  ⟨x i, (D.site i).label⟩

@[simp] theorem withPoints_point (x : D.Vertex → Point) (i : D.Vertex) :
    (D.withPoints x i).point = x i := rfl

@[simp] theorem withPoints_label (x : D.Vertex → Point) (i : D.Vertex) :
    (D.withPoints x i).label = (D.site i).label := rfl

@[simp] theorem withPoints_site : D.withPoints (fun i => (D.site i).point) = D.site := rfl

structure StrictPlacement (s : D.Vertex → Site) : Prop where
  clockwise_side : ∀ G ∈ D.faceSides, (G.map s).Clockwise
  strict : ∀ J ∈ D.hinges, J.Strict s

variable {D}

namespace StrictPlacement

variable {s : D.Vertex → Site} (P : D.StrictPlacement s)
include P

theorem clockwise {G : Face D.Vertex} (hg : G ∈ D.faces) : (G.map s).Clockwise :=
  P.clockwise_side G (mem_faceSides_of_mem_sides hg (by simp [Face.sides]))

end StrictPlacement

namespace Built

variable (B : Built h k D)
include B

theorem motion_label (e : ℝ) (i : D.Vertex) : (D.motion e i).label = (D.site i).label := by
  by_cases hi : i ∈ Set.range D.incl
  · obtain ⟨j, rfl⟩ := hi
    rw [motion_incl, CoreStrip.coreMotion_label, B.retain]
  · rw [motion_of_notMem_range D hi]

theorem withPoints_motion (e : ℝ) :
    D.withPoints (fun i => (D.motion e i).point) = D.motion e := by
  funext i
  rw [withPoints, ← B.motion_label e]

theorem tendsto_motion (i : D.Vertex) :
    Tendsto (fun e => (D.motion e i).point) (𝓝[>] 0) (𝓝 (D.site i).point) := by
  by_cases hi : i ∈ Set.range D.incl
  · obtain ⟨j, rfl⟩ := hi
    simp only [motion_incl, B.retain]
    exact B.valid.tendsto_coreMotion B.mesh j
  · simp only [D.motion_of_notMem_range hi]
    exact tendsto_const_nhds

theorem tendsto_motion_points :
    Tendsto (fun e i => (D.motion e i).point) (𝓝[>] 0) (𝓝 (fun i => (D.site i).point)) :=
  tendsto_pi_nhds.mpr B.tendsto_motion

theorem eventually_preserve_strict {s : D.Vertex → Site} {p : α → D.Vertex → Site}
    (hc : ∀ G ∈ D.faceSides, (G.map s).Clockwise)
    (hp : ∀ i, Tendsto (fun t => (p t i).point) l (𝓝 (s i).point)) :
    ∀ᶠ t in l, (∀ G ∈ D.faceSides, (G.map (p t)).Clockwise) ∧
      ∀ J ∈ D.hinges, J.Strict s → J.Strict (p t) := by
  refine Eventually.and ?_ ?_
  · refine D.faceSides.finite_toSet.eventually_all.mpr fun G hg => ?_
    exact (G.tendstoPoints_map hp).eventually_clockwise (hc G hg)
  · refine D.hinges.finite_toSet.eventually_all.mpr fun J hJ => eventually_all.mpr fun hs => ?_
    obtain ⟨hb, ha⟩ := B.hinge_mem_faceSides hJ
    exact hs.eventually (hc _ hb) (hc _ ha) hp

theorem eventually_motion :
    ∀ᶠ e in 𝓝[>] 0, D.StrictPlacement (D.motion e) := by
  obtain ⟨js, hj, _, hs⟩ := B.hinges_split
  filter_upwards [B.eventually_preserve_strict (fun _ => B.clockwise_of_mem_faceSides)
    B.tendsto_motion, B.valid.eventually_coreMotion B.mesh] with e hp hc
  refine ⟨hp.1, fun J hJ => ?_⟩
  have keep := hp.2 J hJ
  rw [hj, List.mem_append, List.mem_map] at hJ
  rcases hJ with ⟨I, hi, rfl⟩ | hJ
  · have ht := hc.2 I hi
    exact ⟨congrArg (Prod.map D.incl D.incl) ht.1, (D.motion_angleSum e I).trans_lt ht.2⟩
  · exact keep (hs J hJ)

theorem isOpen_strictPlacement :
    IsOpen {x : D.Vertex → Point | D.StrictPlacement (D.withPoints x)} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  change D.StrictPlacement (D.withPoints x) at hx
  have hp := B.eventually_preserve_strict (p := D.withPoints) hx.clockwise_side
    (fun i => (continuous_apply i).tendsto x)
  exact hp.mono fun _ ht => ⟨ht.1, fun J hJ => ht.2 J hJ (hx.strict J hJ)⟩

theorem exists_open_strictPlacement {U : Set (D.Vertex → Point)}
    (hU : U ∈ 𝓝 (fun i => (D.site i).point)) :
    ∃ W : Set (D.Vertex → Point), IsOpen W ∧ W ⊆ U ∧
      (∀ᶠ e in 𝓝[>] 0, (fun i => (D.motion e i).point) ∈ W) ∧
      ∀ x ∈ W, D.StrictPlacement (D.withPoints x) := by
  obtain ⟨V, hV, ho, hv⟩ := mem_nhds_iff.mp hU
  refine ⟨_, ho.inter B.isOpen_strictPlacement, inter_subset_left.trans hV, ?_, fun _ hx => hx.2⟩
  filter_upwards [B.tendsto_motion_points.eventually_mem (ho.mem_nhds hv), B.eventually_motion]
    with e he hp
  exact ⟨he, by simpa only [mem_ofPred_eq, B.withPoints_motion] using hp⟩

end Built

end RhombusSort

end DelaunayDirect.LowerGP
