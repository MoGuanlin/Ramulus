module

public import DelaunayStretch.Criticality.WedgeRotation
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Order.Filter.Finite

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder NormedSpace Side
open scoped InnerProductSpace Topology

variable {T : Type*} [TopologicalSpace T] {t₀ : T}

theorem continuousAt_pt_iff {p : T → Pt} :
    ContinuousAt p t₀ ↔
      ContinuousAt (fun t => x (p t)) t₀ ∧ ContinuousAt (fun t => y (p t)) t₀ := by
  rw [← (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).comp_continuousAt_iff p t₀,
    continuousAt_pi, Fin.forall_fin_two]
  rfl

theorem continuous_quarterTurn : Continuous quarterTurn := by
  refine continuous_iff_continuousAt.mpr fun p => continuousAt_pt_iff.mpr ?_
  obtain ⟨hx, hy⟩ := continuousAt_pt_iff.mp (continuousAt_id (x := p))
  exact ⟨hy.neg, hx⟩

open scoped Classical in
def queryDirection (u v : Pt) : Pt :=
  if u = v then !₂[1, 0] else NormedSpace.normalize (v - u)

theorem queryDirection_of_ne {u v : Pt} (hne : u ≠ v) :
    queryDirection u v = NormedSpace.normalize (v - u) := by
  rw [queryDirection, ite_eq_right hne]

theorem norm_queryDirection (u v : Pt) : ‖queryDirection u v‖ = 1 := by
  by_cases h : u = v
  · rw [queryDirection, ite_eq_left h]
    simpa using norm_rotationAxis 0
  rw [queryDirection_of_ne h, norm_normalize (sub_ne_zero.mpr (Ne.symm h))]

theorem dist_smul_queryDirection (u v : Pt) :
    dist u v • queryDirection u v = v - u := by
  by_cases h : u = v
  · simp [h]
  rw [queryDirection_of_ne h, dist_eq_norm', norm_smul_normalize]

theorem continuousAt_queryDirection {u v : T → Pt} (hu : ContinuousAt u t₀)
    (hv : ContinuousAt v t₀) (hne : u t₀ ≠ v t₀) :
    ContinuousAt (fun t => queryDirection (u t) (v t)) t₀ := by
  have hd := hv.sub hu
  have h₀ := sub_ne_zero.mpr hne.symm
  refine ((hd.norm.inv₀ (norm_ne_zero_iff.mpr h₀)).smul hd).congr ?_
  exact (hd.eventually_ne h₀).mono fun _ ht =>
    (queryDirection_of_ne (sub_ne_zero.mp ht).symm).symm

namespace DiskChain

variable {n : ℕ} (C : DiskChain n)

theorem queryDirection_source_sink :
    queryDirection (C.pos .source) (C.pos .sink) = !₂[1, 0] := by
  have he : C.pos .sink - C.pos .source = C.L • (!₂[1, 0] : Pt) := by
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · change x (C.pos .sink) - x (C.pos .source) = C.L * 1
      rw [C.L_eq, mul_one]
    · change y (C.pos .sink) - y (C.pos .source) = C.L * 0
      rw [C.sink_axis, C.source_axis, sub_zero, mul_zero]
  rw [queryDirection_of_ne (dist_pos.mp C.L_pos), he, normalize_smul_of_pos C.L_pos]
  exact normalize_eq_self_of_norm_eq_one (by simpa using norm_rotationAxis 0)

def motionAxis (u v : Pt) : Pt ≃ᵃⁱ[ℝ] Pt :=
  (queryAxis u (norm_queryDirection u v)).trans (AffineIsometryEquiv.vaddConst ℝ (C.pos .source))

theorem det_motionAxis (u v : Pt) : LinearEquiv.det (C.motionAxis u v).linear = 1 :=
  det_queryAxis u (norm_queryDirection u v)

theorem x_motionAxis (u v p : Pt) :
    x (C.motionAxis u v p) = ⟪p - u, queryDirection u v⟫_ℝ + x (C.pos .source) := by
  change x (queryAxis u _ p) + x (C.pos .source) = _
  rw [x_queryAxis]

theorem y_motionAxis (u v p : Pt) :
    y (C.motionAxis u v p) = ⟪p - u, quarterTurn (queryDirection u v)⟫_ℝ := by
  change y (queryAxis u _ p) + y (C.pos .source) = _
  rw [y_queryAxis, C.source_axis, add_zero]

@[simp] theorem motionAxis_source (u v : Pt) : C.motionAxis u v u = C.pos .source := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · change x (C.motionAxis _ _ _) = x (C.pos .source)
    rw [C.x_motionAxis, sub_self, inner_zero_left, zero_add]
  · change y (C.motionAxis _ _ _) = y (C.pos .source)
    rw [C.y_motionAxis, sub_self, inner_zero_left, C.source_axis]

theorem motionAxis_sink (u v : Pt) :
    C.motionAxis u v v = !₂[dist u v, 0] + C.pos .source := by
  change queryAxis u (norm_queryDirection u v) v + C.pos .source = _
  rw [queryAxis_of_sub_eq_smul _ _ (dist_smul_queryDirection u v).symm]

@[simp] theorem motionAxis_self :
    C.motionAxis (C.pos .source) (C.pos .sink) = AffineIsometryEquiv.refl ℝ Pt := by
  apply AffineIsometryEquiv.ext
  intro p
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · change x (C.motionAxis _ _ p) = x p
    rw [C.x_motionAxis, C.queryDirection_source_sink]
    simp [PiLp.inner_apply, Fin.sum_univ_two, x]
  · change y (C.motionAxis _ _ p) = y p
    rw [C.y_motionAxis, C.queryDirection_source_sink]
    have hs : C.pos .source 1 = 0 := C.source_axis
    simp [PiLp.inner_apply, Fin.sum_univ_two, quarterTurn, x, y, hs]

theorem continuousAt_motionAxis {u v p : T → Pt} (hu : ContinuousAt u t₀)
    (hv : ContinuousAt v t₀) (hne : u t₀ ≠ v t₀) (hp : ContinuousAt p t₀) :
    ContinuousAt (fun t => C.motionAxis (u t) (v t) (p t)) t₀ := by
  have hd := continuousAt_queryDirection hu hv hne
  rw [continuousAt_pt_iff]
  simp only [C.x_motionAxis, C.y_motionAxis]
  exact ⟨((hp.sub hu).inner hd).add continuousAt_const,
    (hp.sub hu).inner (continuous_quarterTurn.continuousAt.comp hd)⟩

theorem eventually_strictMono_x (p : T → Fin (n + 1) → Pt)
    (hp : ∀ i, ContinuousAt (fun t => p t i) t₀) (h : StrictMono fun i => x (p t₀ i)) :
    ∀ᶠ t in 𝓝 t₀, StrictMono fun i => x (p t i) := by
  simp only [Fin.strictMono_iff_lt_succ, eventually_all]
  exact fun i => (continuousAt_pt_iff.mp (hp i.castSucc)).1.eventually_lt
    (continuousAt_pt_iff.mp (hp i.succ)).1 (h Fin.castSucc_lt_succ)

structure Motion (T : Type*) [TopologicalSpace T] [Zero T] where
  pos : T → Tag n → Pt
  disk : T → Fin (n + 1) → Disk
  pos_zero : ∀ a, pos 0 a = C.pos a
  disk_zero : ∀ i, disk 0 i = C.disk i
  continuousAt_pos : ∀ a, ContinuousAt (fun t => pos t a) 0
  continuousAt_center : ∀ i, ContinuousAt (fun t => (disk t i).center) 0

namespace Motion

attribute [simp] pos_zero disk_zero

variable [Zero T] {C : DiskChain n} (M : C.Motion T)

def axis (t : T) : Pt ≃ᵃⁱ[ℝ] Pt := C.motionAxis (M.pos t .source) (M.pos t .sink)

def alignedPos (t : T) (a : Tag n) : Pt := M.axis t (M.pos t a)

def alignedDisk (t : T) (i : Fin (n + 1)) : Disk := (M.disk t i).map (M.axis t)

def span (t : T) : ℝ := dist (M.pos t .source) (M.pos t .sink)

theorem det_axis (t : T) : LinearEquiv.det (M.axis t).linear = 1 :=
  C.det_motionAxis _ _

@[simp] theorem axis_zero : M.axis 0 = AffineIsometryEquiv.refl ℝ Pt := by
  simp [axis]

@[simp] theorem alignedPos_zero (a : Tag n) : M.alignedPos 0 a = C.pos a := by
  simp [alignedPos]

@[simp] theorem alignedDisk_zero (i : Fin (n + 1)) : M.alignedDisk 0 i = C.disk i := by
  rw [alignedDisk, M.axis_zero, M.disk_zero]
  rfl

@[simp] theorem span_zero : M.span 0 = C.L := by simp [span, L]

@[simp] theorem aligned_source (t : T) : M.alignedPos t .source = C.pos .source :=
  C.motionAxis_source _ _

theorem aligned_sink (t : T) : M.alignedPos t .sink = !₂[M.span t, 0] + C.pos .source :=
  C.motionAxis_sink _ _

@[simp] theorem aligned_sink_axis (t : T) : y (M.alignedPos t .sink) = 0 := by
  rw [M.aligned_sink]
  change 0 + y (C.pos .source) = 0
  rw [C.source_axis, add_zero]

@[simp] theorem dist_alignedPos (t : T) (a b : Tag n) :
    dist (M.alignedPos t a) (M.alignedPos t b) = dist (M.pos t a) (M.pos t b) :=
  (M.axis t).dist_map _ _

@[simp] theorem alignedPos_eq_iff (t : T) (a b : Tag n) :
    M.alignedPos t a = M.alignedPos t b ↔ M.pos t a = M.pos t b :=
  (M.axis t).injective.eq_iff

@[simp] theorem alignedPos_mem_circle (t : T) (a : Tag n) (i : Fin (n + 1)) :
    M.alignedPos t a ∈ (M.alignedDisk t i).circle ↔ M.pos t a ∈ (M.disk t i).circle :=
  Disk.mem_circle_map _ _ _

theorem continuousAt_span : ContinuousAt M.span 0 :=
  (M.continuousAt_pos .source).dist (M.continuousAt_pos .sink)

theorem eventually_span_pos : ∀ᶠ t in 𝓝 0, 0 < M.span t :=
  continuousAt_const.eventually_lt M.continuousAt_span (M.span_zero.symm ▸ C.L_pos)

theorem continuousAt_axis {p : T → Pt} (hp : ContinuousAt p 0) :
    ContinuousAt (fun t => M.axis t (p t)) 0 :=
  C.continuousAt_motionAxis (M.continuousAt_pos .source) (M.continuousAt_pos .sink)
    (dist_pos.mp M.eventually_span_pos.self_of_nhds) hp

theorem continuousAt_alignedPos (a : Tag n) : ContinuousAt (fun t => M.alignedPos t a) 0 :=
  M.continuousAt_axis (M.continuousAt_pos a)

theorem continuousAt_alignedCenter (i : Fin (n + 1)) :
    ContinuousAt (fun t => (M.alignedDisk t i).center) 0 :=
  M.continuousAt_axis (M.continuousAt_center i)

theorem eventually_straddle :
    ∀ᶠ t in 𝓝 0, ∀ j, 0 < y (M.alignedPos t (.gate j upper)) ∧
      y (M.alignedPos t (.gate j lower)) < 0 := by
  refine eventually_all.mpr fun j => ?_
  have ha := (continuousAt_pt_iff.mp (M.continuousAt_alignedPos (.gate j upper))).2
  have hb := (continuousAt_pt_iff.mp (M.continuousAt_alignedPos (.gate j lower))).2
  exact (continuousAt_const.eventually_lt ha (by simpa using (C.straddle j).1)).and
    (hb.eventually_lt continuousAt_const (by simpa using (C.straddle j).2))

theorem eventually_centers :
    ∀ᶠ t in 𝓝 0, StrictMono fun i => x (M.alignedDisk t i).center := by
  apply eventually_strictMono_x (fun t i => (M.alignedDisk t i).center) M.continuousAt_alignedCenter
  simpa using C.centers

theorem eventually_crossing :
    ∀ᶠ t in 𝓝 0, ∀ j : Fin n,
      (∀ s, M.pos t (.gate j s) ∈ (M.disk t j.castSucc).circle ∩ (M.disk t j.succ).circle) →
      (M.alignedDisk t j.castSucc).circle ∩ (M.alignedDisk t j.succ).circle =
        {M.alignedPos t (.gate j upper), M.alignedPos t (.gate j lower)} := by
  filter_upwards [M.eventually_straddle, M.eventually_centers] with t hs hc j hon
  have hO : M.alignedDisk t j.castSucc ≠ M.alignedDisk t j.succ :=
    fun e => (hc (Fin.castSucc_lt_succ (i := j))).ne (congrArg (fun O : Disk => x O.center) e)
  have hab : M.alignedPos t (.gate j upper) ≠ M.alignedPos t (.gate j lower) :=
    fun e => ((hs j).2.trans (hs j).1).ne (congrArg y e.symm)
  apply Disk.circle_inter_circle_of_two hO hab
  · simpa only [Set.mem_inter_iff, M.alignedPos_mem_circle] using hon upper
  · simpa only [Set.mem_inter_iff, M.alignedPos_mem_circle] using hon lower

end Motion
end DiskChain
end DelaunayStretch
