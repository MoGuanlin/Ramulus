module

public import DelaunayChains.MaximalChain.DirectAlignment

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side Set

variable {n m : ℕ} {p q : Fin (n + 2)}

def StripSize (p q : Fin (n + 2)) (m : ℕ) : Prop := p.val + m + 1 = q.val

namespace StripSize

theorem of_lt (hpq : p < q) : StripSize p q (q.val - p.val - 1) := by
  unfold StripSize
  omega

variable (r : StripSize p q m)

def column (k : Fin (m + 2)) : Fin (n + 2) :=
  ⟨p.val + k.val, by unfold StripSize at r; omega⟩

def disk (i : Fin (m + 1)) : Fin (n + 1) :=
  ⟨p.val + i.val, by unfold StripSize at r; omega⟩

def gate (j : Fin m) : Fin n :=
  ⟨p.val + j.val, by unfold StripSize at r; omega⟩

@[simp] theorem column_zero : r.column 0 = p := rfl
@[simp] theorem column_last : r.column (Fin.last (m + 1)) = q := Fin.ext r

theorem disk_castSucc (j : Fin m) : r.disk j.castSucc = (r.gate j).castSucc := rfl
theorem disk_succ (j : Fin m) : r.disk j.succ = (r.gate j).succ := rfl

theorem column_castSucc (i : Fin (m + 1)) : r.column i.castSucc = (r.disk i).castSucc := rfl
theorem column_succ (i : Fin (m + 1)) : r.column i.succ = (r.disk i).succ := rfl

theorem column_strictMono : StrictMono r.column :=
  fun _ _ h => Nat.add_lt_add_left h p.val

theorem column_mem (k : Fin (m + 2)) : r.column k ∈ Icc p q := by
  simpa only [mem_Icc, r.column_zero, r.column_last] using
    And.intro (r.column_strictMono.monotone (Fin.zero_le k))
      (r.column_strictMono.monotone (Fin.le_last k))

theorem disk_mem (i : Fin (m + 1)) : r.disk i ∈ stripDisks p q :=
  (mem_stripDisks ..).mpr ⟨(r.column_mem i.castSucc).1, (r.column_mem i.succ).2⟩

theorem gate_mem (j : Fin m) : (r.gate j).castSucc.succ ∈ Ioo p q := by
  have hr := r.column_strictMono (Fin.strictMono_succ j.castSucc_lt_succ)
  exact ⟨r.column_strictMono (Fin.succ_pos j.castSucc),
    hr.trans_le (r.column_mem j.succ.succ).2⟩

def liftTag (s t : Side) : Tag m → Tag n
  | .source => tag p s
  | .gate j a => .gate (r.gate j) a
  | .sink => tag q t

end StripSize

namespace InteriorStripMin

variable {C : DiskChain n} {s t : Side} {v : Fin (n + 2) → Pt}
  (h : InteriorStripMin p q C s t v) (hk : 2 ≤ q.val - p.val) (r : StripSize p q m)

def alignedDisk (i : Fin (m + 1)) : Disk := (C.disk (r.disk i)).map (h.motion hk)

def alignedPos (l : Tag m) : Pt := h.motion hk (C.pos (r.liftTag s t l))

def alignedContact (k : Fin (m + 2)) : Pt := h.motion hk (v (r.column k))

theorem aligned_dist (a b : Tag m) :
    dist (h.alignedPos hk r a) (h.alignedPos hk r b) =
      dist (C.pos (r.liftTag s t a)) (C.pos (r.liftTag s t b)) :=
  (h.motion hk).dist_map _ _

theorem aligned_start : h.alignedContact hk r 0 = h.alignedPos hk r .source := by
  rw [alignedContact, r.column_zero, h.visits.2.1]
  rfl

theorem aligned_finish :
    h.alignedContact hk r (Fin.last (m + 1)) = h.alignedPos hk r .sink := by
  rw [alignedContact, r.column_last, h.visits.2.2]
  rfl

theorem aligned_axis (k : Fin (m + 2)) : y (h.alignedContact hk r k) = 0 := by
  rw [alignedContact, h.motion_visit hk (r.column_mem k)]
  rfl

theorem aligned_source_on : h.alignedPos hk r .source ∈ (h.alignedDisk hk r 0).circle := by
  rw [alignedPos, alignedDisk, Disk.mem_circle_map, StripSize.liftTag]
  simpa only [← r.column_castSucc, Fin.castSucc_zero, r.column_zero] using
    C.entrance_on (r.disk 0) s

theorem aligned_sink_on :
    h.alignedPos hk r .sink ∈ (h.alignedDisk hk r (Fin.last m)).circle := by
  rw [alignedPos, alignedDisk, Disk.mem_circle_map, StripSize.liftTag]
  simpa only [← r.column_succ, Fin.succ_last, r.column_last] using
    C.exit_on (r.disk (Fin.last m)) t

theorem aligned_crossing (j : Fin m) :
    (h.alignedDisk hk r j.castSucc).circle ∩ (h.alignedDisk hk r j.succ).circle =
      {h.alignedPos hk r (.gate j upper), h.alignedPos hk r (.gate j lower)} :=
  map_crossing C (r.gate j) (h.motion hk)

theorem aligned_straddle (j : Fin m) :
    0 < y (h.alignedPos hk r (.gate j upper)) ∧ y (h.alignedPos hk r (.gate j lower)) < 0 :=
  h.motion_straddle hk (r.gate_mem j)

theorem aligned_contact_mem (j : Fin m) :
    h.alignedContact hk r j.castSucc.succ ∈
      openSegment ℝ (h.alignedPos hk r (.gate j upper)) (h.alignedPos hk r (.gate j lower)) :=
  h.motion_contact_mem hk (r.gate_mem j)

theorem aligned_contact_interior (j : Fin m) :
    h.alignedContact hk r j.castSucc.succ ∈
      (h.alignedDisk hk r j.castSucc).openDisk ∩ (h.alignedDisk hk r j.succ).openDisk := by
  have hon (a : Side) : h.alignedPos hk r (.gate j a) ∈
      (h.alignedDisk hk r j.castSucc).circle ∩ (h.alignedDisk hk r j.succ).circle := by
    rw [h.aligned_crossing hk r]
    cases a <;> simp
  have hs := h.aligned_straddle hk r j
  have hne : h.alignedPos hk r (.gate j upper) ≠ h.alignedPos hk r (.gate j lower) :=
    fun he => (hs.2.trans hs.1).ne' (congrArg y he)
  have inside {O : Disk} (ho : ∀ a, h.alignedPos hk r (.gate j a) ∈ O.circle) :
      h.alignedContact hk r j.castSucc.succ ∈ O.openDisk :=
    openSegment_subset_ball_of_ne (Metric.sphere_subset_closedBall (ho upper))
      (Metric.sphere_subset_closedBall (ho lower)) hne (h.aligned_contact_mem hk r j)
  exact ⟨inside fun a => (hon a).1, inside fun a => (hon a).2⟩

theorem aligned_axis_width (i : Fin (m + 1)) :
    |y (h.alignedDisk hk r i).center| < (h.alignedDisk hk r i).radius := by
  have hi : ∃ k, h.alignedContact hk r k ∈ (h.alignedDisk hk r i).openDisk := by
    cases i using Fin.cases with
    | zero =>
      have hm : 0 < m := by
        have he : p.val + m + 1 = q.val := r
        omega
      exact ⟨_, (h.aligned_contact_interior hk r ⟨0, hm⟩).1⟩
    | succ j => exact ⟨_, (h.aligned_contact_interior hk r j).2⟩
  obtain ⟨k, hk'⟩ := hi
  have hr := (h.alignedDisk hk r i).radius_pos.le
  have hd := ((h.alignedDisk hk r i).mem_openDisk _).mp hk'
  rw [← sq_lt_sq₀ dist_nonneg hr, dist_sq_coordinates, h.aligned_axis hk r k,
    zero_sub, neg_sq] at hd
  exact abs_lt_of_sq_lt_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hd) hr

theorem aligned_centers : StrictMono fun i => x (h.alignedDisk hk r i).center := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  simp only [alignedDisk, Disk.map, r.disk_castSucc, r.disk_succ]
  exact h.motion_centers_lt hk (r.gate_mem j)

theorem aligned_contacts : StrictMono fun k => x (h.alignedContact hk r k) := by
  intro a b hab
  simp only [alignedContact, h.motion_visit hk (r.column_mem a),
    h.motion_visit hk (r.column_mem b)]
  exact h.crossings_strictMonoOn hk (r.column_mem a) (r.column_mem b) (r.column_strictMono hab)

theorem aligned_terminals :
    h.alignedPos hk r .source = 0 ∧ h.alignedPos hk r .sink = !₂[stripMin p q C s t, 0] := by
  rw [← h.aligned_start hk r, ← h.aligned_finish hk r, alignedContact, alignedContact,
    h.motion_visit hk (r.column_mem 0), h.motion_visit hk (r.column_mem (Fin.last (m + 1))),
    r.column_zero, r.column_last, dist_self, h.visits.2.1, h.visits.2.2, h.stripMin_eq_dist hk]
  exact ⟨PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩), rfl⟩

def AlignedOrdered : Prop :=
  ∀ i a, (h.alignedDisk hk r i).arcPos a (h.alignedPos hk r (tag i.castSucc a)) ≤
    (h.alignedDisk hk r i).arcPos a (h.alignedPos hk r (tag i.succ a))

variable (ho : h.AlignedOrdered hk r)

def alignedChain : DiskChain m where
  disk := h.alignedDisk hk r
  pos := h.alignedPos hk r
  contact := h.alignedContact hk r
  start := h.aligned_start hk r
  finish := h.aligned_finish hk r
  axis := h.aligned_axis hk r
  source_on := h.aligned_source_on hk r
  sink_on := h.aligned_sink_on hk r
  crossing := h.aligned_crossing hk r
  straddle := h.aligned_straddle hk r
  contact_mem := h.aligned_contact_mem hk r
  centers := h.aligned_centers hk r
  contacts := h.aligned_contacts hk r
  ordered := ho

theorem alignedChain_L : (h.alignedChain hk r ho).L = stripMin p q C s t := by
  rw [h.stripMin_eq_dist hk]
  exact h.aligned_dist hk r .source .sink

theorem alignedChain_g (j : Fin m) :
    (h.alignedChain hk r ho).g j.castSucc.succ = C.g (r.gate j).castSucc.succ := by
  simp only [DiskChain.g, tag_gate, alignedChain, h.aligned_dist hk r, StripSize.liftTag]

end InteriorStripMin
end DelaunayChains.MaximalChain
