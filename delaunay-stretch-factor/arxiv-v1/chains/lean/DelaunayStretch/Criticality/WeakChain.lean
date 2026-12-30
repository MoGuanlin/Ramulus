module

public import DelaunayStretch.Criticality.RailLimits
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Side
open scoped InnerProductSpace

theorem Disk.eq_of_center_x_eq_of_common_chord {O D : Disk} {a b : Pt}
    (ha : a ∈ O.circle ∩ D.circle) (hb : b ∈ O.circle ∩ D.circle)
    (hab : y a ≠ y b) (hx : x O.center = x D.center) : O = D := by
  have horth : ⟪D.center - O.center, a - b⟫_ℝ = 0 := by
    rw [inner_sub_right]
    linarith only [O.power_sub a D, O.power_sub b D,
      (O.power_eq_zero_iff a).mpr ha.1, (D.power_eq_zero_iff a).mpr ha.2,
      (O.power_eq_zero_iff b).mpr hb.1, (D.power_eq_zero_iff b).mpr hb.2]
  unfold x at hx
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, PiLp.sub_apply,
    hx, sub_self, zero_mul, zero_add] at horth
  have hy : y D.center = y O.center :=
    sub_eq_zero.mp ((mul_eq_zero.mp horth).resolve_right (sub_ne_zero.mpr hab))
  have hc : O.center = D.center := PiLp.ext (Fin.forall_fin_two.mpr ⟨hx, hy.symm⟩)
  have hr : O.radius = D.radius := by
    rw [← (O.mem_circle a).mp ha.1, hc, (D.mem_circle a).mp ha.2]
  cases O
  cases D
  congr

namespace DiskChain

variable {n : ℕ}

def formalContact (p : Tag n → Pt) (k : Fin (n + 2)) : Pt :=
  axialContact (p (tag k upper)) (p (tag k lower))

theorem formalContact_eq {p : Tag n → Pt} {c : Fin (n + 2) → Pt}
    (hs : c 0 = p .source) (ht : c (Fin.last (n + 1)) = p .sink)
    (hg : ∀ j : Fin n, axialContact (p (.gate j upper)) (p (.gate j lower)) = c j.castSucc.succ) :
    formalContact p = c := by
  funext k
  cases k using Fin.cases with
  | zero => rw [formalContact, tag_zero, tag_zero, axialContact_self, hs]
  | succ i =>
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, formalContact, tag_last, tag_last, axialContact_self, ht]
    | cast j => rw [formalContact, tag_gate, tag_gate, hg]

structure WeakChain (n : ℕ) where
  disk : Fin (n + 1) → Disk
  pos : Tag n → Pt
  source : pos .source = 0
  sink : pos .sink = !₂[1, 0]
  entrance_on : ∀ i s, pos (tag i.castSucc s) ∈ (disk i).circle
  exit_on : ∀ i s, pos (tag i.succ s) ∈ (disk i).circle
  straddle : ∀ j, 0 < y (pos (.gate j upper)) ∧ y (pos (.gate j lower)) < 0
  centers : Monotone fun i => x (disk i).center
  contacts : Monotone fun k => x (formalContact pos k)
  ordered : ∀ i s, (disk i).arcPos s (pos (tag i.castSucc s)) ≤
    (disk i).arcPos s (pos (tag i.succ s))

namespace WeakChain

variable (W : WeakChain n)

abbrev contact : Fin (n + 2) → Pt := formalContact W.pos
def rail : Fin (n + 1) → Side → ℝ := formalRail W.disk W.pos
def weight : Edge n → ℝ := formalWeight W.disk W.pos
def P : ℝ := Ladder.P W.weight

theorem start : W.contact 0 = W.pos .source := axialContact_self _

theorem finish : W.contact (Fin.last (n + 1)) = W.pos .sink := by
  rw [contact, formalContact, tag_last, tag_last, axialContact_self]

theorem source_on : W.pos .source ∈ (W.disk 0).circle := W.entrance_on 0 upper

theorem sink_on : W.pos .sink ∈ (W.disk (Fin.last n)).circle := by
  simpa only [Fin.succ_last, tag_last] using W.exit_on (Fin.last n) upper

theorem gate_on (j : Fin n) (s : Side) :
    W.pos (.gate j s) ∈ (W.disk j.castSucc).circle ∩ (W.disk j.succ).circle := by
  constructor
  · simpa only [tag_gate] using W.exit_on j.castSucc s
  · simpa only [Fin.castSucc_succ, tag_gate] using W.entrance_on j.succ s

theorem gate_ne (j : Fin n) : W.pos (.gate j upper) ≠ W.pos (.gate j lower) :=
  fun he => ((W.straddle j).2.trans (W.straddle j).1).ne (congrArg y he.symm)

theorem contact_gate (j : Fin n) : W.contact j.castSucc.succ =
    axialContact (W.pos (.gate j upper)) (W.pos (.gate j lower)) := by
  rw [contact, formalContact, tag_gate, tag_gate]

theorem axis (k : Fin (n + 2)) : y (W.contact k) = 0 := by
  cases k using Fin.cases with
  | zero => rw [W.start, W.source]; rfl
  | succ i =>
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, W.finish, W.sink]; rfl
    | cast j =>
      rw [W.contact_gate]
      exact y_axialContact ((W.straddle j).2.trans (W.straddle j).1).ne'

theorem contact_mem (j : Fin n) :
    W.contact j.castSucc.succ ∈ openSegment ℝ (W.pos (.gate j upper)) (W.pos (.gate j lower)) := by
  rw [W.contact_gate]
  exact axialContact_mem_openSegment (W.straddle j).1 (W.straddle j).2

theorem contact_interior (j : Fin n) :
    W.contact j.castSucc.succ ∈ (W.disk j.castSucc).openDisk ∩ (W.disk j.succ).openDisk := by
  have inside (D : Disk) (ha : W.pos (.gate j upper) ∈ D.circle)
      (hb : W.pos (.gate j lower) ∈ D.circle) : W.contact j.castSucc.succ ∈ D.openDisk :=
    openSegment_subset_ball_of_ne (Metric.sphere_subset_closedBall ha)
      (Metric.sphere_subset_closedBall hb) (W.gate_ne j) (W.contact_mem j)
  exact ⟨inside _ (W.gate_on j upper).1 (W.gate_on j lower).1,
    inside _ (W.gate_on j upper).2 (W.gate_on j lower).2⟩

@[simp] theorem weight_rail (i : Fin (n + 1)) (s : Side) :
    W.weight (.rail i s) = W.rail i s := rfl

@[simp] theorem weight_rung (j : Fin n) :
    W.weight (.rung j) = dist (W.pos (.gate j upper)) (W.pos (.gate j lower)) := rfl

theorem dist_le_weight (e : Edge n) : dist (W.pos e.left) (W.pos e.right) ≤ W.weight e := by
  cases e with
  | rail i s =>
    exact (W.disk i).chord_le_arc s _ _ (W.entrance_on i s) (W.exit_on i s) (W.ordered i s)
  | rung j => exact le_rfl

theorem weight_nonneg (e : Edge n) : 0 ≤ W.weight e := dist_nonneg.trans (W.dist_le_weight e)

theorem rail_eq_zero_iff (i : Fin (n + 1)) (s : Side) :
    W.rail i s = 0 ↔ W.pos (tag i.castSucc s) = W.pos (tag i.succ s) := by
  rw [rail, formalRail, mul_eq_zero, or_iff_right (W.disk i).radius_pos.ne', sub_eq_zero, eq_comm]
  exact ((W.disk i).arcPos_injOn s).eq_iff (W.entrance_on i s) (W.exit_on i s)

theorem adjacent_disk_eq_iff (j : Fin n) :
    W.disk j.castSucc = W.disk j.succ ↔
      x (W.disk j.castSucc).center = x (W.disk j.succ).center :=
  ⟨congrArg (fun D : Disk => x D.center),
    Disk.eq_of_center_x_eq_of_common_chord (W.gate_on j upper) (W.gate_on j lower)
      ((W.straddle j).2.trans (W.straddle j).1).ne'⟩

theorem strictMono_centers_iff :
    StrictMono (fun i => x (W.disk i).center) ↔ ∀ j : Fin n, W.disk j.castSucc ≠ W.disk j.succ := by
  rw [Fin.strictMono_iff_lt_succ]
  exact forall_congr' fun j => ⟨fun h he => h.ne ((W.adjacent_disk_eq_iff j).mp he),
    fun h => (W.centers j.castSucc_le_succ).lt_of_ne (mt (W.adjacent_disk_eq_iff j).mpr h)⟩

theorem strictMono_contacts_iff :
    StrictMono (fun k => x (W.contact k)) ↔
      ∀ i : Fin (n + 1), W.contact i.castSucc ≠ W.contact i.succ := by
  rw [Fin.strictMono_iff_lt_succ]
  refine forall_congr' fun i => ⟨fun h he => h.ne (congrArg x he), fun h => ?_⟩
  exact (W.contacts i.castSucc_le_succ).lt_of_ne fun he =>
    h (PiLp.ext (Fin.forall_fin_two.mpr ⟨he, (W.axis _).trans (W.axis _).symm⟩))

theorem internal_of_contact_eq {i : Fin (n + 1)} (he : W.contact i.castSucc = W.contact i.succ) :
    i ≠ 0 ∧ i ≠ Fin.last n := by
  have hends : W.contact 0 ≠ W.contact (Fin.last (n + 1)) := by
    rw [W.start, W.finish, W.source, W.sink]
    exact fun h => zero_ne_one (congrArg x h)
  constructor
  · intro hi
    have hon : W.contact i.castSucc ∈ (W.disk i).circle := by
      subst i
      rw [Fin.castSucc_zero, W.start]
      exact W.source_on
    rw [he] at hon
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, hi] at he; exact hends he
    | cast j => exact Set.disjoint_left.mp Metric.sphere_disjoint_ball hon (W.contact_interior j).1
  · intro hi
    have hon : W.contact i.succ ∈ (W.disk i).circle := by
      rw [hi, Fin.succ_last, W.finish]
      exact W.sink_on
    rw [← he] at hon
    cases i using Fin.cases with
    | zero => rw [Fin.castSucc_zero, hi, Fin.succ_last] at he; exact hends he
    | succ j =>
      rw [Fin.castSucc_succ] at hon
      exact Set.disjoint_left.mp Metric.sphere_disjoint_ball hon (W.contact_interior j).2

theorem crossing_of_ne (j : Fin n) (hne : W.disk j.castSucc ≠ W.disk j.succ) :
    (W.disk j.castSucc).circle ∩ (W.disk j.succ).circle =
      {W.pos (.gate j upper), W.pos (.gate j lower)} :=
  Disk.circle_inter_circle_of_two hne (W.gate_ne j) (W.gate_on j upper) (W.gate_on j lower)

variable (hd : StrictMono fun i => x (W.disk i).center)
  (hc : StrictMono fun k => x (W.contact k))

def chain : DiskChain n where
  disk := W.disk
  pos := W.pos
  contact := W.contact
  start := W.start
  finish := W.finish
  axis := W.axis
  source_on := W.source_on
  sink_on := W.sink_on
  crossing j := W.crossing_of_ne j (W.strictMono_centers_iff.mp hd j)
  straddle := W.straddle
  contact_mem := W.contact_mem
  centers := hd
  contacts := hc
  ordered := W.ordered

@[simp] theorem chain_disk : (W.chain hd hc).disk = W.disk := rfl
@[simp] theorem chain_pos : (W.chain hd hc).pos = W.pos := rfl
@[simp] theorem chain_contact : (W.chain hd hc).contact = W.contact := rfl

theorem chain_isNormalized : (W.chain hd hc).IsNormalized := ⟨W.source, W.sink⟩

@[simp] theorem chain_L : (W.chain hd hc).L = 1 := (W.chain_isNormalized hd hc).L_eq_one

@[simp] theorem chain_weight : (W.chain hd hc).weight = W.weight :=
  (formalWeight_eq_weight (W.chain hd hc)).symm

@[simp] theorem chain_P : (W.chain hd hc).P = W.P := by
  rw [DiskChain.P, W.chain_weight]
  rfl

end WeakChain

@[simp] theorem formalContact_eq_contact (D : DiskChain n) : formalContact D.pos = D.contact :=
  formalContact_eq D.start D.finish D.axialContact_eq

namespace HasEndpointLimits

variable {C : ℕ → DiskChain n} {A : AxialData n} {O : Fin (n + 1) → Disk} {p : Tag n → Pt}
  (h : HasEndpointLimits C A O p)

include h in
theorem formalContact_eq : formalContact p = fun k => !₂[A.contact k, 0] :=
  DiskChain.formalContact_eq (c := fun k => !₂[A.contact k, 0]) h.start h.finish h.axialContact_eq

def weakChain : WeakChain n where
  disk := O
  pos := p
  source := h.source
  sink := h.sink
  entrance_on := h.entrance_on
  exit_on := h.exit_on
  straddle := h.straddle
  centers := fun i k hik =>
    (h.finite i).centerX.trans_le ((h.axial.monotone_centerX hik).trans_eq (h.finite k).centerX.symm)
  contacts := by rw [h.formalContact_eq]; exact h.axial.monotone_contact
  ordered := h.ordered

@[simp] theorem weakChain_disk : h.weakChain.disk = O := rfl
@[simp] theorem weakChain_pos : h.weakChain.pos = p := rfl

@[simp] theorem weakChain_weight : h.weakChain.weight = formalWeight O p := rfl

end HasEndpointLimits

end DiskChain
end DelaunayStretch
