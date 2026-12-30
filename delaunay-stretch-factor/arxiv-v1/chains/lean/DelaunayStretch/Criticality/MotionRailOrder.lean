module

public import DelaunayStretch.Criticality.MotionContacts
import Mathlib.Order.Filter.Finite

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Side
open scoped Real Topology

variable {T : Type*} [TopologicalSpace T] {t₀ : T}

namespace Disk

theorem radial_mem_slitPlane (O : Disk) (s : Side) (h : |y O.center| < O.radius)
    {p : Pt} (hp : p ∈ O.circle) (hs : 0 ≤ s.height p) :
    O.radial s p ∈ Complex.slitPlane := by
  have ha := ((O.arcPos_mem_iff s h hp).mpr hs).2.trans_lt (O.arcHalfAngle_spec s h).1.2
  exact Complex.mem_slitPlane_iff_arg.mpr
    ⟨ha.ne, norm_ne_zero_iff.mp ((O.norm_radial s p hp).trans_ne O.radius_pos.ne')⟩

variable {O : T → Disk} {p : T → Pt}

theorem continuousAt_radial (s : Side) (hc : ContinuousAt (fun t => (O t).center) t₀)
    (hp : ContinuousAt p t₀) :
    ContinuousAt (fun t => (O t).radial s (p t)) t₀ := by
  obtain ⟨hcx, hcy⟩ := continuousAt_pt_iff.mp hc
  obtain ⟨hpx, hpy⟩ := continuousAt_pt_iff.mp hp
  rw [← Complex.equivRealProdCLM.toHomeomorph.comp_continuousAt_iff]
  cases s
  · exact (hpy.sub hcy).prodMk (hpx.sub hcx)
  · exact (hcy.sub hpy).prodMk (hpx.sub hcx)

theorem continuousAt_arcPos (s : Side) (hc : ContinuousAt (fun t => (O t).center) t₀)
    (hp : ContinuousAt p t₀) (h : |y (O t₀).center| < (O t₀).radius)
    (hon : p t₀ ∈ (O t₀).circle) (hs : 0 ≤ s.height (p t₀)) :
    ContinuousAt (fun t => (O t).arcPos s (p t)) t₀ :=
  ContinuousAt.comp (f := fun t => (O t).radial s (p t))
    (Complex.continuousAt_arg ((O t₀).radial_mem_slitPlane s h hon hs))
    (continuousAt_radial s hc hp)

end Disk

namespace DiskChain

variable {n : ℕ} {C : DiskChain n}

theorem rail_pos_iff (C : DiskChain n) (i : Fin (n + 1)) (s : Side) :
    0 < C.rail i s ↔ (C.disk i).arcPos s (C.pos (tag i.castSucc s)) <
      (C.disk i).arcPos s (C.pos (tag i.succ s)) := by
  rw [rail, mul_pos_iff_of_pos_left (C.disk i).radius_pos, sub_pos]

theorem eq_of_disk_pos_eq {D : DiskChain n} (hd : C.disk = D.disk) (hp : C.pos = D.pos) :
    C = D := by
  have hc : C.contact = D.contact := by
    funext k
    apply D.eq_contact_of_mem_G k _ (C.axis k)
    simpa only [G, hp] using C.contact_mem_G k
  cases C
  cases D
  congr

namespace Motion

variable [Zero T] (M : C.Motion T)

def entranceArcPos (t : T) (i : Fin (n + 1)) (s : Side) : ℝ :=
  (M.alignedDisk t i).arcPos s (M.alignedPos t (tag i.castSucc s))

def exitArcPos (t : T) (i : Fin (n + 1)) (s : Side) : ℝ :=
  (M.alignedDisk t i).arcPos s (M.alignedPos t (tag i.succ s))

@[simp] theorem entranceArcPos_zero (i : Fin (n + 1)) (s : Side) :
    M.entranceArcPos 0 i s = (C.disk i).arcPos s (C.pos (tag i.castSucc s)) := by
  simp [entranceArcPos]

@[simp] theorem exitArcPos_zero (i : Fin (n + 1)) (s : Side) :
    M.exitArcPos 0 i s = (C.disk i).arcPos s (C.pos (tag i.succ s)) := by
  simp [exitArcPos]

theorem continuousAt_alignedArcPos (i : Fin (n + 1)) (k : Fin (n + 2)) (s : Side)
    (hon : C.pos (tag k s) ∈ (C.disk i).circle) :
    ContinuousAt (fun t => (M.alignedDisk t i).arcPos s (M.alignedPos t (tag k s))) 0 := by
  refine Disk.continuousAt_arcPos s (M.continuousAt_alignedCenter i)
    (M.continuousAt_alignedPos _) ?_ ?_ ?_
  · simpa using C.abs_y_center_lt_radius i
  · simpa using hon
  · simpa using C.tag_height_nonneg k s

theorem continuousAt_entranceArcPos (i : Fin (n + 1)) (s : Side) :
    ContinuousAt (fun t => M.entranceArcPos t i s) 0 :=
  M.continuousAt_alignedArcPos i _ s (C.entrance_on i s)

theorem continuousAt_exitArcPos (i : Fin (n + 1)) (s : Side) :
    ContinuousAt (fun t => M.exitArcPos t i s) 0 :=
  M.continuousAt_alignedArcPos i _ s (C.exit_on i s)

theorem eventually_strict_order :
    ∀ᶠ t in 𝓝 0, ∀ i s, 0 < C.rail i s → M.entranceArcPos t i s < M.exitArcPos t i s := by
  simp only [eventually_all]
  intro i s hp
  exact (M.continuousAt_entranceArcPos i s).eventually_lt (M.continuousAt_exitArcPos i s)
    (by simpa using (C.rail_pos_iff i s).mp hp)

def RespectsTies (t : T) : Prop :=
  ∀ i s, C.rail i s = 0 →
    M.pos t (tag i.castSucc s) = M.pos t (tag i.succ s) ∨
    M.entranceArcPos t i s < M.exitArcPos t i s

theorem respectsTies_zero : M.RespectsTies 0 := by
  intro i s hz
  exact Or.inl (by simpa using (C.rail_eq_zero_iff i s).mp hz)

theorem eventually_rail_order :
    ∀ᶠ t in 𝓝 0, M.RespectsTies t → ∀ i s, M.entranceArcPos t i s ≤ M.exitArcPos t i s := by
  filter_upwards [M.eventually_strict_order] with t hp ht i s
  rcases (C.rail_nonneg i s).eq_or_lt with hz | hpos
  · rcases ht i s hz.symm with he | hlt
    · exact le_of_eq (congrArg ((M.alignedDisk t i).arcPos s)
        ((M.alignedPos_eq_iff t _ _).mpr he))
    · exact hlt.le
  · exact (hp i s hpos).le

structure Admissible (t : T) : Prop extends M.Crossings t where
  ordered : ∀ i s, M.entranceArcPos t i s ≤ M.exitArcPos t i s

theorem eventually_admissible :
    ∀ᶠ t in 𝓝 0, M.Incident t → M.RespectsTies t → M.Admissible t := by
  filter_upwards [M.eventually_crossings, M.eventually_rail_order] with t hc ho hi ht
  exact ⟨hc hi, ho ht⟩

theorem admissible_zero : M.Admissible 0 :=
  M.eventually_admissible.self_of_nhds M.incident_zero M.respectsTies_zero

variable {t : T}

def chain (h : M.Admissible t) : DiskChain n where
  disk := M.alignedDisk t
  pos := M.alignedPos t
  contact := M.alignedContact t
  start := M.aligned_start t
  finish := M.aligned_finish t
  axis := h.axis
  source_on := h.source_on
  sink_on := h.sink_on
  crossing := h.crossing
  straddle := h.straddle
  contact_mem := h.contact_mem
  centers := h.centers
  contacts := h.contacts
  ordered := h.ordered

variable (h : M.Admissible t)

@[simp] theorem chain_disk : (M.chain h).disk = M.alignedDisk t := rfl
@[simp] theorem chain_pos : (M.chain h).pos = M.alignedPos t := rfl
@[simp] theorem chain_contact : (M.chain h).contact = M.alignedContact t := rfl

@[simp] theorem chain_L : (M.chain h).L = M.span t :=
  M.dist_alignedPos t .source .sink

@[simp] theorem chain_g (k : Fin (n + 2)) :
    (M.chain h).g k = dist (M.pos t (tag k upper)) (M.pos t (tag k lower)) :=
  M.dist_alignedPos t _ _

theorem chain_rail (i : Fin (n + 1)) (s : Side) :
    (M.chain h).rail i s =
      (M.disk t i).radius * (M.exitArcPos t i s - M.entranceArcPos t i s) := rfl

theorem chain_rail_eq_zero_iff (i : Fin (n + 1)) (s : Side) :
    (M.chain h).rail i s = 0 ↔ M.pos t (tag i.castSucc s) = M.pos t (tag i.succ s) := by
  rw [rail_eq_zero_iff, M.chain_pos, M.alignedPos_eq_iff]

@[simp] theorem chain_zero (h₀ : M.Admissible 0) : M.chain h₀ = C :=
  eq_of_disk_pos_eq (funext M.alignedDisk_zero) (funext M.alignedPos_zero)

theorem Admissible.incident {M : C.Motion T} (ha : M.Admissible t) : M.Incident t := by
  intro i s
  exact ⟨(M.alignedPos_mem_circle t _ i).mp ((M.chain ha).entrance_on i s),
    (M.alignedPos_mem_circle t _ i).mp ((M.chain ha).exit_on i s)⟩

def weight (t : T) : Edge n → ℝ
  | .rail i s => (M.disk t i).radius * (M.exitArcPos t i s - M.entranceArcPos t i s)
  | .rung j => dist (M.pos t (.gate j upper)) (M.pos t (.gate j lower))

@[simp] theorem chain_weight : (M.chain h).weight = M.weight t := by
  funext e
  cases e with
  | rail i s => exact M.chain_rail h i s
  | rung j => simp only [DiskChain.weight, M.chain_g, tag_gate, weight]

@[simp] theorem weight_zero : M.weight 0 = C.weight := by
  rw [← M.chain_weight M.admissible_zero, M.chain_zero]

variable {l : Filter T}

theorem tendsto_radius (hl : l ≤ 𝓝 0) (hi : ∀ᶠ t in l, M.Incident t) (i : Fin (n + 1)) :
    Tendsto (fun t => (M.disk t i).radius) l (𝓝 (C.disk i).radius) := by
  have hd := (Tendsto.dist (M.continuousAt_pos (tag i.castSucc upper))
    (M.continuousAt_center i)).mono_left hl
  simp only [M.pos_zero, M.disk_zero, ((C.disk i).mem_circle _).mp (C.entrance_on i upper)] at hd
  exact hd.congr' (hi.mono fun t ht => ((M.disk t i).mem_circle _).mp (ht i upper).1)

theorem tendsto_weight (hl : l ≤ 𝓝 0) (hi : ∀ᶠ t in l, M.Incident t) :
    Tendsto M.weight l (𝓝 C.weight) := by
  refine tendsto_pi_nhds.mpr fun e => ?_
  cases e with
  | rail i s =>
    have ha := (Tendsto.sub (M.continuousAt_exitArcPos i s)
      (M.continuousAt_entranceArcPos i s)).mono_left hl
    simp only [M.exitArcPos_zero, M.entranceArcPos_zero] at ha
    exact (M.tendsto_radius hl hi i).mul ha
  | rung j =>
    have hg := (Tendsto.dist (M.continuousAt_pos (.gate j upper))
      (M.continuousAt_pos (.gate j lower))).mono_left hl
    simpa only [weight, DiskChain.weight, g, tag_gate, M.pos_zero] using hg

end Motion
end DiskChain
end DelaunayStretch
