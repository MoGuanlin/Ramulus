module

public import DelaunayChains.SaturatedGates.CenterLine

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side

def raiseCenter (o : Pt) (s : ℝ) : Pt := o + s • !₂[0, 1]

@[simp] theorem raiseCenter_zero (o : Pt) : raiseCenter o 0 = o := by simp [raiseCenter]

@[simp] theorem x_raiseCenter (o : Pt) (s : ℝ) : x (raiseCenter o s) = x o := by
  change x o + s * 0 = x o
  simp

@[simp] theorem y_raiseCenter (o : Pt) (s : ℝ) : y (raiseCenter o s) = y o + s := by
  change y o + s * 1 = y o + s
  rw [mul_one]

theorem continuous_raiseCenter (o : Pt) : Continuous (raiseCenter o) := by
  unfold raiseCenter
  fun_prop

def leftExitTurn (u v : Pt) (s : ℝ) : ℝ :=
  2 * (centerAngle u (raiseCenter v s) - centerAngle u v)

def rightEntranceTurn (u v : Pt) (s : ℝ) : ℝ :=
  2 * (centerAngle (raiseCenter u s) v - centerAngle u v)

@[simp] theorem leftExitTurn_zero (u v : Pt) : leftExitTurn u v 0 = 0 := by
  simp [leftExitTurn]

@[simp] theorem rightEntranceTurn_zero (u v : Pt) : rightEntranceTurn u v 0 = 0 := by
  simp [rightEntranceTurn]

section Turns

variable {u v : Pt} {s : ℝ}

theorem continuous_leftExitTurn (hx : x u < x v) : Continuous (leftExitTurn u v) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h := tendsto_centerAngle (tendsto_const_nhds (x := u))
    ((continuous_raiseCenter v).tendsto t) (by simpa using hx)
  exact (h.sub_const _).const_mul 2

theorem continuous_rightEntranceTurn (hx : x u < x v) : Continuous (rightEntranceTurn u v) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h := tendsto_centerAngle ((continuous_raiseCenter u).tendsto t)
    (tendsto_const_nhds (x := v)) (by simpa using hx)
  exact (h.sub_const _).const_mul 2

theorem leftExitTurn_pos (hx : x u < x v) (hs : 0 < s) : 0 < leftExitTurn u v s := by
  have hx' : x u < x (raiseCenter v s) := by simpa using hx
  apply mul_pos zero_lt_two
  apply sub_pos.mpr
  rw [← Real.strictMonoOn_tan.lt_iff_lt (centerAngle_mem hx) (centerAngle_mem hx'),
    tan_centerAngle, tan_centerAngle, x_raiseCenter, y_raiseCenter,
    div_lt_div_iff_of_pos_right (sub_pos.mpr hx), sub_lt_sub_iff_right]
  exact lt_add_of_pos_right _ hs

theorem rightEntranceTurn_neg (hx : x u < x v) (hs : 0 < s) : rightEntranceTurn u v s < 0 := by
  have hx' : x (raiseCenter u s) < x v := by simpa using hx
  apply mul_neg_of_pos_of_neg zero_lt_two
  apply sub_neg.mpr
  rw [← Real.strictMonoOn_tan.lt_iff_lt (centerAngle_mem hx') (centerAngle_mem hx),
    tan_centerAngle, tan_centerAngle, x_raiseCenter, y_raiseCenter,
    div_lt_div_iff_of_pos_right (sub_pos.mpr hx), sub_lt_sub_iff_left]
  exact lt_add_of_pos_right _ hs

theorem tendsto_leftExitTurn (hx : x u < x v) :
    Tendsto (leftExitTurn u v) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun _ => leftExitTurn_pos hx⟩
  simpa only [leftExitTurn_zero] using
    ((continuous_leftExitTurn hx).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

theorem tendsto_rightEntranceTurn (hx : x u < x v) :
    Tendsto (rightEntranceTurn u v) (𝓝[>] 0) (𝓝[<] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,
    eventually_mem_nhdsWithin.mono fun _ => rightEntranceTurn_neg hx⟩
  simpa only [rightEntranceTurn_zero] using
    ((continuous_rightEntranceTurn hx).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

end Turns

def diskThrough (O : Disk) (a p : Pt) : Disk where
  center := p
  radius := if 0 < dist a p then dist a p else O.radius
  radius_pos := by split <;> first | assumption | exact O.radius_pos

theorem diskThrough_spec {α : Type*} {l : Filter α} {O : Disk} {a : Pt} {p : α → Pt}
    (ha : a ∈ O.circle) (hp : Tendsto p l (𝓝 O.center)) :
    DiskTendsto (fun t => diskThrough O a (p t)) l O ∧
      ∀ᶠ t in l, a ∈ (diskThrough O a (p t)).circle := by
  have hd := (tendsto_const_nhds (x := a)).dist hp
  rw [(O.mem_circle a).mp ha] at hd
  have he : ∀ᶠ t in l, dist a (p t) = (diskThrough O a (p t)).radius := by
    filter_upwards [hd.eventually (lt_mem_nhds O.radius_pos)] with t ht
    exact (ite_eq_left ht).symm
  exact ⟨⟨hp, hd.congr' he⟩, he.mono fun t ht => (Disk.mem_circle _ _).mpr ht⟩

variable {n : ℕ} (C : DiskChain n)

def raisedDisk (i : Fin (n + 1)) (s : ℝ) : Disk :=
  diskThrough (C.disk i) (C.pos (tag i.castSucc upper)) (raiseCenter (C.disk i).center s)

@[simp] theorem raisedDisk_center (i : Fin (n + 1)) (s : ℝ) :
    (raisedDisk C i s).center = raiseCenter (C.disk i).center s := rfl

@[simp] theorem raisedDisk_zero (i : Fin (n + 1)) : raisedDisk C i 0 = C.disk i := by
  have ha := ((C.disk i).mem_circle _).mp (C.entrance_on i upper)
  simp [raisedDisk, diskThrough, ha, (C.disk i).radius_pos]

theorem raisedDisk_spec (i : Fin (n + 1)) :
    DiskTendsto (raisedDisk C i) (𝓝 0) (C.disk i) ∧
      ∀ᶠ s in 𝓝 0, C.pos (tag i.castSucc upper) ∈ (raisedDisk C i s).circle := by
  apply diskThrough_spec (C.entrance_on i upper)
  simpa only [raiseCenter_zero] using (continuous_raiseCenter (C.disk i).center).tendsto 0

theorem eventually_raised_left_gate (j : Fin n) :
    let L := C.disk j.castSucc
    let O := C.disk j.succ
    ∀ᶠ s in 𝓝 0, circlePoint L (raisedDisk C j.succ s) upper = C.pos (.gate j upper) ∧
      circlePoint L (raisedDisk C j.succ s) lower =
        rotateAt L.center (leftExitTurn L.center O.center s) (C.pos (.gate j lower)) := by
  obtain ⟨hd, ha⟩ := raisedDisk_spec C j.succ
  rw [Fin.castSucc_succ, tag_gate] at ha
  have hl : DiskTendsto (fun _ : ℝ => C.disk j.castSucc) (𝓝 0) (C.disk j.castSucc) :=
    ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  have h := (gate_transverse C j).eventually_rotate_of_fixed_apex hl hd (.inl rfl)
    (Eventually.of_forall fun _ => .inl rfl) (by
      rw [circlePoint_initial]
      exact ha.mono fun _ ht => ⟨(C.gate_on j upper).1, ht⟩)
  rw [circlePoint_initial, circlePoint_initial] at h
  exact h

theorem Wedge.eventually_raised_right_gate {C : DiskChain n} {j : Fin n}
    (hw : Wedge C j.castSucc upper) :
    let O := C.disk j.castSucc
    let R := C.disk j.succ
    ∀ᶠ s in 𝓝 0, circlePoint (raisedDisk C j.castSucc s) R upper = C.pos (.gate j upper) ∧
      circlePoint (raisedDisk C j.castSucc s) R lower =
        rotateAt R.center (rightEntranceTurn O.center R.center s) (C.pos (.gate j lower)) := by
  obtain ⟨hd, ha⟩ := raisedDisk_spec C j.castSucc
  rw [hw.apex_eq, tag_gate] at ha
  have hr : DiskTendsto (fun _ : ℝ => C.disk j.succ) (𝓝 0) (C.disk j.succ) :=
    ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  have h := (gate_transverse C j).eventually_rotate_of_fixed_apex hd hr (.inr rfl)
    (Eventually.of_forall fun _ => .inr rfl) (by
      rw [circlePoint_initial]
      exact ha.mono fun _ ht => ⟨ht, (C.gate_on j upper).2⟩)
  rw [circlePoint_initial, circlePoint_initial] at h
  exact h

end DelaunayChains.SaturatedGates
