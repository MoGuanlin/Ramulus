import DelaunayDirect.MinimalFailure.NormalizedExcess
import DelaunayDirect.MinimalFailure.Variations

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Heights Filter
open scoped Topology
noncomputable section

namespace Variations

def Middle (s : PhysState) : Prop :=
  0 < s.t ∧ s.t < π ∧ cos (s.φ + s.t) < s.h ∧ s.h < cos (s.φ - s.t)

theorem isOpen_middle : IsOpen {a : Point | Middle (decode a).2} := by
  simp only [Middle, decode, Set.ofPred_and]
  repeat' apply IsOpen.inter
  all_goals apply isOpen_lt <;> fun_prop

structure OpenBounds (p : List Bool) (r : Row p) : Prop where
  weight : ∀ i, 0 < (r i).1
  orient : ∀ i, (r i).2.1 ∈ Set.Ioo 0 π
  middle : ∀ i, i ≠ 0 → i ≠ Fin.last p.length → Middle (decode (r i)).2
  decrease : ∀ i : Fin p.length, p[i] = true → (r i.succ).2.2.1 < (r i.castSucc).2.2.1
  order : ∀ i : Fin p.length, p[i] = false → (r i.castSucc).2.2.1 < (r i.succ).2.2.1

structure Feasible (p : List Bool) (r : Row p) : Prop extends OpenBounds p r where
  entry : (start r).2.IsEntry
  exit : (finish r).2.IsExit
  interior : ∀ i, i ≠ 0 → i ≠ Fin.last p.length → (decode (r i)).2.IsInterior
  path : Runs (start r) (moves p r) (finish r)
  valid : ∀ m ∈ moves p r, m.IsValid

variable {p : List Bool} {u r : Row p} {v : Input p}

theorem Feasible.word (h : Feasible p r) : ScaledWord (start r) (moves p r) (finish r) :=
  ⟨h.path.scaled, h.entry.2.2.1, h.exit.2.2.1⟩

theorem Feasible.composable (h : Feasible p r) : IsComposable (moves p r) :=
  h.path.composable h.word.nonempty h.valid

theorem assemble (p : List Bool) (r : Row p)
    (ok : ∀ i : Fin p.length, let m := step p[i] (r i.castSucc) (r i.succ)
      m.IsValid ∧ dst m = decode (r i.succ)) :
    Runs (start r) (moves p r) (finish r) ∧ ∀ m ∈ moves p r, m.IsValid := by
  induction p with
  | nil => exact ⟨rfl, by simp [moves]⟩
  | cons k p ih =>
    have head : (step k (r 0) (Fin.tail r 0)).IsValid ∧
        dst (step k (r 0) (Fin.tail r 0)) = start (Fin.tail r) := ok 0
    obtain ⟨path, valid⟩ := ih (Fin.tail r) (fun i => ok i.succ)
    rw [moves]
    refine ⟨⟨(src_step ..).symm, closed_of_valid head.1, ?_⟩,
      List.forall_mem_cons.mpr ⟨head.1, valid⟩⟩
    rw [head.2]
    exact path

theorem Allowed.states (hv : Allowed v) (hx : 0 < X (start (v.raw u)) (moves p (v.raw u))
    (finish (v.raw u))) (ho : OpenBounds p (reconstruct p (v.raw u))) :
    let r := reconstruct p (v.raw u)
    (start r).2.IsEntry ∧ (finish r).2.IsExit ∧
      ∀ i, i ≠ 0 → i ≠ Fin.last p.length → (decode (r i)).2.IsInterior := by
  obtain ⟨ha, hc⟩ := Heights.apices hx (ho.weight 0) (ho.weight (Fin.last p.length))
  have he := ho.orient 0
  have hf := ho.orient (Fin.last p.length)
  refine ⟨⟨he.1, he.2, hv.entry, ?_, ha⟩, ⟨hf.1, hf.2, hv.exit, ?_, hc⟩, ?_⟩
  · change v.ratio 0 * sin (v.t 0) = 0
    rw [hv.entry, sin_pi, mul_zero]
  · change v.ratio (Fin.last p.length) * sin (v.t (Fin.last p.length)) = 0
    rw [hv.exit, sin_zero, mul_zero]
  · intro i hi hj
    obtain ⟨ht, ht', lo, up⟩ := ho.middle i hi hj
    have hs : 0 < sin (v.t i) := sin_pos_of_pos_of_lt_pi ht ht'
    refine ⟨(ho.orient i).1, (ho.orient i).2, ht, ht', ?_, lo, up⟩
    change |v.ratio i * sin (v.t i)| ≤ sin (v.t i)
    rw [abs_mul, abs_of_pos hs]
    exact mul_le_of_le_one_left hs.le (hv.bound i)

theorem Allowed.feasible (hv : Allowed v) (hx : 0 < X (start (v.raw u)) (moves p (v.raw u))
    (finish (v.raw u))) (ho : OpenBounds p (reconstruct p (v.raw u))) :
    Feasible p (reconstruct p (v.raw u)) := by
  let r := reconstruct p (v.raw u)
  obtain ⟨ha, hc, mid⟩ := hv.states hx ho
  have phys (i) : (decode (r i)).2.IsPhysical := by
    by_cases hi : i = 0
    · subst i; exact .inl ha
    by_cases hj : i = Fin.last p.length
    · subst i; exact .inr (.inl hc)
    exact .inr (.inr (mid i hi hj))
  suffices Runs (start r) (moves p r) (finish r) ∧ ∀ m ∈ moves p r, m.IsValid from
    ⟨ho, ha, hc, mid, this.1, this.2⟩
  apply assemble
  intro i
  cases hk : p[i] with
  | true =>
    obtain ⟨hw, hp⟩ := v.face u i hk
    obtain ⟨hh, hd⟩ := reconstruct_face p (v.raw u) i hk hw
    refine ⟨⟨ho.weight _, phys _, phys _, hh, ?_⟩, Prod.ext hw rfl⟩
    exact (congrArg abs (hd.trans hp)).le.trans (hv.guard i hk)
  | false =>
    have ht : (decode (r i.castSucc)).2.t < (decode (r i.succ)).2.t := ho.order i hk
    have hi : i.castSucc ≠ 0 := by
      intro e
      rw [e, show (decode (r 0)).2.t = π from hv.entry] at ht
      exact (ClosedState.of_physical (phys i.succ)).tπ.not_gt ht
    have hj : i.succ ≠ Fin.last p.length := by
      intro e
      rw [e, show (decode (r (Fin.last p.length))).2.t = 0 from hv.exit] at ht
      exact (ClosedState.of_physical (phys i.castSucc)).t₀.not_gt ht
    have hs := mid i.castSucc hi i.castSucc_ne_last
    have hd := mid i.succ i.succ_ne_zero hj
    have ht' : 0 < sin (v.t i.succ) := sin_pos_of_pos_of_lt_pi hd.2.2.1 hd.2.2.2.1
    obtain ⟨hφ, hw, he⟩ := hv.trial u i hk ht'
    obtain ⟨eq, rest⟩ := reconstruct_trial p (v.raw u) i hk (ho.weight _) (ho.weight _) hφ hw he
    exact ⟨⟨ho.weight _, ho.weight _, hs, hd, eq, ht.le, rest⟩, rfl⟩

def objective (V δ : ℝ) (p : List Bool) (r : Row p) : ℝ :=
  let ds := directions (start r) (moves p r) (finish r)
  totalFaceGain (moves p r) - V * √(moment sin ds ^ 2 + moment cos ds ^ 2) -
    δ * S (start r) (moves p r) (finish r)

theorem objective_eq (V δ : ℝ) (hx : 0 < X (start r) (moves p r) (finish r)) :
    let d := reconstruct p r
    objective V δ p r = freeObjective V δ (start d) (moves p d) (finish d) := by
  dsimp only [freeObjective, E, X, S, objective]
  rw [reconstruct_gain, reconstruct_directions, Rotation.sin_restore hx, Rotation.scale_restore]

end Variations
open Variations

variable {V : ℝ} {p : List Bool} {u : Row p} {T : Type*} {F : Filter T}

theorem ProjectedMaximum.open_near (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
    {r : T → Row p} (hr : Tendsto r F (𝓝 u)) : ∀ᶠ a in F, OpenBounds p (r a) := by
  have pos : ∀ᶠ a in F, ∀ i, 0 < (r a i).1 :=
    eventually_all.mpr fun i => (hr.apply_nhds i).fst_nhds.eventually_const_lt (h.cut_weight_pos i)
  have orient : ∀ᶠ a in F, ∀ i, (r a i).2.1 ∈ Set.Ioo 0 π := by
    refine eventually_all.mpr fun i => (hr.apply_nhds i).snd_nhds.fst_nhds.eventually_mem
      (isOpen_Ioo.mem_nhds ?_)
    by_cases hi : i = 0
    · subst i; exact ⟨h.isEntry.1, h.isEntry.2.1⟩
    by_cases hj : i = Fin.last p.length
    · subst i; exact ⟨h.isExit.1, h.isExit.2.1⟩
    have hs := h.interior_at i hi hj
    exact ⟨hs.1, hs.2.1⟩
  have mid : ∀ᶠ a in F, ∀ i, i ≠ 0 → i ≠ Fin.last p.length → Middle (decode (r a i)).2 := by
    refine eventually_all.mpr fun i => eventually_imp_distrib_left.mpr fun hi =>
      eventually_imp_distrib_left.mpr fun hj => ?_
    obtain ⟨_, _, ht, ht', _, lo, up⟩ := h.interior_at i hi hj
    exact (hr.apply_nhds i).eventually_mem (isOpen_middle.mem_nhds ⟨ht, ht', lo, up⟩)
  have lim (j) := (hr.apply_nhds j).snd_nhds.snd_nhds.fst_nhds
  have decrease : ∀ᶠ a in F, ∀ i : Fin p.length, p[i] = true →
      (r a i.succ).2.2.1 < (r a i.castSucc).2.2.1 := by
    refine eventually_all.mpr fun i => eventually_imp_distrib_left.mpr fun hk => ?_
    have hm := (step_at h.path i).1
    rw [hk, step] at hm
    exact (lim i.succ).eventually_lt (lim i.castSucc) (h.face_strict hm)
  have order : ∀ᶠ a in F, ∀ i : Fin p.length, p[i] = false →
      (r a i.castSucc).2.2.1 < (r a i.succ).2.2.1 := by
    refine eventually_all.mpr fun i => eventually_imp_distrib_left.mpr fun hk => ?_
    have hm := (step_at h.path i).1
    rw [hk, step] at hm
    exact (lim i.castSucc).eventually_lt (lim i.succ) (h.shortest.trial_strict hm)
  filter_upwards [pos, orient, mid, decrease, order] with a hw hφ hi hf ht
  exact ⟨hw, hφ, hi, hf, ht⟩

theorem ProjectedMaximum.local_comparison
    (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (hV : 159 / 100 ≤ V)
    {v : T → Input p} (hv : Approaches v F u) (ha : ∀ᶠ a in F, Allowed (v a)) :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    objective V δ p u = 0 ∧ ∀ᶠ a in F,
      Feasible p (reconstruct p ((v a).raw u)) ∧ objective V δ p ((v a).raw u) ≤ 0 := by
  intro δ
  obtain ⟨_, _, hz, bound⟩ := h.free_scale hV
  constructor
  · rw [objective_eq V δ h.rotation_base.1, h.heights_base]
    exact hz
  have hr := h.raw_limit hv
  have hx := ((continuous_X p).tendsto u).comp hr
  filter_upwards [ha, hx.eventually_const_lt h.rotation_base.1,
    h.open_near (h.heights_limit hr)] with a ok pos ho
  have feasible := ok.feasible pos ho
  refine ⟨feasible, ?_⟩
  rw [objective_eq V δ pos]
  exact bound feasible.word (moves_pattern ..)

theorem ProjectedMaximum.variation_max
    (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (hV : 159 / 100 ≤ V)
    {v : T → Input p} {a₀ : T} (h₀ : v a₀ = base p u) (hv : Approaches v F u)
    (ha : ∀ᶠ a in F, Allowed (v a)) :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    IsMaxFilter (fun a => objective V δ p ((v a).raw u)) F a₀ := by
  intro δ
  obtain ⟨hz, hc⟩ := h.local_comparison hV hv ha
  apply hc.mono
  intro a hcomp
  change objective V δ p ((v a).raw u) ≤ objective V δ p ((v a₀).raw u)
  rw [h₀, h.raw_base, hz]
  exact hcomp.2

end
end DelaunayDirect.MinimalFailure
