module

public import DelaunayChains.MaximalChain.GateSides
public import DelaunayChains.MaximalChain.StripPolyline

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side Set
open scoped InnerProductSpace

variable {n : ℕ} {p q k : Fin (n + 2)} {j : Fin n} {C : DiskChain n} {s t : Side}
  {v : Fin (n + 2) → Pt} {z : Pt}

def incidentLength (v : Fin (n + 2) → Pt) (j : Fin n) (z : Pt) : ℝ :=
  dist (v j.castSucc.castSucc) z + dist z (v j.succ.succ)

theorem update_stripVisits (hv : v ∈ stripVisits p q C s t) (hk : k ∈ Ioo p q)
    (hz : z ∈ C.G k) : Function.update v k z ∈ stripVisits p q C s t := by
  refine ⟨fun i => ?_, (Function.update_of_ne hk.1.ne _ _).trans hv.2.1,
    (Function.update_of_ne hk.2.ne' _ _).trans hv.2.2⟩
  by_cases hi : i = k
  · subst i
    rwa [Function.update_self]
  rw [Function.update_of_ne hi]
  exact hv.1 i

private theorem stripLength_at_gate (hj : j.castSucc.succ ∈ Ioo p q)
    (v : Fin (n + 2) → Pt) :
    stripLength p q v = stripLength p j.castSucc.castSucc v +
      (incidentLength v j (v j.castSucc.succ) + stripLength j.succ.succ q v) := by
  have hl : p ≤ j.castSucc.castSucc :=
    (p.succ_le_or_le_castSucc j.castSucc).resolve_left hj.1.not_ge
  have hr : j.succ.succ ≤ q :=
    (q.succ_le_or_le_castSucc j.succ).resolve_right hj.2.not_ge
  have ha := j.castSucc.castSucc_lt_succ
  have hb := Fin.strictMono_succ j.castSucc_lt_succ
  rw [stripLength_split hl (ha.trans hj.2).le, stripLength_split (ha.trans hb).le hr,
    stripLength_split ha.le hb.le, stripLength_one, ← Fin.castSucc_succ j, stripLength_one]
  rfl

theorem stripLength_update_sub (hj : j.castSucc.succ ∈ Ioo p q)
    (v : Fin (n + 2) → Pt) (z : Pt) :
    stripLength p q (Function.update v j.castSucc.succ z) - stripLength p q v =
      incidentLength v j z - incidentLength v j (v j.castSucc.succ) := by
  have ha := j.castSucc.castSucc_lt_succ
  have hb := Fin.strictMono_succ j.castSucc_lt_succ
  have hl : EqOn (Function.update v j.castSucc.succ z) v (Icc p j.castSucc.castSucc) :=
    fun _ hi => Function.update_of_ne (hi.2.trans_lt ha).ne _ _
  have hr : EqOn (Function.update v j.castSucc.succ z) v (Icc j.succ.succ q) :=
    fun _ hi => Function.update_of_ne (hb.trans_le hi.1).ne' _ _
  rw [stripLength_at_gate hj, stripLength_at_gate hj v, stripLength_congr _ _ hl,
    stripLength_congr _ _ hr, add_sub_add_left_eq_sub, add_sub_add_right_eq_sub,
    Function.update_self]
  simp only [incidentLength, Function.update_of_ne ha.ne, Function.update_of_ne hb.ne']

theorem incidentLength_isMinOn (hv : v ∈ stripVisits p q C s t)
    (hmin : stripLength p q v = stripMin p q C s t) (hj : j.castSucc.succ ∈ Ioo p q) :
    IsMinOn (incidentLength v j) (C.G j.castSucc.succ) (v j.castSucc.succ) := by
  refine isMinOn_iff.mpr fun z hz => ?_
  rw [← sub_nonneg, ← stripLength_update_sub hj, hmin]
  exact sub_nonneg.mpr (stripMin_le (hj.1.trans hj.2) (update_stripVisits hv hj hz))

def HasEndpointMin (p q : Fin (n + 2)) (C : DiskChain n) (s t : Side) : Prop :=
  ∃ v ∈ stripVisits p q C s t, stripLength p q v = stripMin p q C s t ∧
    ∃ k ∈ Ioo p q, ∃ r, v k = C.pos (tag k r)

theorem hasEndpointMin_of_neighbor (hv : v ∈ stripVisits p q C s t)
    (hmin : stripLength p q v = stripMin p q C s t) (hj : j.castSucc.succ ∈ Ioo p q)
    {r : Side} (he : v j.castSucc.castSucc = C.pos (.gate j r) ∨
      v j.succ.succ = C.pos (.gate j r)) : HasEndpointMin p q C s t := by
  have hz : C.pos (.gate j r) ∈ C.G j.castSucc.succ := by
    simpa only [tag_gate] using tag_mem_G C j.castSucc.succ r
  have hw := update_stripVisits hv hj hz
  refine ⟨_, hw, le_antisymm ?_ (stripMin_le (hj.1.trans hj.2) hw),
    _, hj, r, by rw [Function.update_self, tag_gate]⟩
  rw [← hmin, ← sub_nonpos, stripLength_update_sub hj, sub_nonpos]
  rcases he with he | he <;> rw [← he] <;>
    simp only [incidentLength, dist_self, zero_add, add_zero] <;> exact dist_triangle ..

structure InteriorStripMin (p q : Fin (n + 2)) (C : DiskChain n) (s t : Side)
    (v : Fin (n + 2) → Pt) : Prop where
  visits : v ∈ stripVisits p q C s t
  length_eq : stripLength p q v = stripMin p q C s t
  interior : ∀ k ∈ Ioo p q, v k ∈ openSegment ℝ (C.pos (tag k upper)) (C.pos (tag k lower))
  sides : ∀ j : Fin n, j.castSucc.succ ∈ Ioo p q →
    gateSide C j (v j.castSucc.castSucc) < 0 ∧ 0 < gateSide C j (v j.succ.succ)

theorem interiorStripMin_of_no_endpoint (hno : ¬ HasEndpointMin p q C s t)
    (hv : v ∈ stripVisits p q C s t) (hmin : stripLength p q v = stripMin p q C s t) :
    InteriorStripMin p q C s t v := by
  have hopen (k) (hk : k ∈ Ioo p q) :
      v k ∈ openSegment ℝ (C.pos (tag k upper)) (C.pos (tag k lower)) := by
    have hne (r) : C.pos (tag k r) ≠ v k :=
      fun he => hno ⟨v, hv, hmin, k, hk, r, he.symm⟩
    exact mem_openSegment_of_ne_left_right (hne upper) (hne lower) (hv.1 k)
  refine ⟨hv, hmin, hopen, fun j hj => ?_⟩
  obtain ⟨hl, hr⟩ := neighboring_gates C j
  have ha := j.castSucc.castSucc_lt_succ
  have hb := Fin.strictMono_succ j.castSucc_lt_succ
  constructor
  · rcases ((p.succ_le_or_le_castSucc j.castSucc).resolve_left hj.1.not_ge).eq_or_lt with hp | hp
    · refine lt_of_le_of_ne (hl.1 _ (hv.1 _)) fun hz => hno ?_
      have he : v j.castSucc.castSucc = C.pos (tag j.castSucc.castSucc s) := hp ▸ hv.2.1
      rw [he] at hz
      exact hasEndpointMin_of_neighbor hv hmin hj (Or.inl (he.trans
        (gateSide_zero_on_arc C j _ (Or.inl rfl) s (C.entrance_on _ s) (tag_height C _ s) hz)))
    exact hl.2 _ (hopen _ ⟨hp, ha.trans hj.2⟩)
  · rcases ((q.succ_le_or_le_castSucc j.succ).resolve_right hj.2.not_ge).eq_or_lt with hq | hq
    · refine lt_of_le_of_ne (neg_nonpos.mp (hr.1 _ (hv.1 _))) fun hz => hno ?_
      have he : v j.succ.succ = C.pos (tag j.succ.succ t) := hq.symm ▸ hv.2.2
      rw [he] at hz
      exact hasEndpointMin_of_neighbor hv hmin hj (Or.inr (he.trans
        (gateSide_zero_on_arc C j _ (Or.inr rfl) t (C.exit_on _ t) (tag_height C _ t) hz.symm)))
    exact neg_neg_iff_pos.mp (hr.2 _ (hopen _ ⟨hj.1.trans hb, hq⟩))

theorem exists_interiorStripMin (hpq : p < q) (hno : ¬ HasEndpointMin p q C s t) :
    ∃ v, InteriorStripMin p q C s t v := by
  obtain ⟨v, hv, hmin⟩ := exists_stripMin p q C s t hpq
  exact ⟨v, interiorStripMin_of_no_endpoint hno hv hmin⟩

def visitStep (v : Fin (n + 2) → Pt) (i : Fin (n + 1)) : Pt := v i.succ - v i.castSucc

theorem gateSide_sub (C : DiskChain n) (j : Fin n) (a b : Pt) :
    gateSide C j a - gateSide C j b =
      2 * ⟪(C.disk j.succ).center - (C.disk j.castSucc).center, a - b⟫_ℝ :=
  ((gateSide C j).linear_apply_vsub a b).symm

theorem InteriorStripMin.forward (h : InteriorStripMin p q C s t v)
    (hj : j.castSucc.succ ∈ Ioo p q) :
    0 < ⟪(C.disk j.succ).center - (C.disk j.castSucc).center, visitStep v j.castSucc⟫_ℝ ∧
    0 < ⟪(C.disk j.succ).center - (C.disk j.castSucc).center, visitStep v j.succ⟫_ℝ := by
  have step {a b : Pt} (hab : gateSide C j a < gateSide C j b) :
      0 < ⟪(C.disk j.succ).center - (C.disk j.castSucc).center, b - a⟫_ℝ := by
    have hd := sub_pos.mpr hab
    rw [gateSide_sub] at hd
    exact (mul_pos_iff_of_pos_left zero_lt_two).mp hd
  obtain ⟨ha, hb⟩ := h.sides j hj
  have hz := gateSide_zero C j (h.visits.1 _)
  exact ⟨step (ha.trans_eq hz.symm), step (hz.trans_lt hb)⟩

theorem InteriorStripMin.visitStep_ne_zero (h : InteriorStripMin p q C s t v)
    (hk : 2 ≤ q.val - p.val) {i : Fin (n + 1)} (hi : i ∈ stripDisks p q) :
    visitStep v i ≠ 0 := by
  have nonzero {u w : Pt} (hu : 0 < ⟪u, w⟫_ℝ) : w ≠ 0 :=
    fun he => hu.ne' (by rw [he, inner_zero_right])
  obtain ⟨hpi, hiq⟩ := (mem_stripDisks p q i).mp hi
  rcases hiq.eq_or_lt with he | hlt
  · have hp : p < i.castSucc := by
      rw [← he, Fin.val_succ] at hk
      change p.val < i.val
      omega
    cases i using Fin.cases with
    | zero => exact (hp.not_ge (Fin.zero_le _)).elim
    | succ j =>
      have hj : j.castSucc.succ ∈ Ioo p q := ⟨hp, j.succ.castSucc_lt_succ.trans_eq he⟩
      exact nonzero (h.forward hj).2
  · cases i using Fin.lastCases with
    | last => exact (hlt.not_ge (Fin.le_last _)).elim
    | cast j =>
      have hj : j.castSucc.succ ∈ Ioo p q := ⟨hpi.trans_lt j.castSucc.castSucc_lt_succ, hlt⟩
      exact nonzero (h.forward hj).1

end DelaunayChains.MaximalChain
