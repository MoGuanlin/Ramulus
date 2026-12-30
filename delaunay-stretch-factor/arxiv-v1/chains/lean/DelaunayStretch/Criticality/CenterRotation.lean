module

public import DelaunayStretch.Criticality.RotationSpan

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Side
open scoped Topology

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (i : Fin (n + 1))

structure Motion.RotatesSuffix {C : DiskChain n} (M : C.Motion ℝ) (i : Fin (n + 1))
    (Q : Pt) : Prop where
  pos_before : ∀ t (a : Tag n), a.level ≤ i.castSucc → M.pos t a = C.pos a
  pos_after : ∀ t (a : Tag n), i.castSucc < a.level → M.pos t a = rotateAbout Q t (C.pos a)
  disk_before : ∀ t j, j < i → M.disk t j = C.disk j
  disk_after : ∀ t j, i < j → M.disk t j = (C.disk j).map (rotateAbout Q t)

def suffixRotation (Q : Pt) (D : ℝ → Disk) (h₀ : D 0 = C.disk i)
    (hc : ContinuousAt (fun t => (D t).center) 0) : C.Motion ℝ where
  pos t a := if a.level ≤ i.castSucc then C.pos a else rotateAbout Q t (C.pos a)
  disk t j := if j = i then D t else
    if j < i then C.disk j else (C.disk j).map (rotateAbout Q t)
  pos_zero a := by simp
  disk_zero j := by
    by_cases hj : j = i
    · subst j
      simp [h₀]
    · simp [hj, Disk.map]
  continuousAt_pos a := by
    by_cases ha : a.level ≤ i.castSucc
    · simp only [ite_eq_left ha]
      exact continuousAt_const
    · simp only [ite_eq_right ha]
      exact (contDiff_rotateAbout Q (C.pos a)).continuous.continuousAt
  continuousAt_center j := by
    rcases lt_trichotomy j i with hj | rfl | hj
    · simp only [ite_eq_right hj.ne, ite_eq_left hj]
      exact continuousAt_const
    · simpa using hc
    · simp only [ite_eq_right hj.ne', ite_eq_right hj.not_gt]
      exact (contDiff_rotateAbout Q (C.disk j).center).continuous.continuousAt

theorem suffixRotation_rotatesSuffix (Q : Pt) (D : ℝ → Disk) (h₀ : D 0 = C.disk i)
    (hc : ContinuousAt (fun t => (D t).center) 0) :
    (C.suffixRotation i Q D h₀ hc).RotatesSuffix i Q where
  pos_before _ _ ha := ite_eq_left ha
  pos_after _ _ ha := ite_eq_right ha.not_ge
  disk_before _ _ hj := by simp only [suffixRotation, ite_eq_right hj.ne, ite_eq_left hj]
  disk_after _ _ hj := by simp only [suffixRotation, ite_eq_right hj.ne', ite_eq_right hj.not_gt]

@[simp] theorem suffixRotation_disk_self (Q : Pt) (D : ℝ → Disk) (h₀ : D 0 = C.disk i)
    (hc : ContinuousAt (fun t => (D t).center) 0) (t : ℝ) :
    (C.suffixRotation i Q D h₀ hc).disk t i = D t := ite_eq_left rfl

namespace Motion.RotatesSuffix

variable {C : DiskChain n} {i : Fin (n + 1)} {M : C.Motion ℝ} {Q : Pt}
  (h : M.RotatesSuffix i Q)
include h

theorem source (t : ℝ) : M.pos t .source = C.pos .source :=
  h.pos_before t .source (Fin.zero_le _)

theorem sink (t : ℝ) : M.pos t .sink = rotateAbout Q t (C.pos .sink) :=
  h.pos_after t .sink i.castSucc_lt_last

theorem span (t : ℝ) : M.span t = C.rotationSpan Q t := by
  rw [Motion.span, h.source, h.sink, rotationSpan]

theorem fixed_gate (t : ℝ) {k : Fin (n + 2)} (hk : k ≤ i.castSucc) :
    M.MovesGate t k (AffineIsometryEquiv.refl ℝ Pt) :=
  fun s => h.pos_before t _ (by rwa [level_tag])

theorem rotated_gate (t : ℝ) {k : Fin (n + 2)} (hk : i.castSucc < k) :
    M.MovesGate t k (rotateAbout Q t) :=
  fun s => h.pos_after t _ (by rwa [level_tag])

theorem entrance (t : ℝ) (s : Side) :
    M.pos t (tag i.castSucc s) = C.pos (tag i.castSucc s) :=
  h.fixed_gate t le_rfl s

theorem exit (t : ℝ) (s : Side) :
    M.pos t (tag i.succ s) = rotateAbout Q t (C.pos (tag i.succ s)) :=
  h.rotated_gate t i.castSucc_lt_succ s

theorem rigidAt_before (t : ℝ) {j : Fin (n + 1)} (hj : j < i) :
    M.RigidAt t j (AffineIsometryEquiv.refl ℝ Pt) :=
  ⟨LinearEquiv.det_refl, h.disk_before t j hj,
    h.fixed_gate t (Fin.castSucc_le_castSucc_iff.mpr hj.le),
    h.fixed_gate t (Fin.succ_le_castSucc_iff.mpr hj)⟩

theorem rigidAt_after (t : ℝ) {j : Fin (n + 1)} (hj : i < j) :
    M.RigidAt t j (rotateAbout Q t) :=
  ⟨det_rotateAbout Q t, h.disk_after t j hj,
    h.rotated_gate t (Fin.castSucc_lt_castSucc_iff.mpr hj),
    h.rotated_gate t (Fin.castSucc_lt_succ_iff.mpr hj.le)⟩

theorem rigidExcept (t : ℝ) : M.RigidExcept t i := by
  intro j hj
  rcases hj.lt_or_gt with hlt | hgt
  · exact ⟨_, h.rigidAt_before t hlt⟩
  · exact ⟨_, h.rigidAt_after t hgt⟩

theorem chain_g {t : ℝ} (ha : M.Admissible t) (k : Fin (n + 2)) :
    (M.chain ha).g k = C.g k := by
  rcases le_or_gt k i.castSucc with hk | hk
  · exact (h.fixed_gate t hk).g_eq ha
  · exact (h.rotated_gate t hk).g_eq ha

theorem incident_iff (t : ℝ) :
    M.Incident t ↔ ∀ s, C.pos (tag i.castSucc s) ∈ (M.disk t i).circle ∧
      rotateAbout Q t (C.pos (tag i.succ s)) ∈ (M.disk t i).circle := by
  simp only [← h.entrance t, ← h.exit t]
  refine ⟨fun hi => hi i, fun hi j s => ?_⟩
  by_cases hj : j = i
  · subst j
    exact hi s
  obtain ⟨_, hr⟩ := h.rigidExcept t j hj
  exact hr.incident s

theorem eventually_admissible_iff :
    ∀ᶠ t in 𝓝 0, M.Admissible t ↔ M.Incident t ∧
      ∀ s, C.rail i s = 0 → 0 ≤ M.weight t (.rail i s) := by
  filter_upwards [M.eventually_admissible_of_rigidExcept i] with t ht
  refine ⟨fun ha => ⟨ha.incident, fun s _ => M.weight_nonneg ha _⟩, ?_⟩
  rintro ⟨hi, hw⟩
  refine ht (h.rigidExcept t) (hi i) fun s hz => ?_
  have ho := hw s hz
  rw [Motion.weight, mul_nonneg_iff_of_pos_left (M.disk t i).radius_pos, sub_nonneg] at ho
  rcases ho.eq_or_lt with he | hlt
  · left
    apply (M.alignedPos_eq_iff t _ _).mp
    exact (M.alignedDisk t i).arcPos_injOn s
      ((M.alignedPos_mem_circle t _ i).mpr (hi i s).1)
      ((M.alignedPos_mem_circle t _ i).mpr (hi i s).2) he
  · exact Or.inr hlt

end Motion.RotatesSuffix

def centerRotation : C.Motion ℝ :=
  C.suffixRotation i (C.disk i).center (fun _ => C.disk i) rfl continuousAt_const

theorem centerRotation_rotatesSuffix :
    (C.centerRotation i).RotatesSuffix i (C.disk i).center :=
  C.suffixRotation_rotatesSuffix i _ _ rfl continuousAt_const

@[simp] theorem centerRotation_disk_self (t : ℝ) : (C.centerRotation i).disk t i = C.disk i := by
  simp [centerRotation]

theorem centerRotation_incident (t : ℝ) : (C.centerRotation i).Incident t := by
  rw [(C.centerRotation_rotatesSuffix i).incident_iff, C.centerRotation_disk_self]
  intro s
  refine ⟨C.entrance_on i s, ?_⟩
  have hd := (rotateAbout (C.disk i).center t).dist_map (C.pos (tag i.succ s)) (C.disk i).center
  rw [rotateAbout_self] at hd
  rw [Disk.mem_circle, hd]
  exact ((C.disk i).mem_circle _).mp (C.exit_on i s)

theorem eventually_admissible_centerRotation_iff :
    ∀ᶠ t in 𝓝 0, (C.centerRotation i).Admissible t ↔
      ∀ s, C.rail i s = 0 → 0 ≤ (C.centerRotation i).weight t (.rail i s) := by
  filter_upwards [(C.centerRotation_rotatesSuffix i).eventually_admissible_iff] with t ht
  rw [ht, and_iff_right (C.centerRotation_incident i t)]

theorem eventually_admissible_centerRotation (hs : C.IsStump i) :
    ∀ᶠ t in 𝓝 0, (C.centerRotation i).Admissible t := by
  filter_upwards [C.eventually_admissible_centerRotation_iff i] with t ht
  exact ht.mpr fun s hz => ((hs s).ne' hz).elim

theorem eventually_admissible_centerRotation_iff_of_tie {s : Side} (hz : C.rail i s = 0) :
    ∀ᶠ t in 𝓝 0, (C.centerRotation i).Admissible t ↔
      0 ≤ (C.centerRotation i).weight t (.rail i s) := by
  filter_upwards [C.eventually_admissible_centerRotation_iff i] with t ht
  rw [ht]
  refine ⟨fun h => h s hz, fun h u hu => ?_⟩
  rcases u.eq_or_eq_opposite s with rfl | rfl
  · exact h
  · exact ((C.rail_opposite_pos i hz).ne' hu).elim

end DiskChain
end DelaunayStretch
