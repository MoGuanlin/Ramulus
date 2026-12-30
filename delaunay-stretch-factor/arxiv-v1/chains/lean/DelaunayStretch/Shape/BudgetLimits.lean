module

public import DelaunayStretch.Shape.BudgetExclusion

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Filter Ladder Set Side
open scoped Topology

variable {m n : ℕ} {C : ℕ → DiskChain n} {marks : Finset (Fin (n + 1))}
  {A : AxialData n} {O : Fin (n + 1) → Disk} {p : Tag n → Pt}

namespace IsBudgetMaximizing

variable (hC : IsBudgetMaximizing C m marks)
include hC

theorem exists_radius_bounds (hn : 0 < n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k i, δ ≤ ((C k).disk i).radius - |y ((C k).disk i).center| ∧
      ((C k).disk i).radius ≤ 1 / 4 / δ := by
  obtain ⟨δ, hδ, hsep⟩ := hC.exists_endpoint_dist_lower_bound
  refine ⟨δ, hδ, fun k i => ?_⟩
  obtain ⟨j, hi⟩ := exists_incident_gate hn i
  obtain ⟨hx, hy⟩ := (hC.normalized k).shortSide_gate_bounds j hi
  have hg := ((hsep k j _ _ hx).trans_eq (dist_axis_projection _)).trans hy
  exact ⟨hg, (hC.normalized k).radius_le_of_gap hδ hg⟩

theorem exists_finiteDiskLimit (hn : 0 < n) (hR : HasRadiusLimits C A) (i : Fin (n + 1)) :
    ∃ D : Disk, FiniteDiskLimit C A i D.radius D.center ∧ |y D.center| < D.radius := by
  obtain ⟨δ, hδ, hb⟩ := hC.exists_radius_bounds hn
  obtain ⟨r, o, hf⟩ := (hR.finite_iff i).mpr fun ht =>
    not_tendsto_const_atTop (1 / 4 / δ) atTop (tendsto_atTop_mono (fun k => (hb k i).2) ht)
  have hg := hf.tendsto_radius.sub (tendsto_pt_iff.mp hf.tendsto_center).2.abs
  have hy : |y o| < r := sub_pos.mp (hδ.trans_le (ge_of_tendsto' hg fun k => (hb k i).1))
  exact ⟨⟨o, r, (abs_nonneg _).trans_lt hy⟩, hf, hy⟩

theorem exists_diskLimits (hn : 0 < n) (hA : HasAxialLimit C A) (hR : HasRadiusLimits C A) :
    ∃ O, HasDiskLimits C A O := by
  choose O hf hy using hC.exists_finiteDiskLimit hn hR
  exact ⟨O, hA, hf, hy⟩

theorem gate_height_pos_of_tendsto (hO : HasDiskLimits C A O) {j : Fin n} {s : Side} {q : Pt}
    (hp : Tendsto (fun k => (C k).pos (.gate j s)) atTop (𝓝 q)) : 0 < s.height q := by
  have hs : 0 ≤ s.height q := ge_of_tendsto' (s.tendsto_height hp) fun k => by
    simpa only [tag_gate] using (C k).tag_height_nonneg j.castSucc.succ s
  refine lt_of_le_of_ne' hs fun he => ?_
  have hy := (s.height_eq_zero_iff q).mp he
  have hon := hO.mem_circle (i := j.castSucc) hp fun k => ((C k).gate_on j s).1
  have hx := ((O j.castSucc).mem_circle_on_axis_iff
    (hO.abs_y_center_lt_radius _).le hy).mp hon
  rw [(hO.axial_ends _).1, (hO.axial_ends _).2] at hx
  have hm : x q ∈ Icc (0 : ℝ) 1 :=
    hx.elim (fun e => e.symm ▸ (hO.axial.axial_mem _).1)
      (fun e => e.symm ▸ (hO.axial.axial_mem _).2)
  have hq : q = !₂[x q, 0] := PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, hy⟩)
  rw [hq] at hp
  exact hC.not_endpoint_cluster j s hm hp.mapClusterPt

theorem endpointLimits_of_tendsto (hO : HasDiskLimits C A O)
    (hp : Tendsto (fun k => (C k).pos) atTop (𝓝 p)) : HasEndpointLimits C A O p :=
  ⟨hO, hp, fun j =>
    ⟨hC.gate_height_pos_of_tendsto hO (tendsto_pi_nhds.mp hp (.gate j upper)),
      neg_pos.mp (hC.gate_height_pos_of_tendsto hO (tendsto_pi_nhds.mp hp (.gate j lower)))⟩⟩

theorem exists_endpointLimits_subseq (hO : HasDiskLimits C A O) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsBudgetMaximizing (C ∘ φ) m marks ∧
      ∃ p, HasEndpointLimits (C ∘ φ) A O p := by
  obtain ⟨φ, hφ, p, hp⟩ := hO.exists_pos_subseq
  exact ⟨φ, hφ, hC.subseq hφ, p, (hC.subseq hφ).endpointLimits_of_tendsto (hO.subseq hφ) hp⟩

end IsBudgetMaximizing

def formalChord (p : Tag n → Pt) (l : Fin (n + 2)) : Pt :=
  p (tag l upper) - p (tag l lower)

theorem formalChord_eq_smul (D : DiskChain n) (l : Fin (n + 2)) :
    formalChord D.pos l = D.g l • quarterTurn (D.normal l) := by
  cases l using Fin.cases with
  | zero => simp [formalChord]
  | succ i =>
    cases i using Fin.lastCases with
    | last => simp [formalChord]
    | cast j =>
      rw [formalChord, tag_gate, tag_gate, D.chord_eq_smul_quarterTurn_normal]

theorem formalChord_eq_iff (D : DiskChain n) (l r : Fin (n + 2)) :
    formalChord D.pos l = formalChord D.pos r ↔
      D.h l = D.h r ∧ D.normal l = D.normal r := by
  rw [h, h, div_left_inj₀ (two_ne_zero' ℝ)]
  constructor
  · intro he
    have len (k) : D.g k = ‖formalChord D.pos k‖ := dist_eq_norm _ _
    have dir (k) :
        D.normal k = ‖formalChord D.pos k‖⁻¹ • quarterTurn (-formalChord D.pos k) := by
      simp [normal, g, dist_eq_norm, formalChord, quarterTurn, x, y]
    rw [len, len, dir, dir, he]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hg, hn⟩
    rw [D.formalChord_eq_smul l, D.formalChord_eq_smul r, hg, hn]

theorem eligible_iff_formalChord (D : DiskChain n) (i : Fin (n + 1)) :
    D.Eligible i ↔ i ≠ 0 ∧ i ≠ Fin.last n ∧
      formalChord D.pos i.castSucc = formalChord D.pos i.succ := by
  rw [Eligible, D.formalChord_eq_iff]

namespace WeakChain

def Eligible (W : WeakChain n) (i : Fin (n + 1)) : Prop :=
  i ≠ 0 ∧ i ≠ Fin.last n ∧ formalChord W.pos i.castSucc = formalChord W.pos i.succ

structure Admissible (W : WeakChain n) (m : ℕ) (marks : Finset (Fin (n + 1))) : Prop where
  eligible : ∀ i ∈ marks, W.Eligible i
  ordinary : marksᶜ.card ≤ m
  marked : marks.card ≤ 2

variable (W : WeakChain n) (hd : StrictMono fun i => x (W.disk i).center)
  (hc : StrictMono fun l => x (W.contact l))

theorem chain_eligible_iff (i : Fin (n + 1)) : (W.chain hd hc).Eligible i ↔ W.Eligible i :=
  (W.chain hd hc).eligible_iff_formalChord i

theorem chain_admissible_iff : (W.chain hd hc).Admissible m marks ↔ W.Admissible m marks :=
  ⟨fun ha => ⟨fun i hi => (W.chain_eligible_iff hd hc i).mp (ha.eligible i hi),
      ha.ordinary, ha.marked⟩,
   fun ha => ⟨fun i hi => (W.chain_eligible_iff hd hc i).mpr (ha.eligible i hi),
      ha.ordinary, ha.marked⟩⟩

end WeakChain

namespace HasEndpointLimits

variable (h : HasEndpointLimits C A O p)
include h

theorem tendsto_formalChord (l : Fin (n + 2)) :
    Tendsto (fun k => formalChord (C k).pos l) atTop (𝓝 (formalChord p l)) :=
  (h.tendsto_pos (tag l upper)).sub (h.tendsto_pos (tag l lower))

theorem weakChain_admissible (ha : ∀ k, (C k).Admissible m marks) :
    h.weakChain.Admissible m marks := by
  refine ⟨fun i hi => ?_, (ha 0).ordinary, (ha 0).marked⟩
  have he (k) := ((C k).eligible_iff_formalChord i).mp ((ha k).eligible i hi)
  exact ⟨(he 0).1, (he 0).2.1, tendsto_nhds_unique_of_forall
    (h.tendsto_formalChord i.castSucc) (h.tendsto_formalChord i.succ) fun k => (he k).2.2⟩

theorem P_eq_B_m (hC : IsBudgetMaximizing C m marks) :
    Ladder.P (formalWeight O p) = B_m m :=
  tendsto_nhds_unique h.tendsto_P hC.tendsto_P

end HasEndpointLimits

theorem IsBudgetMaximizing.exists_ladder_subseq (hC : IsBudgetMaximizing C m marks) (hn : 0 < n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsBudgetMaximizing (C ∘ φ) m marks ∧
      ∃ A O p, HasEndpointLimits (C ∘ φ) A O p ∧ Ladder.P (formalWeight O p) = B_m m := by
  obtain ⟨φ, hφ, A, hD, hA, hR⟩ := hC.exists_limits_subseq
  obtain ⟨O, hO⟩ := hD.exists_diskLimits hn hA hR
  obtain ⟨ψ, hψ, hE, p, h⟩ := hD.exists_endpointLimits_subseq hO
  exact ⟨φ ∘ ψ, hφ.comp hψ, hE, A, O, p, h, h.P_eq_B_m hE⟩

end DelaunayStretch.DiskChain
