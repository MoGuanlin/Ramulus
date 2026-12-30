module

public import DelaunayStretch.LowerBound.EarExistence
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public noncomputable section

namespace DelaunayStretch.Disk

variable {O : Disk} {T : Finset Pt} {f : Pt → ℝ} {v w : Pt}

def FirstEar (O : Disk) (T : Finset Pt) (f : Pt → ℝ) (v : Pt) : Prop :=
  O.EligibleEar T f v ∧ ∀ ⦃w⦄, O.EligibleEar T f w →
    x v ≤ x w ∧ (x v = x w → y v ≤ y w)

theorem FirstEar.mem (hv : O.FirstEar T f v) : v ∈ T := hv.1.mem

theorem FirstEar.unique (hv : O.FirstEar T f v) (hw : O.FirstEar T f w) : v = w := by
  obtain ⟨h₁, h₂⟩ := hv.2 hw.1
  obtain ⟨h₃, h₄⟩ := hw.2 hv.1
  have hx := h₁.antisymm h₃
  exact LowerBound.pt_ext hx ((h₂ hx).antisymm (h₄ hx.symm))

theorem SideBounds.existsUnique_firstEar (hf : O.SideBounds T f)
    (hT : (T : Set Pt) ⊆ O.circle) (hc : 4 ≤ T.card) : ∃! v, O.FirstEar T f v := by
  classical
  obtain ⟨a, ha⟩ := hf.exists_eligibleEar hT hc
  obtain ⟨v, hv, hmin⟩ := (T.filter (O.EligibleEar T f)).exists_min_image
    (fun p => toLex (x p, y p)) ⟨a, Finset.mem_filter.mpr ⟨ha.mem, ha⟩⟩
  refine existsUnique_of_exists_of_unique ⟨v, (Finset.mem_filter.mp hv).2, ?_⟩
    (fun _ _ => FirstEar.unique)
  intro w hw
  exact Prod.Lex.toLex_le_toLex'.mp (hmin w (Finset.mem_filter.mpr ⟨hw.mem, hw⟩))

def SideBounds.firstTip (hf : O.SideBounds T f) (hT : (T : Set Pt) ⊆ O.circle)
    (hc : 4 ≤ T.card) : Pt :=
  (hf.existsUnique_firstEar hT hc).exists.choose

theorem SideBounds.firstEar_firstTip (hf : O.SideBounds T f) (hT : (T : Set Pt) ⊆ O.circle)
    (hc : 4 ≤ T.card) : O.FirstEar T f (hf.firstTip hT hc) :=
  (hf.existsUnique_firstEar hT hc).exists.choose_spec

theorem FirstEar.card_erase_add_one (hv : O.FirstEar T f v) :
    (T.erase v).card + 1 = T.card :=
  Finset.card_erase_add_one hv.mem

theorem FirstEar.erase (hv : O.FirstEar T f v) (hT : (T : Set Pt) ⊆ O.circle)
    (hf : O.SideBounds T f) :
    (T.erase v : Set Pt) ⊆ O.circle ∧ 3 ≤ (T.erase v).card ∧ O.SideBounds (T.erase v) f := by
  refine ⟨fun _ hp => hT (Finset.mem_of_mem_erase hp), ?_, hv.1.sideBounds_erase hT hf⟩
  exact Nat.le_of_succ_le_succ (hv.1.1.trans_eq hv.card_erase_add_one.symm)

def SideBounds.earInduction (hf : O.SideBounds T f) (hT : (T : Set Pt) ⊆ O.circle)
    (hc : 3 ≤ T.card) {P : Finset Pt → Sort*}
    (triangle : ∀ U : Finset Pt, (U : Set Pt) ⊆ O.circle → O.SideBounds U f → U.card = 3 → P U)
    (cut : ∀ (U : Finset Pt) (v : Pt), (U : Set Pt) ⊆ O.circle → O.SideBounds U f →
      O.FirstEar U f v → P (U.erase v) → P U) : P T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : T.card = 3
    · exact triangle T hT hf he
    have hv := hf.firstEar_firstTip hT (by omega)
    have hr := hv.erase hT hf
    exact cut T _ hT hf hv (ih _ (Finset.erase_ssubset hv.mem) hr.2.2 hr.1 hr.2.1)

def EarCuts (O : Disk) (T : Finset Pt) (f : Pt → ℝ) : List Pt → Prop
  | [] => T.card = 3
  | v :: vs => O.FirstEar T f v ∧ EarCuts O (T.erase v) f vs

variable {vs ws : List Pt}

theorem EarCuts.length_add_three (h : O.EarCuts T f vs) : vs.length + 3 = T.card := by
  induction vs generalizing T with
  | nil => exact Eq.symm h
  | cons v vs ih =>
    rw [EarCuts] at h
    rw [List.length_cons, Nat.succ_add, ih h.2]
    exact h.1.card_erase_add_one

theorem EarCuts.unique (h : O.EarCuts T f vs) (h' : O.EarCuts T f ws) : vs = ws := by
  have hlen := Nat.add_right_cancel (h.length_add_three.trans h'.length_add_three.symm)
  induction vs generalizing T ws with
  | nil => exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  | cons v vs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      rw [EarCuts] at h h'
      obtain rfl := h.1.unique h'.1
      exact congrArg (v :: ·) (ih h.2 h'.2 (Nat.succ.inj hlen))

def SideBounds.earTips (hf : O.SideBounds T f) (hT : (T : Set Pt) ⊆ O.circle)
    (hc : 3 ≤ T.card) : {vs : List Pt // O.EarCuts T f vs} :=
  hf.earInduction hT hc (P := fun U => {vs : List Pt // O.EarCuts U f vs})
    (fun _ _ _ he => ⟨[], he⟩)
    (fun _ v _ _ hv rest => ⟨v :: rest.val, hv, rest.property⟩)

end DelaunayStretch.Disk
