module

public import DelaunayChains.SaturatedGates.MovingRails

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side
open scoped ComplexConjugate Real

structure IsDirectSimilarity (f : Pt → Pt) (z : ℂ) : Prop where
  ne_zero : z ≠ 0
  sub : ∀ p q, complexCoord (f p - f q) = z * complexCoord (p - q)

variable {f : Pt → Pt} {z : ℂ}

namespace IsDirectSimilarity

theorem dist_eq (hf : IsDirectSimilarity f z) (p q : Pt) :
    dist (f p) (f q) = ‖z‖ * dist p q := by
  rw [← norm_complexCoord_sub, hf.sub, norm_mul, norm_complexCoord_sub]

def disk (hf : IsDirectSimilarity f z) (O : Disk) : Disk :=
  ⟨f O.center, ‖z‖ * O.radius, mul_pos (norm_pos_iff.mpr hf.ne_zero) O.radius_pos⟩

@[simp] theorem mem_circle (hf : IsDirectSimilarity f z) (O : Disk) (p : Pt) :
    f p ∈ (hf.disk O).circle ↔ p ∈ O.circle := by
  simp only [Disk.mem_circle, disk, hf.dist_eq, mul_right_inj' (norm_ne_zero_iff.mpr hf.ne_zero)]

theorem aligned (hf : IsDirectSimilarity f z) (a u v : Pt) :
    IsDirectSimilarity (realign a u v ∘ f) ((terminalRotation u v : ℂ) * z) := by
  refine ⟨mul_ne_zero (Circle.coe_ne_zero _) hf.ne_zero, fun p q => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, realign_sub, hf.sub, mul_assoc]

end IsDirectSimilarity

def similarityAt (a : Pt) (z : ℂ) (p : Pt) : Pt :=
  complexCoord.symm (z * complexCoord (p - a)) + a

@[simp] theorem similarityAt_self (a : Pt) (z : ℂ) : similarityAt a z a = a := by
  simp [similarityAt]

@[simp] theorem similarityAt_one (a p : Pt) : similarityAt a 1 p = p := by
  simp [similarityAt]

theorem similarityAt_direct (a : Pt) (hz : z ≠ 0) : IsDirectSimilarity (similarityAt a z) z := by
  refine ⟨hz, fun p q => ?_⟩
  rw [similarityAt, similarityAt, add_sub_add_right_eq_sub, ← map_sub,
    complexCoord.apply_symm_apply, ← mul_sub, ← map_sub, sub_sub_sub_cancel_right]

theorem tendsto_similarityAt {α : Type*} {l : Filter α} {m : α → ℂ}
    (hm : Tendsto m l (𝓝 1)) (a p : Pt) :
    Tendsto (fun t => similarityAt a (m t) p) l (𝓝 p) := by
  have hc : Continuous (fun w : ℂ => similarityAt a w p) := by
    unfold similarityAt
    fun_prop
  simpa only [Function.comp_def, similarityAt_one] using (hc.tendsto 1).comp hm

theorem DiskTendsto.of_similarityAt {α : Type*} {l : Filter α} {m : α → ℂ} {D : α → Disk}
    (a : Pt) (O : Disk) (hm : Tendsto m l (𝓝 1))
    (hD : ∀ᶠ t in l, ∃ hz : m t ≠ 0, D t = (similarityAt_direct a hz).disk O) :
    DiskTendsto D l O := by
  have hr : Tendsto (fun t => ‖m t‖ * O.radius) l (𝓝 O.radius) := by
    simpa only [norm_one, one_mul] using hm.norm.mul_const O.radius
  refine ⟨(tendsto_similarityAt hm a O.center).congr' ?_, hr.congr' ?_⟩
  all_goals
    filter_upwards [hD] with t ⟨_, he⟩
    rw [he]
    rfl

section Angles

def radialFactor (s : Side) (z : ℂ) : ℂ :=
  match s with
  | upper => conj z
  | lower => z

theorem radial_complexCoord (O : Disk) (s : Side) (p : Pt) :
    O.radial s p = Complex.I * radialFactor s (complexCoord (p - O.center)) := by
  rw [map_sub]
  cases s <;> apply Complex.ext <;>
    simp only [Disk.radial, radialFactor, Complex.I_mul_re, Complex.I_mul_im, Complex.conj_im,
      Complex.conj_re, Complex.sub_im, Complex.sub_re, complexCoord_im, complexCoord_re, neg_sub]

variable {O O' : Disk} {p q p' q' : Pt}

theorem radial_of_similarity (s : Side)
    (h : complexCoord (p' - O'.center) = z * complexCoord (p - O.center)) :
    O'.radial s p' = radialFactor s z * O.radial s p := by
  rw [radial_complexCoord, radial_complexCoord, h]
  cases s <;> simp only [radialFactor, map_mul, mul_left_comm Complex.I]

theorem arcPos_shift (s : Side) (hp : p ∈ O.circle) (hz : z ≠ 0)
    (h : complexCoord (p' - O'.center) = z * complexCoord (p - O.center)) :
    (O'.arcPos s p' : Real.Angle) = ((radialFactor s z).arg : Real.Angle) + O.arcPos s p := by
  have hne : radialFactor s z ≠ 0 := by
    cases s
    · exact (map_ne_zero (starRingEnd ℂ)).mpr hz
    · exact hz
  have hr : O.radial s p ≠ 0 := by
    rw [← norm_ne_zero_iff, O.norm_radial s p hp]
    exact O.radius_pos.ne'
  rw [Disk.arcPos, Disk.arcPos, radial_of_similarity s h, Complex.arg_mul_coe_angle hne hr]

private theorem advance_mem (s : Side) (ho : O.arcPos s p ≤ O.arcPos s q) :
    O.arcPos s q - O.arcPos s p ∈ Set.Ico 0 (0 + 2 * π) := by
  rw [zero_add]
  exact ⟨sub_nonneg.mpr ho, (le_abs_self _).trans_lt (Complex.abs_arg_sub_arg_lt _ _)⟩

theorem arcPos_sub_of_similarity (s : Side) (hz : z ≠ 0) (hp : p ∈ O.circle) (hq : q ∈ O.circle)
    (hp' : complexCoord (p' - O'.center) = z * complexCoord (p - O.center))
    (hq' : complexCoord (q' - O'.center) = z * complexCoord (q - O.center))
    (ho : O.arcPos s p ≤ O.arcPos s q) (ho' : O'.arcPos s p' ≤ O'.arcPos s q') :
    O'.arcPos s q' - O'.arcPos s p' = O.arcPos s q - O.arcPos s p := by
  refine AddCircle.injOn_coe_Ico (2 * π) 0 (advance_mem s ho') (advance_mem s ho) ?_
  change ((O'.arcPos s q' - O'.arcPos s p' : ℝ) : Real.Angle) =
    ((O.arcPos s q - O.arcPos s p : ℝ) : Real.Angle)
  rw [Real.Angle.coe_sub, Real.Angle.coe_sub, arcPos_shift s hq hz hq',
    arcPos_shift s hp hz hp', add_sub_add_left_eq_sub]

end Angles

variable {n : ℕ} {C A : DiskChain n}

theorem IsDirectSimilarity.rail_eq (hf : IsDirectSimilarity f z) (i : Fin (n + 1)) (s : Side)
    (hc : (A.disk i).center = f (C.disk i).center)
    (hp : A.pos (tag i.castSucc s) = f (C.pos (tag i.castSucc s)))
    (hq : A.pos (tag i.succ s) = f (C.pos (tag i.succ s))) :
    A.rail i s = ‖z‖ * C.rail i s := by
  have hr : (A.disk i).radius = ‖z‖ * (C.disk i).radius := by
    rw [← ((A.disk i).mem_circle _).mp (A.entrance_on i s), hp, hc, hf.dist_eq,
      ((C.disk i).mem_circle _).mp (C.entrance_on i s)]
  have ha := arcPos_sub_of_similarity s hf.ne_zero (C.entrance_on i s) (C.exit_on i s)
    (by rw [hp, hc, hf.sub]) (by rw [hq, hc, hf.sub]) (C.ordered i s) (A.ordered i s)
  rw [DiskChain.rail, DiskChain.rail, hr, ha, mul_assoc]

theorem IsDirectSimilarity.g_eq (hf : IsDirectSimilarity f z) (k : Fin (n + 2))
    (hp : ∀ s, A.pos (tag k s) = f (C.pos (tag k s))) :
    A.g k = ‖z‖ * C.g k := by
  rw [DiskChain.g, DiskChain.g, hp, hp, hf.dist_eq]

def GateData.Transports (G : GateData n) (C : DiskChain n) (f : Pt → Pt) (e : Edge n) : Prop :=
  G.pos e.left = f (C.pos e.left) ∧ G.pos e.right = f (C.pos e.right) ∧
    match e with
    | .rail i _ => (G.disk i).center = f (C.disk i).center
    | .rung _ => True

theorem GateData.Transports.aligned_weight {G : GateData n} {e : Edge n} {a : Pt}
    (he : G.Transports C f e) (hf : IsDirectSimilarity f z)
    (hd : A.disk = (G.aligned a).disk) (hp : A.pos = (G.aligned a).pos) :
    A.weight e = ‖z‖ * C.weight e := by
  let u := G.pos .source
  let v := G.pos .sink
  have hs := hf.aligned a u v
  have ht (w : Tag n) (hw : G.pos w = f (C.pos w)) :
      A.pos w = (realign a u v ∘ f) (C.pos w) := by
    rw [hp]
    exact congrArg (realign a u v) hw
  suffices A.weight e = ‖(terminalRotation u v : ℂ) * z‖ * C.weight e by
    simpa only [norm_mul, Circle.norm_coe, one_mul] using this
  obtain ⟨hl, hr, hc⟩ := he
  cases e with
  | rail i s =>
    refine hs.rail_eq i s ?_ (ht _ hl) (ht _ hr)
    rw [hd]
    exact congrArg (realign a u v) hc
  | rung j =>
    refine hs.g_eq j.castSucc.succ fun s => ?_
    rw [tag_gate]
    cases s
    · exact ht _ hl
    · exact ht _ hr

theorem walkCost_eq_mul_of_support {w w' : Edge n → ℝ} {r : ℝ} {u v : Node n}
    (p : (graph n).Walk u v) (hw : ∀ e, Sum.inr e ∈ p.support → w' e = r * w e) :
    walkCost (cost w') p = r * walkCost (cost w) p := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have ht := fun e he => hw e (p.support_subset_support_cons hab he)
    rw [walkCost_cons, walkCost_cons, ih ht, mul_add]
    apply congrArg (· + _)
    rcases a with a | e <;> rcases b with b | e'
    · cases hab
    · rw [cost, cost, ht e' p.start_mem_support, mul_div_assoc]
    · rw [cost, cost, hw e (by simp), mul_div_assoc]
    · cases hab

theorem IsDirectSimilarity.aligned_walkCost (hf : IsDirectSimilarity f z)
    {G : GateData n} {a : Pt} (hd : A.disk = (G.aligned a).disk) (hp : A.pos = (G.aligned a).pos)
    {u v : Node n} (p : (graph n).Walk u v)
    (he : ∀ e, Sum.inr e ∈ p.support → G.Transports C f e) :
    walkCost (cost A.weight) p = ‖z‖ * walkCost (cost C.weight) p :=
  walkCost_eq_mul_of_support p fun e h => (he e h).aligned_weight hf hd hp

theorem GateTendsto.exists_aligned_chains_scaling {α : Type*} {l : Filter α}
    {F : α → GateData n} (h : GateTendsto F l C) (hi : ∀ᶠ t in l, GateIncidence (F t))
    (hz : ∀ᶠ t in l, (F t).KeepsZeros C) :
    ∃ A : α → DiskChain n, (∀ e, Tendsto (fun t => (A t).weight e) l (𝓝 (C.weight e))) ∧
      ∀ᶠ t in l,
        let G := (F t).aligned (C.pos .source)
        (A t).disk = G.disk ∧ (A t).pos = G.pos ∧ (A t).weight = G.weight ∧
        (A t).L = dist ((F t).pos .source) ((F t).pos .sink) ∧
        (∀ i s, (A t).rail i s = 0 ↔ C.rail i s = 0) ∧
        ∀ f z, IsDirectSimilarity f z → ∀ e, (F t).Transports C f e →
          (A t).weight e = ‖z‖ * C.weight e := by
  obtain ⟨A, hw, ha⟩ := h.exists_aligned_chains hi hz
  refine ⟨A, hw, ?_⟩
  filter_upwards [ha] with t ht
  obtain ⟨hd, hp, he, hL, hzero⟩ := ht
  exact ⟨hd, hp, he, hL, hzero, fun _ _ hf _ hm => hm.aligned_weight hf hd hp⟩

end DelaunayChains.SaturatedGates
