import DelaunayDirect.MinimalFailure.TrialVariation

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Variations DirectionVariation Filter
open JumpPropagation (Trial)
open scoped Topology
noncomputable section

variable {V : ℝ} {p : List Bool} {u : Row p} {j : Trial p}

namespace TrialVariation

def indices (p : List Bool) : List (Fin p.length) :=
  (List.finRange p.length).filter fun i => !p[i]

theorem indexed_directions (u : Row p) :
    trialDirections (moves p u) =
      (indices p).map fun i => (jump (AngleVariation.moveAt u i), (u i.castSucc).2.1) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases b <;>
      simp only [moves, step, trialDirections, ih, indices, List.length_cons,
        List.finRange_succ, List.filter_cons, List.filter_map, List.map_map,
        Fin.getElem_fin, List.getElem_cons_zero, Fin.val_zero, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_true, ite_false, List.map_cons] <;> rfl

def velocities (u : Row p) (n : Neighbors j) : List Entry :=
  (((start u).1, (start u).2.φ), 0) ::
    ((indices p).map (fun i => ((jump (AngleVariation.moveAt u i), (u i.castSucc).2.1),
      velocity u n i.castSucc)) ++
      [(((finish u).1, (finish u).2.φ), velocity u n (Fin.last p.length))])

theorem velocities_base (u : Row p) (n : Neighbors j) :
    (velocities u n).map Prod.fst = directions (start u) (moves p u) (finish u) := by
  simp only [velocities, List.map_cons, List.map_append, List.map_map, List.map_nil,
    directions, indexed_directions]
  rfl

theorem velocity_trial (u : Row p) (n : Neighbors j) :
    velocity u n j.1.castSucc = -(u j.1.castSucc).1⁻¹ := by
  have hl : n.left.val + 1 = j.1.val := congrArg Fin.val n.left_end
  have hr : n.right.val = j.1.val + 1 := congrArg Fin.val n.right_start
  rw [velocity, Fin.val_castSucc, ite_eq_left (by omega), ite_eq_right (by omega), add_zero]

def value (V δ : ℝ) (u : Row p) (n : Neighbors j) (τ : ℝ) : ℝ :=
  totalFaceGain (moves p u) - δ * S (start u) (moves p u) (finish u) -
    V * horizontal (velocities u n) τ

end TrialVariation
open TrialVariation

namespace ProjectedMaximum

variable (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (n : Neighbors j)
include h

theorem trial_nonconstant : Nonconstant (velocities u n) := by
  rintro ⟨v, hv⟩
  have hz : 0 = v := hv _ (List.mem_cons_self ..)
  have hj : j.1 ∈ indices p := by simp [indices]; exact j.2
  have he := hv _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hj)))
  change velocity u n j.1.castSucc = v at he
  rw [velocity_trial, ← hz] at he
  exact (neg_ne_zero.mpr (inv_ne_zero (h.cut_weight_pos _).ne')) he

theorem trial_jump (τ : ℝ) (i : Fin p.length) :
    jump (AngleVariation.moveAt ((vary u n τ).raw u) i) = jump (AngleVariation.moveAt u i) := by
  cases hi : p[i] <;> simp only [AngleVariation.moveAt, hi, step, jump, trialMu, decode,
    (h.trial_propagation n τ _).1]
  rfl

theorem trial_directions (τ : ℝ) :
    let r := (vary u n τ).raw u
    directions (start r) (moves p r) (finish r) = affine (velocities u n) τ := by
  have v₀ : velocity u n 0 = 0 := by simp [velocity]
  simp only [directions, indexed_directions, start, finish, decode, affine, velocities,
    List.map_cons, List.map_append, List.map_map, Function.comp_def, List.map_nil,
    h.trial_jump n τ, (h.trial_propagation n τ _).1, (h.trial_propagation n τ _).2, v₀]

theorem trial_scale (τ : ℝ) :
    let r := (vary u n τ).raw u
    S (start r) (moves p r) (finish r) = S (start u) (moves p u) (finish u) := by
  dsimp only [S]
  rw [h.trial_directions n τ, scale_fixed, velocities_base]

variable (hV : 159 / 100 ≤ V)
include hV

theorem trial_objective (δ τ : ℝ) :
    objective V δ p ((vary u n τ).raw u) = value V δ u n τ := by
  rw [objective_affine V δ (h.trial_directions n τ), velocities_base,
    h.trial_gain n τ hV, value, S]
  ring

theorem trial_max {F : Filter ℝ} {s : ℝ → ℝ} (hs : s 0 = 0)
    (lim : Tendsto s F (𝓝 0)) (ok : ∀ᶠ t in F, Admissible u n (s t)) :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    IsMaxFilter (fun t => value V δ u n (s t)) F 0 := by
  have hm := h.variation_max hV (v := fun t => vary u n (s t)) (a₀ := 0)
    (by rw [hs, vary_zero]) (approaches u n lim) (ok.mono fun _ ht => allowed h.base_allowed ht)
  simpa only [h.trial_objective n hV] using hm

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
