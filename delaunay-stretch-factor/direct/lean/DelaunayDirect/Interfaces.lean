import DelaunayDirect.Basic.GeneralPosition
import DelaunayDirect.NumericInterface

namespace DelaunayDirect.Interfaces

open DirectModel

structure TwoSignPrice (C : ℝ) where
  K : PhysState → ℝ
  entry_val : ∀ s : PhysState, s.IsEntry → K s = -P_pi2 + C * Real.sin s.φ
  exit_val : ∀ s : PhysState, s.IsExit → K s = P_pi2 - C * Real.sin s.φ
  face_mono : ∀ s s' : PhysState,
    s.IsPriced → s'.IsPriced → IsFaceStep s s' → s'.alpha = s.alpha →
    K s' ≤ K s
  trial_mono : ∀ w w' : ℝ, ∀ s s' : PhysState,
    s.IsSaturated → s'.IsSaturated → IsTrialStep w w' s s' →
    let J := fun st : PhysState => st.t - P_pi2 + K st
    let I := fun st : PhysState => (J st + C * Real.cos st.t * Real.sin st.φ) / Real.sin st.t
    I s' ≤ I s

structure TransferContract where
  cap_U0 : PreliminaryCap → ∀ W : PhysWord, W.PassesAt U0_cap
  reduced_passes : ∀ {C : ℝ}, TwoSignPrice C → ∀ W : PhysWord, W.IsReduced → W.PassesAt C
  direct_upper_bound : ∀ {C : ℝ}, 1 < C →
    (∀ W : PhysWord, W.PassesAt C) → DelaunayUpperBound C

structure MinimalFailureContract where
  zero_residual_min_failure :
    ∀ {V : ℝ}, 159 / 100 ≤ V → V ≤ 8 / 5 →
    ∀ W : PhysWord, ¬W.PassesAt V →
      ∃ W' : PhysWord,
        faceCount W'.moves ≤ faceCount W.moves ∧
        IsAlternating W'.moves ∧
        ¬W'.PassesAt V ∧
        (∀ m ∈ W'.moves, match m with
          | .face _ s s' => s'.t < s.t ∧ s'.alpha = s.alpha
          | .trial _ _ s s' => s.t < s'.t)

structure SaturationContract where
  saturation_reduction :
    MinimalFailureContract →
    (∀ W : PhysWord, W.PassesAt U0_cap) →
    ∀ {V : ℝ}, 159 / 100 ≤ V → V ≤ 8 / 5 →
    ∀ W : PhysWord, ¬W.PassesAt V →
      ∃ W' : PhysWord, W'.IsReduced ∧ ¬W'.PassesAt V

structure EndPriceContract (M : MatchingRootBounds) (P : ProfileBounds M) where
  K_end : PhysState → ℝ
  entry_val : ∀ s : PhysState, s.IsEntry → K_end s = -P_pi2 + M.C_circ * Real.sin s.φ
  exit_val : ∀ s : PhysState, s.IsExit → K_end s = P_pi2 - M.C_circ * Real.sin s.φ
  end_face_mono : ∀ s s' : PhysState,
    s.IsPriced → s'.IsPriced →
    (s.t ≤ r0_of M.a0 ∨ Real.pi - r0_of M.a0 ≤ s.t) →
    (s'.t ≤ r0_of M.a0 ∨ Real.pi - r0_of M.a0 ≤ s'.t) →
    IsFaceStep s s' → s'.alpha = s.alpha →
    K_end s' ≤ K_end s
  end_trial_mono : ∀ w w' : ℝ, ∀ s s' : PhysState,
    s.IsSaturated → s'.IsSaturated →
    (s.t ≤ r0_of M.a0 ∨ Real.pi - r0_of M.a0 ≤ s.t) →
    (s'.t ≤ r0_of M.a0 ∨ Real.pi - r0_of M.a0 ≤ s'.t) →
    IsTrialStep w w' s s' →
    let J := fun st : PhysState => st.t - P_pi2 + K_end st
    let I := fun st : PhysState => (J st + M.C_circ * Real.cos st.t * Real.sin st.φ) / Real.sin st.t
    I s' ≤ I s

structure PriceContract (M : MatchingRootBounds) (P : ProfileBounds M)
    (ivl : IntervalBounds M P) where
  K : PhysState → ℝ
  entry_val : ∀ s : PhysState, s.IsEntry → K s = -P_pi2 + M.C_circ * Real.sin s.φ
  exit_val : ∀ s : PhysState, s.IsExit → K s = P_pi2 - M.C_circ * Real.sin s.φ
  trial_mono : ∀ w w' : ℝ, ∀ s s' : PhysState,
    s.IsSaturated → s'.IsSaturated → IsTrialStep w w' s s' →
    let J := fun st : PhysState => st.t - P_pi2 + K st
    let I := fun st : PhysState => (J st + M.C_circ * Real.cos st.t * Real.sin st.φ) / Real.sin st.t
    I s' ≤ I s

structure FacePriceContract (M : MatchingRootBounds) (P : ProfileBounds M)
    (ivl : IntervalBounds M P) where
  twoSignPrice : EndPriceContract M P → PriceContract M P ivl →
    TwoSignPrice M.C_circ

structure EmbeddedCore where
  sites : Finset Pt
  u : sites
  v : sites
  hne : u ≠ v
  edges : SimpleGraph sites
  X_half : ℝ
  L_half : ℝ
  hX_pos : 0 < X_half
  hdist : dist u.val v.val = 2 * X_half
  hcore_valid : Prop

structure LowerContract (M : MatchingRootBounds) where
  exists_core : ∀ ε : ℝ, 0 < ε →
    ∃ (S : Finset Pt) (D : DelaunayTriangulation S) (u v : S),
      u ≠ v ∧ M.C_circ - ε < d_D D u v / dist u v

structure GPContract where
  approx_gp : ∀ (S : Finset Pt) (D : DelaunayTriangulation S) (u v : S), u ≠ v →
    ∀ ε : ℝ, 0 < ε →
      ∃ (X : Finset Pt) (DX : DelaunayTriangulation X) (x y : X),
        GeneralPosition X ∧ RationalSites X ∧ x ≠ y ∧
        d_D D u v / dist u v - ε < d_D DX x y / dist x y
  witnesses_to_gp : ∀ {U : ℝ}, DelaunayWitnesses U → DelaunayGPWitnesses U

end DelaunayDirect.Interfaces
