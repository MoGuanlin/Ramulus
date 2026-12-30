import DelaunayDirect.MixedFaces.NumericAux
import DelaunayDirect.MixedFaces.Spanning

namespace DelaunayDirect.MixedFaces

open DirectModel MediumAngles

noncomputable section

theorem fullK_mixed_face_le {M : MatchingRootBounds} (P : ProfileBounds M)
    (H : CrossingSigns M) (O : OutsideSign P) (Q : TightSign P) (Z : MixedSignCert P)
    {p q : PhysState} (hf : ClosedFace p q) (he : p.e * q.e < 0) :
    fullK P q ≤ fullK P p := by
  rcases mul_neg_iff.mp he with ⟨ep, eq⟩ | ⟨ep, eq⟩
  · exact fullK_pos_neg_face_le P H O Q Z.cut Z.clamps hf ep eq
  have h := fullK_pos_neg_face_le P H O Q Z.cut Z.clamps (reflect_face hf)
    (neg_pos.mpr ep) (neg_neg_of_pos eq)
  rwa [fullK_reflect, fullK_reflect] at h

theorem fullK_mixed_face_mono (M : MatchingRootBounds) (P : ProfileBounds M)
    (_ivl : IntervalBounds M P) (H : CrossingSigns M) (O : OutsideSign P) (Q : TightSign P)
    (Z : MixedSignCert P) (p q : PhysState) (hp : p.IsPriced) (hq : q.IsPriced)
    (hf : IsFaceStep p q) (ha : q.alpha = p.alpha) (he : p.e * q.e < 0) :
    fullK P q ≤ fullK P p :=
  fullK_mixed_face_le P H O Q Z (closedFace_of_step hp hq hf ha) he

def twoSignPrice_of_certs (M : MatchingRootBounds) (P : ProfileBounds M)
    (ivl : IntervalBounds M P) (H : CrossingSigns M) (O : OutsideSign P) (Q : TightSign P)
    (Z : MixedSignCert P) (S : CentralSigns P) (N : FrozenSigns P) (U : RightEdgeSign P)
    (L : LeftEdgeSign M) (V : UniqueSign P) (hE : LaterExitSign P) :
    Interfaces.TwoSignPrice M.C_circ :=
  let part := priceContract_of_signs M P ivl H O Q Z.cut S N U L
  { K := fullK P
    entry_val := part.entry_val
    exit_val := part.exit_val
    trial_mono := part.trial_mono
    face_mono := by
      intro p q hp hq hf ha
      rcases lt_or_ge (p.e * q.e) 0 with he | he
      · exact fullK_mixed_face_mono M P ivl H O Q Z p q hp hq hf ha he
      exact H.fullK_face_mono P O Q Z.cut (endpointSigns M) S N U L Z.clamps V hE
        p q hp hq hf ha he }

end

end DelaunayDirect.MixedFaces
