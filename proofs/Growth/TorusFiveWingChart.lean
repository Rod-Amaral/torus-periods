import TorusFiveWingWitness
import TorusFiveWingWhole
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

variable {R:K→ℕ}

theorem chart (H:LegalRows R M) (P:within M x y) (N:badge (classOf R) x y≠0):
    record M x y∈forms (badge (classOf R) x y):=by
  unfold badge at N ⊢
  dsimp only at N ⊢
  split
  next A=>
    have T:=layout777.recover H A
    split
    next B=>
      obtain ⟨rfl,rfl⟩:x=0 ∧ y=0:=by omega
      exact form10.recover H T P
    split
    next B=>
      split
      · rcases (show (x=0 ∧ y=1) ∨ (x=1 ∧ y=0) from by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact form20.recover H T P
        exact form21.recover H T P
      obtain ⟨rfl,rfl⟩:x=1 ∧ y=1:=by omega
      exact form30.recover H T P
    split
    · rcases (show (x=1 ∧ y=4) ∨ (x=4 ∧ y=1) from by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact form40.recover H T P
      exact form41.recover H T P
    split
    · obtain ⟨rfl,rfl⟩:x=4 ∧ y=4:=by omega
      exact form50.recover H T P
    split_ifs at N;contradiction
  split
  next A=>
    have T:=layout566.recover H A
    split
    · obtain ⟨rfl,rfl⟩:x=0 ∧ y=0:=by omega
      exact form60.recover H T P
    split
    · rcases (show (x=0 ∧ y=1) ∨ (x=1 ∧ y=0) from by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact form70.recover H T P
      exact form71.recover H T P
    split_ifs at N;contradiction
  split
  next A=>
    obtain ⟨rfl,rfl⟩:x=0 ∧ y=0:=by omega
    rcases A.2 with A|A
    · exact form80.recover H (layout33.recover H A) P
    exact form81.recover H (layout113.recover H A) P
  split
  next A=>
    obtain ⟨rfl,rfl⟩:x=0 ∧ y=0:=by omega
    exact form90.recover H (layout1.recover H A.2) P
  split_ifs at N;contradiction

theorem chart_for (H:Feasible 3 4 9 z) (E:SameBase (trim z) p) (h u:K)
    (N:scene (design (trim z) p) u h≠0):
    arrangementOf (Snapshot (trim z) p u h)∈forms (scene (design (trim z) p) u h):=by
  have P:LegalRows (tokens (counts (trim z) h p 2) u) (lines (trim z) h (augment p 2 u) 1):=
    fun i=>registered_for H E h i u
  exact chart P (within_for H E h u) N

#print axioms chart_for

end Torus.Pencil.Fuse.Wing
