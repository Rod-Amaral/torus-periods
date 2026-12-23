import TorusFiveSpinSmall
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Torus.Stack Torus.Strips Torus.Distribution
variable {c d q j n:ℕ}

theorem odd_choice (hc:c.Prime) (odd:2<c) (hq:q.Prime) (b:q<p) (big:43≤q)
    (a:4*c^2≤q) (sz:threshold (2*c)≤p) (low:p<2*(c*q)) :
    firstFull (c*q*p)=c^2*q*(q*p)^2 ∨
    (2*q≤p ∧ c^Nat.clog c p<c*q ∧ firstFull (c*q*p)=c^(Nat.clog c p+1)*(q*p)^2) := by
  have large:1<c*q*p:=hc.one_lt.trans_le ((Nat.le_mul_of_pos_right _ hq.pos).trans
    (Nat.le_mul_of_pos_right _ (Tree.prime p).pos))
  have g:=odd_bound hc odd hq b big a sz low
  rcases g.2 with hi|⟨sm,le,lt⟩
  · exact .inl hi
  by_cases e:firstFull (c*q*p)=c^2*q*(q*p)^2
  · exact .inl e
  have f:=lt_of_le_of_ne g.1 e
  obtain ⟨_,_,cap⟩:=small_full hc odd hq (by nlinarith) b big sz low
    (first_pos _) (full_first large) f
  have pos:=Nat.mul_pos (Nat.pow_pos hc.pos (n:=Nat.clog c p+1))
    (Nat.pow_pos (Nat.mul_pos hq.pos (Tree.prime p).pos) (n:=2))
  rw [extra,pow_succ',pow_two c,mul_assoc c c] at lt
  exact Or.inr ⟨sm,lt_of_mul_lt_mul_left lt (Nat.zero_le _),
    le_antisymm ((first_least large).2 ⟨pos,cap ▸ (tau_isGreatest large pos).1⟩) le⟩

#print axioms odd_choice

end
end Torus.Mirror.Spin
