import TorusFiveSpinFloor
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Torus.Stack Torus.Strips Torus.Distribution
variable {c d q j n:ℕ}

theorem odd_bound (hc:c.Prime) (odd:2<c) (hq:q.Prime) (b:q<p) (big:43≤q)
    (a:4*c^2≤q) (sz:threshold (2*c)≤p) (low:p<2*(c*q)) :
    let m:=c*q*p
    let d:=firstFull m
    d≤c^2*q*(q*p)^2 ∧
      (d=c^2*q*(q*p)^2 ∨ (2*q≤p ∧ extra c p*(q*p)^2≤d ∧ extra c p<c^2*q)) := by
  dsimp only
  have up:=enough hc.one_lt hq big a b low
  rw [odd_first hc odd] at up
  have large:1<c*q*p:=hc.one_lt.trans_le ((Nat.le_mul_of_pos_right _ hq.pos).trans
    (Nat.le_mul_of_pos_right _ (Tree.prime p).pos))
  refine ⟨up,?_⟩
  by_cases e:firstFull (c*q*p)=c^2*q*(q*p)^2
  · exact .inl e
  have f:=lt_of_le_of_ne up e
  obtain ⟨d,_,rfl',v⟩:=odd_cost hc odd hq (by nlinarith) b big sz low
    (first_pos _) (full_first large)
  rw [rfl'] at f ⊢
  have lt:=lt_of_mul_lt_mul_right f (by omega:0≤(q*p)^2)
  rcases v with v|⟨sm,l⟩
  · exact False.elim (lt.not_ge v)
  exact Or.inr ⟨sm,Nat.mul_le_mul_right _ l,l.trans_lt lt⟩

theorem odd_triple (hc:c.Prime) (odd:2<c) (hq:q.Prime) (b:q<p) (big:43≤q)
    (a:4*c^2≤q) (sz:threshold (2*c)≤p) (side:p<2*q ∨ c*q≤c^Nat.clog c p) :
    firstFull (c*q*p) = if p<2*(c*q) then c^2*q*(q*p)^2 else c^2*(q*p)^2 := by
  split
  next low=>
    rcases (odd_bound hc odd hq b big a sz low).2 with e|⟨sm,_,small⟩
    · exact e
    have le:=side.resolve_left sm.not_gt
    rw [extra,pow_succ',pow_two c,mul_assoc c c] at small
    exact False.elim (small.not_ge (Nat.mul_le_mul_left c le))
  next high=>
    rw [←odd_first hc odd]
    exact early_pair hc.one_lt hq (Tree.prime p) big (by nlinarith) (by omega)

#print axioms odd_bound
#print axioms odd_triple

end
end Torus.Mirror.Spin
