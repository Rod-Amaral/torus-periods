import TorusFiveChordFrame
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)
open Torus.Stack Torus.Strips
variable {a b c d:ℕ} {I:Type} [Fintype I] {f:I→Point}
variable {i j:I} {T U:ZMod p→I}


variable (r:Frame a b c d p)
include r

theorem Frame.maximum :
    tau (a*c*p) (b*d*p^2)=2*(a*c*p) ↔ tau (a*c) (b*d)=2*(a*c) ∧ 2*(a*c)≤p := by
  have hp:=(Tree.prime p).pos
  have ha:=Nat.mul_pos r.wa r.wc
  have hb:=Nat.mul_pos r.hb r.hd
  have co:=r.cp
  constructor
  · intro eq
    have e:= tau_spec (Nat.mul_pos ha hp) (Nat.mul_pos hb (Nat.pow_pos hp (n:=2)))
    rw [eq] at e
    obtain ⟨f,cap⟩:=e
    have h:Uniform (a*c*p) (b*d*p^2) f:=⟨Fintype.card_fin _,cap⟩
    exact ⟨le_antisymm (tau_bound _ _) (le_tau ha (h.slice (co.mul_right (co.pow_right 2))
      ha hp 0).mass),r.bound h⟩
  rintro ⟨eq,big⟩
  have e:=Transfer.product (a*c) (b*d) 1 2 0 Nat.one_pos ha hb co
    (by simpa only [eq,zero_add,pow_one] using big) (by rw [pow_one];exact prime_full r.odd) (p:=p)
  rw [pow_one,eq] at e
  exact e.trans (by ring)
theorem Frame.transition
    (peak:tau (a*c) (b*d)=2*(a*c)) :
    (exactFormula ((a*c)*p)).factorization p = 2 ↔ 2*(a*c)≤p := by
  have ha:=Nat.mul_pos r.wa r.wc
  have hb:=Nat.mul_pos r.hb r.hd
  have co:=r.cp
  have odd:=r.odd
  have hp:=Tree.prime p
  have z:=co.of_dvd_left (dvd_mul_right (a*c) (b*d))
  constructor
  · intro e
    have size:1<(a*c)*p^1:=by rw [pow_one];exact hp.one_lt.trans_le (Nat.le_mul_of_pos_left p ha)
    have h:=((test ha z 2).mpr e.le).up hp ha hb co size (le_refl 2)
    rw [pow_one,peak] at h
    exact ((r.maximum).mp (h.trans (by ring))).2
  exact fun size=> le_antisymm (Stack.upper ha z odd (j:=0) (by rwa [zero_add,pow_one]))
    (Stack.lower ha z odd)

theorem Frame.exact
    (peak:tau (a*c) (b*d)=2*(a*c)) (room:2*(a*c)≤p^2) :
    (exactFormula ((a*c)*p)).factorization p = if 2*(a*c)≤p then 2 else 3 := by
  have ha:=Nat.mul_pos r.wa r.wc
  have co:=r.cp
  have odd:=r.odd
  split
  · exact (r.transition peak).mpr ‹_›
  have z:=co.of_dvd_left (dvd_mul_right (a*c) (b*d))
  have := Stack.upper ha z odd (j:=1) room
  have := Stack.lower ha z odd
  have bad:=r.transition peak
  omega


#print axioms Frame.maximum
#print axioms Frame.exact
end
end Torus.Chord
