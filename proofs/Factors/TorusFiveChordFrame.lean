import TorusFiveChordConflict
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


structure Frame (a b c d p:ℕ) : Prop where
  wa : 0<a
  hb : 0<b
  wc : 0<c
  hd : 0<d
  co : (a*b).Coprime (c*d)
  cp : (a*c*(b*d)).Coprime p
  solid : Rigid a b p
  size : 65600*d^2≤p

variable (r:Frame a b c d p)
include r

omit [Fact p.Prime] in
theorem Frame.odd : 2<p := by nlinarith [r.hd,r.size]

omit [Fact p.Prime] in
theorem Frame.cp' : (c*d).Coprime (p*p^2) := by
  have g:=r.cp
  rw [mul_mul_mul_comm] at g
  have t:=g.of_dvd_left (dvd_mul_left _ _)
  exact t.mul_right (t.pow_right 2)

theorem Frame.unique (h:Uniform (a*c*p) (b*d*p^2) f)
    (e:low p (f i)=low p (f j)) (x:col p (f i)=col p (f j)) : i=j := by
  by_cases eq:col (a*c) (f i)=col (a*c) (f j)
  · exact (h.local_stable r.co r.cp' r.wa r.wc (Tree.prime p).pos r.solid i j
      ((ZMod.intCast_eq_intCast_iff _ _ _).mp eq) e).2 x
  obtain ⟨G,g⟩:=flow_exists h r.co r.cp' r.wa r.wc r.solid i
  obtain ⟨H,v⟩:=flow_exists h r.co r.cp' r.wa r.wc r.solid j
  exact False.elim (g.conflict v h (r.cp.mul_right (r.cp.pow_right 2))
    (r.co.of_dvd (dvd_mul_left b a) (dvd_mul_left d c)) r.hd r.size e eq)

theorem Frame.bound (h:Uniform (a*c*p) (b*d*p^2) f) : 2*(a*c)≤p := by
  have w:=(h.slice (r.cp.mul_right (r.cp.pow_right 2))
    (Nat.mul_pos r.wa r.wc) (Tree.prime p).pos 0).1
  have inj : Function.Injective (fun i:portion f (0:ZMod p) => low p (f i.val)) :=
    fun i j eq => Subtype.ext (r.unique h eq
      ((part.mp i.property).trans (part.mp j.property).symm))
  have t:= Fintype.card_le_of_injective _ inj
  rwa [w,ZMod.card] at t

#print axioms Frame.bound
end
end Torus.Chord
