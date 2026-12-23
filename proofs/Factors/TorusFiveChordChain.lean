import TorusFiveChordPeriod
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)
open Torus.Stack Torus.Strips Torus.Distribution
variable {a b c d r p q n:ℕ} {l:List ℕ}

structure Base (a b c d:ℕ) : Prop where
  good : Basis a b
  wc : 0<c
  hd : 0<d
  co : (a*b).Coprime (c*d)
  peak : tau (a*c) (b*d)=2*(a*c)

theorem Base.frame (h:Base a b c d) (ord:Ordered (p::l))
    (cp:(c*d).Coprime (p::l).prod) (size:65600*d^2≤p) :
    Frame (a*l.prod) (b*l.prod^2) c d p := by
  rw [Ordered] at ord
  obtain ⟨hp,big,lt,tail⟩:=ord
  obtain ⟨ap,s⟩:=h.good.join tail hp big lt
  rw [List.prod_cons,Nat.coprime_mul_iff_right] at cp
  refine ⟨Nat.mul_pos h.good.width tail.pos,Nat.mul_pos h.good.height
    (Nat.pow_pos tail.pos),h.wc,h.hd,?_,?_,s,size⟩
  · rw [mul_mul_mul_comm]
    exact h.co.mul_left (cp.2.symm.mul_left (cp.2.symm.pow_left 2))
  rw [mul_mul_mul_comm (a*l.prod)]
  exact ap.mul_left cp.1

theorem Base.build (h:Base a b c d) (ord:Ordered l) (cp:(c*d).Coprime l.prod)
    (sp:Spaced (a*c) l) :
    tau (a*c*l.prod) (b*d*l.prod^2)=2*(a*c*l.prod) := by
  induction l with
  | nil=>simpa using h.peak
  | cons p l ih=>
    rw [Ordered] at ord
    obtain ⟨hp,big,lt,tail⟩:=ord
    let _:Fact p.Prime:=⟨hp⟩
    rw [Spaced] at sp
    rw [List.prod_cons,Nat.coprime_mul_iff_right] at cp
    have peak:=ih tail cp.2 sp.1
    have w:=Nat.mul_pos (Nat.mul_pos h.good.width h.wc) tail.pos
    have y:=Nat.mul_pos (Nat.mul_pos h.good.height h.hd) (Nat.pow_pos tail.pos (n:=2))
    have co:(a*c*l.prod*(b*d*l.prod^2)).Coprime p:=by
      rw [mul_right_comm a c,mul_right_comm b d,mul_mul_mul_comm (a*l.prod)]
      exact (h.good.join tail hp big lt).1.mul_left cp.1
    have e:=Transfer.product _ _ 1 2 0 Nat.one_pos w y co
      (by simpa only [peak,zero_add,pow_one] using sp.2)
      (by rw [pow_one];exact prime_full (by omega:2<p)) (p:=p)
    rw [pow_one,peak] at e
    rw [width_cons,height_cons]
    exact e.trans (by ring)
#print axioms Base.build
end
end Torus.Chord
