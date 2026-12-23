import TorusFiveSpinCost
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Torus.Stack Torus.Strips Torus.Distribution
variable {c d q j n:ℕ}

theorem reverse (hc:1<c) (hq:q.Prime) (big:43≤q) (a:2*c≤q) (b:q<p) (room:2*(c*p)≤q^2) :
    tau (c*q*p) (firstFull c*q*(q*p)^2)=2*(c*q*p) := by
  let _:Fact q.Prime:=⟨hq⟩
  have hp:=Tree.prime p
  have qc:=hq.coprime_iff_not_dvd.mpr (fun x=>by have:=Nat.le_of_dvd (by omega:0<c) x;omega)
  have cp:=(hp.coprime_iff_not_dvd.mpr (fun x=>by have:=Nat.le_of_dvd (by omega:0<c) x;omega)).symm
  have pq:=(Nat.coprime_primes hp hq).mpr b.ne'
  have r:=first_basic hc
  have ord:Ordered [p]:=by simp [Ordered,hp,show 43≤p by omega]
  have z:=r.build ord (by simpa using first_co hc cp) (by simp [Spaced];omega)
  simp only [one_mul,List.prod_cons,List.prod_nil,mul_one] at z
  have co:(c*p*(firstFull c*p^2)).Coprime q:=by
    rw [mul_mul_mul_comm]
    exact (first_co hc qc.symm).mul_left (pq.mul_left (pq.pow_left 2))
  have g:=Transfer.product _ _ 1 2 1 Nat.one_pos (Nat.mul_pos (by omega:0<c) hp.pos)
    (Nat.mul_pos (first_pos c) (Nat.pow_pos hp.pos (n:=2))) co
    (by simpa only [z] using room) (by rw [pow_one];exact prime_full (by omega:2<q)) (p:=q)
  rw [pow_one,z] at g
  rw [mul_right_comm c q p,show firstFull c*q*(q*p)^2=firstFull c*p^2*q^(2+1) by ring]
  exact g.trans (by ring)
#print axioms reverse
end
end Torus.Mirror.Spin
