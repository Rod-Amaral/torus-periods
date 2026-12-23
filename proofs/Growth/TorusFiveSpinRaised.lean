import TorusFiveSpinOdd
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Stack Torus.Strips Torus.Distribution
variable {c d q j n:ℕ}

theorem odd_raise (hc:c.Prime) (odd:2<c) (hq:q.Prime) (a:c<q) (b:q<p) (big:43≤q)
    (hd:0<d) (h:tau (c*q*p) (d*(q*p)^2)=2*(c*q*p))
    (sz:threshold (2*c)≤p) (low:p<2*(c*q)) :
    q∣d ∨ p∣d ∨ (2*q≤p ∧ c*p≤ordProj[c] d) := by
  have hp:=Tree.prime p
  by_cases y:q∣d
  · exact Or.inl y
  by_cases z:p∣d
  · exact Or.inr (Or.inl z)
  have cp:=(Nat.coprime_primes hc hp).mpr (a.trans b).ne
  have qp:=(Nat.coprime_primes hq hp).mpr b.ne
  have qc:=(Nat.coprime_primes hq hc).mpr a.ne'
  have co:=(hq.coprime_iff_not_dvd.mpr y).symm.mul_right (hp.coprime_iff_not_dvd.mpr z).symm
  obtain ⟨le,t⟩:=freepart hc hq a b big hd co h
  refine Or.inr (Or.inr ⟨le,?_⟩)
  by_contra! e
  let _:Fact q.Prime:=⟨hq⟩
  have u:=odd_required hc odd hq.pos (Nat.pow_pos hq.pos (n:=2)) (rigid_prime big b)
    ((qp.mul_left cp).mul_left ((qp.pow_left 2).mul_left (cp.pow_left _)))
    ((qc.mul_left (qc.pow_left 2)).mul_right ((qc.mul_left (qc.pow_left 2)).pow_right _))
    sz e t
  rw [mul_comm q c] at u;omega


#print axioms odd_raise
end
end Torus.Mirror.Spin
