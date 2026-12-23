import TorusFiveSpinPart
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Stack Torus.Strips Torus.Distribution
variable {c d q j n:ℕ}

theorem must_raise (hc:c.Prime) (hq:q.Prime) (a:c<q) (b:q<p) (big:43≤q)
    (hd:0<d) (h:tau (c*q*p) (d*(q*p)^2)=2*(c*q*p))
    (sz:threshold (2*c)≤p) (low:p<2*(c*q)) :
    q∣d ∨ p∣d ∨ (2*q≤p ∧ p≤ordProj[c] d) := by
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
  have u:=required hc hq.pos (Nat.pow_pos hq.pos (n:=2)) (rigid_prime big b)
    ((qp.mul_left cp).mul_left ((qp.pow_left 2).mul_left (cp.pow_left _)))
    ((qc.mul_left (qc.pow_left 2)).mul_right ((qc.mul_left (qc.pow_left 2)).pow_right _))
    sz e t
  rw [mul_comm q c] at u;omega

theorem cost_at (hc:c.Prime) (hq:q.Prime) (b:q<p) (big:43≤q)
    (hn:0<n) (h:tau (c*q*p) n=2*(c*q*p)) :
    ∃d:ℕ,0<d ∧ n=d*(q*p)^2 ∧ c^2∣2*d := by
  rw [mul_assoc c q p] at h
  have ord:Ordered [p,q]:=by simp [Ordered,Tree.prime p,hq,b,big,show 43≤p by omega]
  have z:=one.floor (by simp [Mandatory]) ord
  rw [List.prod_cons,List.prod_cons,List.prod_nil,mul_one,mul_comm p q,one_mul,one_mul] at z
  have t:=full_dvd_width (Nat.mul_pos hq.pos (Tree.prime p).pos) hn hc.pos
    (by rw [mul_comm (q*p) c];exact h)
  obtain ⟨d,rfl⟩:=z _ hn t
  refine ⟨d,Nat.pos_of_mul_pos_left hn,mul_comm _ _,?_⟩
  have s:=Stack.required (Nat.mul_pos hc.pos (Nat.mul_pos hq.pos (Tree.prime p).pos)) hn h
  rw [mul_pow,mul_comm (c^2),mul_left_comm 2] at s
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.mul_pos hq.pos (Tree.prime p).pos).ne')).mp s

#print axioms must_raise
#print axioms cost_at
end
end Torus.Mirror.Spin
