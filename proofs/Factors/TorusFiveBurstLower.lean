import TorusFiveBurstMoment
namespace Torus.Distribution
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a b x y : ℕ} {S T:Finset ℕ}



def Packet (D:ℕ) (S:Finset ℕ) :=
  (∀ p∈S,p.Prime ∧ D<p ∧ p≤D^32) ∧ D^32≤2*mass S (D^32)

theorem Packet.pay (pd:64≤D) (g:Packet D S) (N:ℕ) (ge:D^32≤N) : N≤4*mass S N := by
  have sub:S⊆upto N:=fun p h=>mem_upto.mpr ⟨(g.1 p h).1.pos,(g.1 p h).2.2.trans ge⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega:0<D) (n:=32))
  have c:=Nat.mul_le_mul_left N g.2
  have m:=scale sub (D^32)
  nlinarith only [c,m]

theorem hitsK_lower (pd:64≤D) (good:∀ p∈S,p.Prime ∧ D<p ∧ p≤D^32)
    (pay:∀ M:ℕ,D^32≤M → (8+k)*M≤64*mass S M) (ge:(D^32)^k≤N) :
    N≤8^k*hitsK S k N := by
  induction k generalizing S N with
  | zero=>simp [hitsK,size_upto]
  | succ k ih =>
    have pr:=fun q h=>(good q h).1
    rw [pow_succ] at ge
    have big:D^32≤N:=(Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.pow_pos (by omega:0<D)))).trans ge
    have size:=pay N big
    have first:N≤8*mass S N:=by rw [add_mul] at size;omega
    rw [hitsK_rec pr,pow_succ',mul_assoc]
    apply first.trans
    apply Nat.mul_le_mul_left
    rw [mass,mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨pp,g,h⟩:=good p hp
    refine ih (fun q u=>good q (mem_of_mem_erase u)) ?_
      ((Nat.le_div_iff_mul_le pp.pos).mpr ((Nat.mul_le_mul_left _ h).trans ge))
    intro M hM
    have lt:64*(M/p)≤M:=(Nat.mul_le_mul_right _ (show 64≤p by omega)).trans
      (Nat.mul_div_le _ _)
    have v:=pay M hM
    have split:mass S M=M/p+mass (S.erase p) M :=
      (add_sum_erase S (fun x=>M/x) hp).symm
    rw [split,show 8+(k+1)=8+k+1 by omega,Nat.succ_mul] at v
    omega

theorem Packet.lower (pd:64≤D) (g:Packet D S) (ge:(D^32)^7≤N) : N≤8^7*hitsK S 7 N :=
  hitsK_lower pd g.1 (fun m u=>by have:=g.pay pd m u;omega) ge

#print axioms Packet.lower
end Torus.Distribution
