import TorusFiveBurstBlock
namespace Torus.Distribution
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a b x y : ℕ} {S T:Finset ℕ}




variable {G:Finset (Finset ℕ)}

structure Bands (D Y:ℕ) (G:Finset (Finset ℕ)) : Prop where
  good : ∀S∈G,∃d:ℕ,D≤d ∧ d^32≤Y ∧ Packet d S
  dis : ∀S∈G,∀T∈G,S≠T→Disjoint S T

theorem Packet.member (pd:64≤D) (g:Packet D S) : S.Nonempty := by
  by_contra! h
  have :=g.2
  rw [h] at this
  have gt:0<D^32:=Nat.pow_pos (by omega)
  simp [mass] at this
  omega

theorem bands (pd:64≤D) (t:ℕ) :
    ∃ G:Finset (Finset ℕ), G.card=t ∧ Bands D (D^(32^t)) G := by
  induction t with
  | zero=>exact ⟨∅,by simp,⟨by simp,by simp⟩⟩
  | succ t ih =>
    obtain ⟨G,sz,h⟩:=ih
    let B:=D^(32^t)
    have db:D≤B:=Nat.le_pow (by positivity)
    have pb:64≤B:=by omega
    obtain ⟨S,good,c⟩:=ignored (by omega:1<B)
    have new:Packet B S:=⟨good,c⟩
    have right (T) (ht:T∈G) : Disjoint T S := by
      obtain ⟨d,_,le,g⟩:=h.good T ht
      exact disjoint_left.mpr fun p hp u=>(good p u).2.1.not_ge ((g.1 p hp).2.2.trans le)
    have no:S∉G:=fun s=>by
      obtain ⟨p,hp⟩:=new.member pb
      exact disjoint_left.mp (right S s) hp hp
    rw [pow_succ 32,pow_mul]
    refine ⟨insert S G,by rw [card_insert_of_notMem no,sz],⟨?_,?_⟩⟩
    · intro T ht
      rcases mem_insert.mp ht with rfl|u
      · exact ⟨B,db,le_rfl,new⟩
      obtain ⟨d,v,e,w⟩:=h.good T u
      exact ⟨d,v,e.trans (Nat.le_pow (by decide)),w⟩
    intro T ht U hu ne
    rcases mem_insert.mp ht with rfl|v <;> rcases mem_insert.mp hu with rfl|w
    · contradiction
    · exact (right _ w).symm
    · exact right _ v
    exact h.dis _ v _ w ne

def bundle (G:Finset (Finset ℕ)) (m:ℕ) := ∑ S∈G,(score S m).descFactorial 7
def sumK (G:Finset (Finset ℕ)) (N:ℕ) := ∑ S∈G,hitsK S 7 N

theorem sum_bundle (G:Finset (Finset ℕ)) (N:ℕ) :
    ∑m∈upto N,bundle G m=sumK G N := by unfold bundle sumK hitsK;rw [sum_comm]

theorem Bands.low (pd:64≤D) (h:Bands D Y G) (big:Y^7≤N) :
    G.card*N ≤ 8^7*sumK G N := by
  rw [sumK,mul_sum,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro S hs
  obtain ⟨d,v,e,w⟩:=h.good _ hs
  exact w.lower (pd.trans v) ((Nat.pow_le_pow_left e _).trans big)

theorem Bands.high (pd:64≤D) (h:Bands D Y G) (N:ℕ) :
    sumK G N ≤ G.card*(64^7*N) := by
  rw [←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro S hs
  obtain ⟨d,v,_,w⟩:=h.good _ hs
  exact hitsK_upper (by omega:1<d) w.1 7 N

#print axioms bands
#print axioms Bands.low
end Torus.Distribution
