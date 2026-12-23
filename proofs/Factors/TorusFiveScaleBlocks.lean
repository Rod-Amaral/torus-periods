import TorusFiveScaleTails
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

theorem scale (sub:S⊆upto N) (Y:ℕ) : N*mass S Y ≤ 2*Y*mass S N := by
  rw [mass,mass,mul_sum,mul_sum]
  apply sum_le_sum
  intro p h
  obtain ⟨pos,le⟩ := mem_upto.mp (sub h)
  have f : N ≤ 2*p*(N/p) := by
    have e := Nat.lt_div_mul_add (a:=N) pos
    have c := Nat.le_mul_of_pos_left p (Nat.div_pos le pos)
    rw [mul_assoc,mul_comm p]
    omega
  calc
    _ ≤ 2*p*(N/p)*(Y/p) := Nat.mul_le_mul_right _ f
    _ = 2*(p*(Y/p))*(N/p) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.mul_div_le _ _))

theorem ignored (pd:1<D) :
    ∃ S:Finset ℕ,(∀ p∈S,p.Prime ∧ D<p ∧ p≤D^32) ∧ D^32≤2*mass S (D^32) := by
  let N := D^32
  let S := (upto N).filter (fun p => p.Prime ∧ D<p)
  let A := (upto N).filter (fun m => score S m=0)
  have size : 16≤N := le_trans (by decide : 16≤2^32) (Nat.pow_le_pow_left pd 32)
  have fine (m:ℕ) (hm:m∈A) (p:ℕ) (pr:p.Prime) (d:p∣m) : p≤D := by
    obtain ⟨mem,e⟩ := mem_filter.mp hm
    obtain ⟨pos,le⟩ := mem_upto.mp mem
    by_contra! no
    have hs : p∈S := mem_filter.mpr ⟨mem_upto.mpr ⟨pr.pos,(Nat.le_of_dvd pos d).trans le⟩,pr,no⟩
    have lt : 0<score S m := card_pos.mpr ⟨p,mem_filter.mpr ⟨hs,d⟩⟩
    omega
  have sm := sparse (Y:=D) (K:=1) (D:=4) (by omega : 1<N) (by omega)
    (by rw [pow_one]) size (by decide) (filter_subset _ (upto N)) fine (by decide)
  have rest : ((upto N).filter (fun m => ¬score S m=0)).card ≤ mass S N := by
    rw [←total,card_filter]
    apply sum_le_sum
    intro m _
    split <;> omega
  have sz := card_filter_add_card_filter_not (s:=upto N) (fun m => score S m=0)
  rw [size_upto] at sz
  change 4*((upto N).filter (fun m => score S m=0)).card≤2*N at sm
  refine ⟨S,?_,show N≤2*mass S N by omega⟩
  intro p hp
  obtain ⟨h,pr,lt⟩ := mem_filter.mp hp
  exact ⟨pr,lt,(mem_upto.mp h).2⟩

theorem many (pd:1<D) (large:D^(32^t)≤N) :
    ∃ S:Finset ℕ,(∀ p∈S,p.Prime ∧ D<p ∧ p≤D^(32^t)) ∧ t*N≤4*mass S N := by
  induction t with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ t ih =>
    rw [pow_succ 32, pow_mul] at large ⊢
    let B := D^(32^t)
    have db : D≤B := Nat.le_pow (by positivity)
    have hi : B≤N := (Nat.le_pow (by decide:0<32)).trans large
    obtain ⟨S,hS,l⟩ := ih hi
    obtain ⟨T,hT,g⟩ := ignored (show 1<B by omega)
    have dis : Disjoint S T := disjoint_left.mpr fun _ h k => (hT _ k).2.1.not_ge (hS _ h).2.2
    have sub : T⊆upto N := fun _ h => mem_upto.mpr ⟨(hT _ h).1.pos,((hT _ h).2.2).trans large⟩
    have e : N≤4*mass T N := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0<B) (n:=32))
      have c := Nat.mul_le_mul_left N g
      have m := scale sub (B^32)
      nlinarith only [c,m]
    refine ⟨S∪T,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with h|h
      · exact ⟨(hS _ h).1,(hS _ h).2.1,(hS _ h).2.2.trans (Nat.le_pow (by decide))⟩
      exact ⟨(hT _ h).1,db.trans_lt (hT _ h).2.1,(hT _ h).2.2⟩
    rw [mass,sum_union dis,Nat.succ_mul]
    unfold mass at e l
    omega

#print axioms many
end Torus.Distribution
