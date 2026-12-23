import TorusFiveRankCost
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

def repeated (N:ℕ) := (range N).biUnion fun i=>(range N).image (fun j=>(1+i+1)^(j+2))

theorem geometric (big:2≤p) (d k X:ℕ) :
    (∑j∈range k,X/p^(j+d))+2*(X/p^(k+d)) ≤ 2*(X/p^d):=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,show k+1+d=k+d+1 by omega,pow_succ,←Nat.div_div_eq_div_mul]
    have g:2*(X/p^(k+d)/p) ≤ X/p^(k+d) :=
      (Nat.mul_le_mul_right _ big).trans (Nat.mul_div_le _ _)
    omega

theorem repeated_cost (N:ℕ) : Cost (repeated N) 2:=by
  intro X
  apply (unite_le _ _ _).trans
  apply le_trans _ (Nat.mul_le_mul_left 2 (show (∑i∈range N,X/(1+i+1)^2)≤X by
    simpa using (Nat.le_add_right _ _).trans (sq_sum Nat.one_pos X N)))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  exact (image_le _ _ _).trans ((Nat.le_add_right _ _).trans (geometric (by omega) _ _ _))

theorem mem_repeated (hp:2≤p) (ha:2≤a) (hle:p^a≤N) : p^a∈repeated N:=by
  have v: p≤N:=(Nat.le_pow (by omega:0<a)).trans hle
  have g:a<N:=Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left hp _).trans hle)
  exact mem_biUnion.mpr ⟨p-2,mem_range.mpr (by omega),mem_image.mpr
    ⟨a-2,mem_range.mpr (by omega),by rw [show 1+(p-2)+1=p by omega,show a-2+2=a by omega]⟩⟩

def factors (N:ℕ) := primesUp N ∪ repeated N

theorem factors_cost (le:N≤scaleTop t) : Cost (factors N) (rate t+2):=by
  apply Cost.add _ (repeated_cost N)
  exact fun X=>upper_mass t X (fun _ h=>⟨(up_iff.mp h).1,(up_iff.mp h).2.trans le⟩)

def packs (N:ℕ) : ℕ→Finset ℕ
  | 0 => {1}
  | k+1 => join (factors N) (packs N k)

theorem packs_cost (le:N≤scaleTop t) (k:ℕ) : Cost (packs N k) ((rate t+2)^k):=by
  induction k with
  | zero => intro X; simp [packs,mass]
  | succ k ih =>
    rw [packs,pow_succ]
    exact (factors_cost le).combine ih

theorem prod_mem {f:ℕ→ℕ} (h:∀q∈S,f q∈factors N) : (∏q∈S,f q)∈packs N S.card:=by
  induction S using Finset.induction_on with
  | empty => simp [packs]
  | @insert q S out ih =>
    rw [card_insert_of_notMem out,prod_insert out,packs]
    exact mem_join (h q (mem_insert_self _ _)) (ih (fun _ z=>h _ (mem_insert_of_mem z)))

#print axioms packs_cost

end Torus.Distribution.Rank
