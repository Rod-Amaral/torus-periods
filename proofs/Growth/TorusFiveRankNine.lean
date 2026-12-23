import TorusFiveRankTypical
import TorusFiveCoreFloor
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

noncomputable def missing (k N:ℕ) :=
  (layer k N).filter (fun m=>¬ HasSet m (m^2) (2*m))

theorem nine (pos:0<m) (le:m≤N/9) (out:3∉m.primeFactors)
    (card:m.primeFactors.card=k+1) : 9*m∈missing (k+2) N:=by
  have pm:1<9*m:=by omega
  have v:0<9*m:=by omega
  have pr:Nat.Prime 3:=by decide
  have g:(9*m).primeFactors=insert 3 m.primeFactors:=by
    rw [Nat.primeFactors_mul (by decide:9≠0) pos.ne',show Nat.primeFactors 9={3} by rw [show 9=3*3 from rfl,Nat.primeFactors_mul pr.ne_zero pr.ne_zero,pr.primeFactors,union_self],
      singleton_union]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_upto.mpr ⟨v,by omega⟩,
    by rw [g,card_insert_of_notMem out,card]⟩,?_⟩
  intro full
  have eq:tau (9*m) ((9*m)^2)=2*(9*m):=by
    have ub:=(tau_isGreatest pm (Nat.pow_pos v (n:=2))).2 full
    exact le_antisymm (tau_bound _ _) ub
  have multi:1<(9*m).factorization 3:=by
    rw [show 9=3^2 from rfl,Nat.factorization_mul (by decide:3^2≠0) pos.ne',
      add_apply,Nat.factorization_pow_self pr]
    omega
  have w:=Stack.repeat_cost v (Nat.pow_pos v) eq pr (by decide) multi
  rw [Nat.factorization_pow,smul_apply,smul_eq_mul] at w
  omega

theorem nine_tray (h:Surge.Stock (k+1) t Y (k+1) S) (cut:32≤Y) :
    (Surge.tray Y Y k S (N/9)).card≤(missing (k+2) N).card:=by
  rw [←card_image_of_injective _ (fun i j (e:9*i=9*j)=>Nat.eq_of_mul_eq_mul_left (by decide) e)]
  apply card_le_card
  intro x hx
  obtain ⟨m,hm,rfl⟩:=mem_image.mp hx
  obtain ⟨a,r,p,eq,pr,big,pos,_,sub,num⟩:=Surge.mem_tray hm
  have ban:p∉r.primeFactors:=fun z=>big.not_ge (h.1 p (sub z)).2.1
  have pf:m.primeFactors=insert p r.primeFactors:=by
    rw [eq,Nat.primeFactors_mul pos.ne' pr.ne_zero,pr.primeFactors,union_comm,singleton_union]
  apply nine a.1 a.2 _ (by rw [pf,card_insert_of_notMem ban,num])
  rw [pf]
  intro z
  rcases mem_insert.mp z with e|e
  · omega
  have :=(h.1 _ (sub e)).2.2
  omega

#print axioms nine_tray

end Torus.Distribution.Rank
