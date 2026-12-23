import TorusFiveSpinPacked
namespace Torus.Mirror
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

theorem average (S:Finset F) : ∑y:F,cost S y=S.card*(p-S.card) := by
  have g (x:F) : (univ.filter (fun y:F=>x+y∉S)).card=p-S.card := by
    let j:F≃F:=Equiv.addLeft x
    have e:univ.filter (fun y:F=>x+y∉S)= Sᶜ.map j.symm.toEmbedding:=by
      ext t
      simp [j]
    rw [e,card_map,card_compl,ZMod.card]
  unfold cost loss miss shift
  simp_rw [card_filter]
  rw [sum_comm]
  simp_rw [←card_filter,g]
  rw [sum_const,smul_eq_mul]

theorem large (ne:z≠0) (sm:cost S z≤e) (cheap:∀v∈W,cost S v≤e)
    (wide:p<k*W.card) (pe:0<e) (hd:p≤d*S.card) (room:4*d*(k*(4*e))<p) :
    3*p<4*S.card := by
  have c:=sum_le_sum (s:=univ) (fun y (_:y∈(univ:Finset F))=>
    (packed S ne sm cheap wide pe y).le)
  rw [average,sum_const,card_univ,ZMod.card,smul_eq_mul] at c
  have pos:= (Tree.prime p).pos
  have n:0<S.card:=Nat.pos_of_mul_pos_left (pos.trans_le hd)
  have f:4*(p-S.card)<p:=by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le S.card)
    nlinarith only [c,Nat.mul_le_mul_right (k*(4*e)) hd,Nat.mul_lt_mul_of_pos_right room n]
  omega

#print axioms large
end
end Torus.Mirror
