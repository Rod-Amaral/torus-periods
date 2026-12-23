import TorusFiveRidgeGrant
import TorusFiveRidgeColor
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

variable {F:Board q a b t} {i j:Fin t} {z:ZMod (q^b)}
variable [Fact q.Prime]

theorem take_one (h:z∈F.keys x) (y:ZMod 2) : 0<(F.grant x y z).card := by
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  exact card_pos.mpr ⟨_,mem_grant.mpr ⟨i,hi,e,0,rfl,Or.inr rfl⟩⟩

theorem take_all (hi:i∈F.G) (e:F.e (i,x)=z) (h:z∈F.keys y) :
    (F.pal (i,x)).card ≤ (F.grant x y z).card := by
  apply card_le_card
  intro s hs
  obtain ⟨u,_,rfl⟩ := mem_image.mp hs
  exact mem_grant.mpr ⟨i,hi,e,u,rfl,Or.inl h⟩

theorem local_share (F:Board q a b t) (big:89≤q) (xy:x≠y) (z:ZMod (q^b)) :
    (if z∈F.keys x then (2*q-1) else 0)+(if z∈F.keys y then (2*q-1) else 0) ≤
      (F.grant x y z).card+(F.grant y x z).card+2*(q-1) := by
  by_cases m:z∈F.keys x
  · have := take_one m y
    by_cases n:z∈F.keys y
    · obtain ⟨i,hi,e⟩ := mem_image.mp m
      obtain ⟨j,hj,g⟩ := mem_image.mp n
      have g₁ := take_all hi e n
      have g₂ := take_all hj g m
      rw [all_values big (P:=(i,x)) (Q:=(j,y)) xy (both hi x) (both hj y) (e.trans g.symm)] at g₁
      rw [all_values big (P:=(j,y)) (Q:=(i,x)) xy.symm (both hj y) (both hi x) (g.trans e.symm)] at g₂
      rw [ite_eq_left m,ite_eq_left n]
      omega
    rw [ite_eq_left m,ite_eq_right n];omega
  by_cases n:z∈F.keys y
  · have := take_one n x
    rw [ite_eq_right m,ite_eq_left n];omega
  rw [ite_eq_right m,ite_eq_right n];omega

theorem budget (F:Board q a b t) (big:89≤q) : (2*q-1)*F.G.card ≤ 2^a+(q-1)*q^b := by
  have odd:2<q:=by omega
  have H := sum_le_sum (s:=univ) (fun z (_:z ∈ (univ:Finset (ZMod (q^b)))) =>
    local_share F big (by decide : (0:ZMod 2)≠1) z)
  have w (x:ZMod 2) : (∑ z:ZMod (q^b), if z ∈ F.keys x then (2*q-1) else 0)=F.G.card*(2*q-1) := by
    rw [sum_ite_mem univ (F.keys x) (fun _ => 2*q-1),univ_inter,sum_const,smul_eq_mul,F.keys_card odd]
  rw [sum_add_distrib,w,w,sum_add_distrib,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul] at H
  have u := grants F odd (by decide : (0:ZMod 2)≠1)
  have v := grants F odd (by decide : (1:ZMod 2)≠0)
  rw [mul_comm (2*q-1)]
  rw [show q^b*(2*(q-1))=2*((q-1)*q^b) by ring] at H
  omega

#print axioms budget
end Torus.Duplex.Ridge
