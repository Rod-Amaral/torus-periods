import TorusFiveFairGrant
namespace Torus.Duplex.Fair
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod 3} {x y:ZMod 2}

variable {F:Board a b t} {i j:Fin t} {z:ZMod (3^b)}
theorem take_one (h:z∈F.keys x) (y:ZMod 2) : 0<(F.grant x y z).card := by
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  exact card_pos.mpr ⟨_,mem_grant.mpr ⟨i,hi,e,0,rfl,Or.inr rfl⟩⟩

theorem take_all (hi:i∈F.G) (e:F.e (i,x)=z) (h:z∈F.keys y) :
    (F.pal (i,x)).card ≤ (F.grant x y z).card := by
  apply card_le_card
  intro s hs
  obtain ⟨u,_,rfl⟩ := mem_image.mp hs
  exact mem_grant.mpr ⟨i,hi,e,u,rfl,Or.inl h⟩

theorem local_share (F:Board a b t) (xy:x≠y) (z:ZMod (3^b)) :
    (if z∈F.keys x then 3 else 0)+(if z∈F.keys y then 3 else 0) ≤
      (F.grant x y z).card+(F.grant y x z).card+2 := by
  by_cases m:z∈F.keys x
  · have := take_one m y
    by_cases n:z∈F.keys y
    · obtain ⟨i,hi,e⟩ := mem_image.mp m
      obtain ⟨j,hj,g⟩ := mem_image.mp n
      have g₁ := take_all hi e n
      have g₂ := take_all hj g m
      have c := cost (show (i,x)≠(j,y) by simp [xy]) (both hi x) (both hj y) (e.trans g.symm)
      rw [ite_eq_left m,ite_eq_left n]
      omega
    rw [ite_eq_left m,ite_eq_right n];omega
  by_cases n:z∈F.keys y
  · have := take_one n x
    rw [ite_eq_right m,ite_eq_left n];omega
  rw [ite_eq_right m,ite_eq_right n];omega

theorem budget (F:Board a b t) : 3*F.G.card ≤ 2^a+3^b := by
  have H := sum_le_sum (s:=univ) (fun z (_:z ∈ (univ:Finset (ZMod (3^b)))) =>
    local_share F (by decide : (0:ZMod 2)≠1) z)
  have w (x:ZMod 2) : (∑ z:ZMod (3^b), if z ∈ F.keys x then 3 else 0)=F.G.card*3 := by
    rw [sum_ite_mem univ (F.keys x) (fun _ => 3),univ_inter,sum_const,smul_eq_mul,F.keys_card]
  rw [sum_add_distrib,w,w,sum_add_distrib,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul] at H
  have u := grants F (by decide : (0:ZMod 2)≠1)
  have v := grants F (by decide : (1:ZMod 2)≠0)
  omega

theorem limits (F:Board a b t) : 15*t ≤ 2^a+13*3^b := by
  have := budget F
  have := F.retained
  omega

theorem limits_labels (ht:3≤t) (h:Labels 6 (2^a*3^(b+1)) t) :
    15*t ≤ 2^a+13*3^b := by
  obtain ⟨F⟩ := from_labels ht h
  exact limits F

#print axioms limits_labels
end Torus.Duplex.Fair
