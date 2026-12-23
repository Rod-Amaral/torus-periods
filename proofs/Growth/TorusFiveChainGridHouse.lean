import TorusFiveChainGridLanes
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

variable {B:Board} {r t v:ℤ} {i j k:I23}

structure Quad (B:Board) (r t:ℤ) : Prop where
  big:15≤B.size
  four:(B.part r t).card=4
  neighbors:3≤(B.part r (2-t)).card

theorem Board.atLeast (B:Board) : 7≤(B.band 1).card:=by
  have a:=B.zone_limit (r:=0) (c:=0) (.inl rfl)
  have b:=B.zone_limit (r:=1) (c:=0) (.inl rfl)
  have c:=B.bisect 0
  have d:=B.sum
  omega

theorem Board.none_long (B:Board) (a:i∈B.part r t) (b:j∈B.part r t)
    (n:3≤(B.part r (2-t)).card) (ne:i≠j) :
    B.x i%16≠B.x j%16 ∧
    (B.x i%4=B.x j%4→B.y i%8=B.y j%8) ∧
    (B.x i%8=B.x j%8→B.y i%16=B.y j%16):=by
  have g:=B.atLeast
  have u:=(B.part_mem _ _ _).mp a
  have w:=(B.part_mem _ _ _).mp b
  have e:=B.neighbor_pair u.1.1 (w.2.trans u.2.symm) ne
  rw [B.opposite a] at e
  have F:∀x y:Fin 16,x.val%2=0→y.val%4=0→weight x y<4→
    x.val≠0 ∧ (x.val%4=0→y.val%8=0) ∧ (x.val%8=0→y.val=0):=by decide +kernel
  have l:=F ⟨((B.x j-B.x i)%16).toNat,by omega⟩ ⟨((B.y j-B.y i)%16).toNat,by omega⟩
  dsimp only at l
  rw [B.wt] at e
  specialize l (by omega) (by omega) (by omega)
  omega

theorem Quad.centered (g:Quad B r t) (a:i∈B.part r t) :
    (∀j∈B.part r t,B.x j%4=B.x i%4) ∨
    ∃j k l:I23,j∈B.part r t ∧ i≠j ∧ B.x j%4=B.x i%4 ∧
      k∈B.part r (2-t) ∧ l∈B.part r (2-t) ∧ k≠l ∧ B.x l%4=B.x k%4 ∧
      3≤(B.zone 1 (if B.x i%4=B.x k%4 then r else 1-r)).card:=by
  have A:=(B.part_mem _ _ _).mp a
  have rr:r=0∨r=1:=by omega
  have G:=B.by_house r (2-t)
  have H:=g.neighbors
  obtain ⟨v,hv⟩:∃v,2≤(B.house r (2-t) v).card:=by
    by_cases q:2≤(B.house r (2-t) r).card
    · exact ⟨_,q⟩
    exact ⟨r+2,by omega⟩
  obtain ⟨k,hk,l,hl,ne⟩:=one_lt_card.mp hv
  obtain ⟨K,xk⟩:=B.house_mem.mp hk
  obtain ⟨L,xl⟩:=B.house_mem.mp hl
  have Z:7≤(B.zone 1 r).card+(B.zone 1 (1-r)).card:=by
    have e:=B.atLeast
    have f:=B.bisect 1
    rcases rr with rfl|rfl <;> norm_num <;>omega
  have lim:=B.lane_limit a v
  by_cases q:3≤(B.zone 1 (if B.x i%4=v then r else 1-r)).card
  · right
    have U:3≤(B.zone 1 r).card ∧ 3≤(B.zone 1 (1-r)).card:=by
      split_ifs at q lim <;> omega
    have bound (z:ℤ) : (B.house r t z).card≤2:=by
      have P:=B.lane_limit K z
      rw [show 2-(2-t)=t by omega] at P
      split at P <;> omega
    have P:=B.by_house r t
    have O:=bound r
    have D:=bound (r+2)
    have W:=g.four
    have J:1<(B.house r t (B.x i%4)).card:=by
      rcases (by omega:B.x i%4=r ∨ B.x i%4=r+2) with e|e <;>rw [e] <;> omega
    obtain ⟨j,hj,b⟩:=exists_mem_ne J i
    exact ⟨j,k,l,(B.house_mem.mp hj).1,b.symm,(B.house_mem.mp hj).2,K,L,ne,xl.trans xk.symm,
      by rw [xk];exact q⟩
  left
  intro j hj
  have D:=(B.part_mem _ _ _).mp hj
  have V:=(B.part_mem _ _ _).mp K
  have p:=B.lane_limit hj v
  split_ifs at p q <;> omega

#print axioms Quad.centered
end

end Torus.Chain
