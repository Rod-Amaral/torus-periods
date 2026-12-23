import TorusFiveChainGridMate
import TorusFiveChainGridPaired
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

variable {B:Board} {r t:ℤ} {i j:I23} {xs:List (ℕ×ℕ)} {l:List I23} {m:ℕ}

theorem fresh_soft (h:3≤(B.part r (2-t)).card) (e:i∈B.part r t) :
    B.Live false 0 i ∧ B.Go i soft:=by
  have a:=((B.part_mem _ _ _).mp e).1.1
  exact ⟨⟨a,by simp⟩,a,.inr (.inr ⟨rfl,B.atLeast,by rwa [B.opposite e]⟩)⟩

theorem Quad.trim (g:Quad B r t) (h:B.Records m r t)
    (a:i∈B.part r t) (b:j∈B.part r t) (ne:i≠j) (E:Agenda B false 0 xs l)
    (miss:∀k∈l,k∉B.part r t) :
    ∃v,Agenda B false 0 (List.replicate 2 (m,soft)++xs) v ∧
        ∀k∈v,(k∈B.part r t ∧ k≠i ∧ k≠j) ∨ k∈l:=by
  have h2:2≤(((B.part r t).erase i).erase j).card:=by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,b⟩),card_erase_of_mem a,g.four]
  obtain ⟨v,q,s⟩:=E.batch h (fun _ x=>fresh_soft g.neighbors x) miss 2
    (((B.part r t).erase i).erase j) (fun _ x=>(mem_erase.mp (mem_erase.mp x).2).2) h2
  refine ⟨v,q,fun k hk=>(s k hk).imp_left ?_⟩
  intro e
  obtain ⟨y,z⟩:=mem_erase.mp e
  obtain ⟨x,u⟩:=mem_erase.mp z
  exact ⟨u,x,y⟩

theorem Quad.partner (g:Quad B r t) (a:B.At i r t)
    (hr:r=0∨r=1) (ht:t=0∨t=2) :
    ∃j∈B.part r t, i≠j ∧ B.x j%16=8+r ∧ B.y j%16=t:=by
  have e:i∈B.part r t:=by
    rw [B.part_mem]
    obtain ⟨p,q⟩:=a;unfold Int.ModEq at p q
    omega
  obtain ⟨j,hj,n,f,y⟩:=g.mate e
  have b:=B.none_long e hj g.neighbors n
  obtain ⟨p,q⟩:=a;unfold Int.ModEq at p q
  exact ⟨j,hj,n,by omega,by omega⟩

theorem Board.flag (B:Board) (i:I23) : right3.testBit (B.key i)=true ↔
    B.x i%16=9 ∧ B.y i%16=2:=by
  have E:∀x:Fin 16,∀y:Fin 64,right3.testBit (ix x y)=true ↔ x.val=9 ∧ y.val%16=2:=by decide +kernel
  obtain ⟨x,y,hx,hy,e,h,q⟩:=coords (B.pt i)
  have f:=E ⟨x,hx⟩ ⟨y,hy⟩
  dsimp only at f
  unfold key Board.x Board.y;rw [e,f];omega

theorem Board.height_key (B:Board) (i:I23) (x y:ℤ) (hx:B.x i%16=x) (hy:B.y i%16=y) :
    B.key i=x.toNat+32*y.toNat ∨ B.key i=x.toNat+32*y.toNat+512 ∨
    B.key i=x.toNat+32*y.toNat+1024 ∨ B.key i=x.toNat+32*y.toNat+1536:=by
  unfold key at64 ix
  unfold Board.x at hx
  unfold Board.y at hy
  omega

#print axioms Quad.partner
end

end Torus.Chain
