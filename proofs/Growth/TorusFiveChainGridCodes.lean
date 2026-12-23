import TorusFiveChainGridSearch
import TorusFiveChainGridBill
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem marks : ∀ i:Fin 4096,
    ((tile harsh).testBit i=true→8≤weight (i.val%16) (i.val/32%16)) ∧
    ((tile soft).testBit i=true→i.val%2=0 ∧ i.val/32%4=0 ∧ 4≤weight (i.val%16) (i.val/32%16)) ∧
    ((tile broad).testBit i=true→i.val%4=0 ∧ i.val/32%4=0) ∧
    ((tile narrow).testBit i=true→i.val%4=0 ∧ i.val/32%8=4):=by decide +kernel

set_option maxHeartbeats 10000000 in
theorem code_hit : ∀ x:Fin 16,∀ y:Fin 64,
    (x.val%2=0→y.val%4=0→act0.testBit (ix x y)=true) ∧
    (x.val%2=0→y.val%4=2→act1.testBit (ix x y)=true) ∧
    (x.val%2=1→y.val%4=0→act2.testBit (ix x y)=true) ∧
    (x.val%2=1→y.val%4=2→act3.testBit (ix x y)=true):=by decide +kernel

variable (B:Board) {i j k:I23}

theorem Board.key_lt (i:I23) : B.key i<2048:=by
  obtain ⟨x,y,hx,hy,e,_⟩:=coords (B.pt i)
  unfold key;rw [e,ix];omega

theorem Board.gaps (i j:I23) :
    gap (B.key i) (B.key j)<4096 ∧
    (gap (B.key i) (B.key j))%16=((B.x j-B.x i)%16).toNat ∧
    gap (B.key i) (B.key j)/32%16=((B.y j-B.y i)%16).toNat:=by
  obtain ⟨x,y,hx,hy,e,h,q⟩:=coords (B.pt i)
  obtain ⟨u,v,hu,hv,g,w,t⟩:=coords (B.pt j)
  unfold gap key Board.x Board.y
  rw [e,g,ix,ix]
  omega

theorem Board.event (i j:I23) :
    ((tile harsh).testBit (gap (B.key i) (B.key j))=true→8≤B.cost i j) ∧
    ((tile soft).testBit (gap (B.key i) (B.key j))=true→B.x i%2=B.x j%2 ∧ B.y i%4=B.y j%4 ∧ 4≤B.cost i j) ∧
    ((tile broad).testBit (gap (B.key i) (B.key j))=true→B.x i%4=B.x j%4 ∧ B.y i%4=B.y j%4) ∧
    ((tile narrow).testBit (gap (B.key i) (B.key j))=true→B.x i%4=B.x j%4 ∧ B.y i%8≠B.y j%8):=by
  obtain ⟨a,b,c⟩:=B.gaps i j
  have E:=marks ⟨_,a⟩
  dsimp only at E
  rw [b,c,←B.wt] at E
  obtain ⟨p,q,r,s⟩:=E
  exact ⟨p,fun h=>by have:=q h;omega,fun h=>by have:=r h;omega,
    fun h=>by have:=s h;omega⟩

#print axioms Board.event
end

end Torus.Chain
