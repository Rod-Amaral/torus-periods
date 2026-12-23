import TorusFiveCosetSlot
namespace Torus.Paired.Braid
open Finset Tall Shear Torus.Dyadic
open scoped Classical
variable {a p n:ℕ} [Fact p.Prime] (B:Board a p n)

def Fixed (a p:ℕ) (f:Idx a p→Point) :=
  ∀ i j,key (a+1) (f i)=key (a+1) (f j) →
    low p (f i)=low p (f j) ∧ (col p (f i)=col p (f j) → i=j)

def Admits (a p:ℕ) (f:Idx a p→Point) (g:ZMod p→ZMod p) :=
  ∃ w:Word (a+1), IsWord w ∧
    ∀ i,col p (f i)=g (low p (f i)) → w (key (a+1) (f i))=high (a+1) (f i)

theorem Board.decode (co:Nat.Coprime 2 (p*n)) (ha:1≤a) (g:ZMod p→ZMod p) :
    Admits a p B.f g ∧ ∀ i j, B.X i=g (B.Y i) → B.X j=g (B.Y j) →
    key (a+1) (B.f i)=key (a+1) (B.f j) → i=j := by
  obtain ⟨e,he⟩:=B.independent g co ha
  unfold First at he
  rw [show a+1+a=2*(a+1)-1 by omega] at he
  obtain ⟨bij,w,hw,K⟩:=locate (by omega:0<a+1) he
  have U (i) (hi:B.X i=g (B.Y i)) : ∃ t,(e t).val=i:=by
    obtain ⟨t,ht⟩:=e.surjective ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    exact ⟨t,congrArg Subtype.val ht⟩
  constructor
  · refine ⟨w,hw,?_⟩
    intro i hi
    obtain ⟨t,rfl⟩:=U i hi
    exact K t
  intro i j hi hj d
  obtain ⟨t,rfl⟩:=U i hi
  obtain ⟨s,rfl⟩:=U j hj
  exact congrArg (fun x=>(e x).val) (bij.1 d)

theorem Board.fixed (co:Nat.Coprime 2 (p*n)) (ha:1≤a) : Fixed a p B.f := by
  intro i j eq
  have one (g:ZMod p→ZMod p) (x:B.X i=g (B.Y i)) (y:B.X j=g (B.Y j)) : i=j :=
    (B.decode co ha g).2 i j x y eq
  constructor
  · change B.Y i=B.Y j
    by_contra v
    have e:=one (fun u=>if u=B.Y i then B.X i else B.X j) (by simp) (by simp [Ne.symm v])
    exact v (congrArg B.Y e)
  intro x
  exact one (fun _=>B.X i) rfl x.symm

#print axioms Board.fixed
#print axioms Board.decode
end Torus.Paired.Braid
