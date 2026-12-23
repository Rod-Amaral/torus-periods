import TorusFiveArborScreenCount
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

namespace Mean
open scoped Pointwise
variable {A₀ B₀ C₀:Finset (ZMod p)} {q u₁ v₁ t₁:ZMod p} {i₁ j₁:ℕ}

abbrev Form (p:ℕ) [Fact p.Prime] := (ZMod p→ZMod p) →ₗ[ZMod p] ZMod p
variable {L Q:Form p}
def moment (L:Form p) (j:ℕ):ZMod p:=L (fun x=>x^j)
def Supports (A:Finset (ZMod p)) (L:Form p):Prop:=
  ∀f g:ZMod p→ZMod p,(∀x∈A,f x=g x) → L f=L g

structure Data (A:Finset (ZMod p)) (L:Form p) (r:ℕ) (u:ZMod p):Prop where
  loc : Supports A L
  small : ∀j<r,moment L j=0
  first : moment L r≠0
  second : moment L (r+1)=(r+1:ℕ)*u*moment L r

def atPoint (q:ZMod p):Form p where
  toFun f:=f q
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

noncomputable def enlarge (L:Form p) (q:ZMod p):Form p where
  toFun f:=L (fun x=>(f x-f q)/(x-q))
  map_add' f g:=by
    rw [←map_add]
    congr 1
    ext x
    simp only [Pi.add_apply]
    ring
  map_smul' c f:=by
    change _ = c • L (fun x=>(f x-f q)/(x-q))
    rw [←map_smul]
    congr 1
    ext x
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

theorem enlarge_loc (H:Supports A₀ L) (q:ZMod p):Supports (insert q A₀) (enlarge L q):=by
  intro f g E
  apply H
  intro x X
  rw [E x (mem_insert_of_mem X),E q (mem_insert_self _ _)]

theorem enlarge_zero (L:Form p) (q:ZMod p):moment (enlarge L q) 0=0:=by
  change L (fun x=>(x^0-q^0)/(x-q))=0
  simp
  exact map_zero L

theorem raise (H:Supports A₀ L) (V:q∉A₀) (j:ℕ):
    moment (enlarge L q) (j+1)=moment L j+q*moment (enlarge L q) j:=by
  change L (fun x=>(x^(j+1)-q^(j+1))/(x-q))=
    L (fun x=>x^j)+q • L (fun x=>(x^j-q^j)/(x-q))
  rw [←map_smul,←map_add]
  apply H
  intro x X
  have B:x-q≠0:=sub_ne_zero.mpr (fun K=>V (K ▸ X))
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem interpolate (A:Finset (ZMod p)) (r:ℕ) (H:A.card=r+1):
    ∃L:Form p,Supports A L ∧ (∀j<r,moment L j=0) ∧ moment L r=1 ∧
      moment L (r+1)=∑x∈A,x:=by
  induction r generalizing A with
  | zero=>
    obtain ⟨x,rfl⟩:=card_eq_one.mp H
    exact ⟨atPoint x,fun _ _ K=>K _ (mem_singleton_self _),by intro j J;omega,
      pow_zero _,by simp [moment,atPoint]⟩
  | succ r ih=>
    obtain ⟨x,X⟩:=card_pos.mp (by omega:0<A.card)
    obtain ⟨L,V,B,E,F⟩:=ih (A.erase x) (by rw [card_erase_of_mem X,H];omega)
    have R:=raise V (notMem_erase x A)
    have T:∀j<r+1,moment (enlarge L x) j=0:=by
      intro j J
      induction j with
      | zero=>exact enlarge_zero _ _
      | succ j ih=>rw [R,B _ (by omega),ih (by omega),mul_zero,add_zero]
    have K:moment (enlarge L x) (r+1)=1:=by rw [R,E,T _ (by omega),mul_zero,add_zero]
    refine ⟨enlarge L x,by simpa only [insert_erase X] using enlarge_loc V x,T,K,?_⟩
    rw [R,F,K,mul_one,add_comm]
    exact add_sum_erase A (fun y=>y) X

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
