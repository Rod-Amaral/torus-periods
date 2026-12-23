import TorusFiveArborMeanAverage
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

open Torus.Decomposition
variable {F G:ℕ→ZMod p} {C₁ C₂ C₃:ZMod p}

noncomputable def width (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ) (c:ZMod p):ℕ:=
  if c=0 then 1 else (members p a d z x).card

theorem distinct_terms (P:Low p a d z w) (V:Avoid p a d z w)
    (U:Outer p a d z x S) (K:q≠0):
    Set.InjOn (fun i=>q*digit p a d w S i) (members p a d z x):=by
  intro i I j J E
  obtain ⟨X,A⟩:=member.mp I
  obtain ⟨Y,B⟩:=member.mp J
  have C:=A.past B
  by_contra G
  have W:=(P.same X Y C).meet S
  exact V _ X _ Y G C.1 S ((equal W).mpr (mul_left_cancel₀ K E)) (A.reverse.transfer U)

theorem term_info (P:Low p a d z w) (V:Avoid p a d z w)
    (X:x<p^(a+1)) (U:Outer p a d z x S) (q:ZMod p):
    (terms p a d z w x S q).card=width p a d z x q ∧
    center (terms p a d z w x S q)=q*(bias p a d z S x+avg p a d z (Digit.last p a d w) x):=by
  rw [←projection P]
  by_cases K:q=0
  · have E:terms p a d z w x S q={0}:=by
      ext i
      rw [terms,mem_image,mem_singleton]
      exact ⟨fun ⟨_,_,G⟩=>by rw [←G,K,zero_mul],fun G=>⟨x,own X _ _,by rw [G,K,zero_mul]⟩⟩
    rw [E,one,card_singleton,width,ite_eq_left K,K,zero_mul]
    exact ⟨rfl,rfl⟩
  have J:=distinct_terms P V U K
  rw [terms,center,card_image_of_injOn J,sum_image J,width,ite_eq_right K,avg,←mul_sum,mul_div_assoc]
  exact ⟨rfl,rfl⟩

def Orders (p r:ℕ) (b:ZMod p):Prop:=
  r≤p+1 ∧ (r=p+1 → b=0) ∧ (r=3 → b≠0)

noncomputable def capacity (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x y o e:ℕ):ℕ:=
  width p a d z x (factor p e y o)+width p a d z y (factor p e o x)+
    width p a d z o (factor p e x y)

noncomputable def linear (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (F:ℕ→ZMod p)
    (x y o e:ℕ) (S:ℤ):ZMod p:=
  factor p e y o*(bias p a d z S x+F x)+factor p e o x*(bias p a d z S y+F y)+
    factor p e x y*(bias p a d z S o+F o)

def System (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (F:ℕ→ZMod p):Prop:=
  ∀x y o e:ℕ,∀S:ℤ,Row p a d z x y o e S →
    Orders p (capacity p a d z x y o e) (linear p a d z F x y o e S)

theorem collapse (P:Low p a d z w) (V:Avoid p a d z w):
    Fold p a d z w Rules ↔ System p a d z (avg p a d z (Digit.last p a d w)):=by
  unfold Fold System
  refine forall_congr' fun x=>forall_congr' fun y=>forall_congr' fun o=>forall_congr' fun e=>
    forall_congr' fun S=>forall_congr' fun D=>?_
  obtain ⟨U,F⟩:=term_info P V D.left (S:=S) ⟨y,D.mid,D.xy,D.first⟩ (factor p e y o)
  obtain ⟨W,G⟩:=term_info P V D.mid (S:=S) ⟨x,D.left,mt Same.symm D.xy,D.first.swap⟩ (factor p e o x)
  obtain ⟨K,L⟩:=term_info P V D.right (S:=S) ⟨x,D.left,mt Same.symm D.xo,D.second.swap⟩ (factor p e x y)
  rw [Rules,U,W,K,F,G,L]
  rfl

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
