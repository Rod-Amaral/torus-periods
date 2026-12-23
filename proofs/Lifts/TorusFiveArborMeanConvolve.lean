import TorusFiveArborMeanForm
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

variable {L Q:Form p}

noncomputable def center (A:Finset (ZMod p)):ZMod p:=(∑x∈A,x)/A.card

theorem cast_nonzero (P:0<r) (K:r<p):(r:ZMod p)≠0:=by
  intro V
  exact K.not_ge (Nat.le_of_dvd P ((ZMod.natCast_eq_zero_iff r p).mp V))

theorem data (E:A₀.card=r+1) (K:r+1<p):∃L:Form p,Data A₀ L r (center A₀):=by
  obtain ⟨L,V,B,F,G⟩:=interpolate A₀ r E
  refine ⟨L,V,B,by rw [F];exact one_ne_zero,?_⟩
  have P:=cast_nonzero (by omega:0<r+1) K
  rw [G,F,mul_one,center,E,mul_div_cancel₀ _ P]

noncomputable def conv (L Q:Form p):Form p where
  toFun f:=L (fun x=>Q (fun y=>f (x+y)))
  map_add' f g:=by
    rw [←map_add]
    congr 1
    ext x
    simp only [Pi.add_apply,←map_add]
    rfl
  map_smul' c f:=by
    change _ = c • L (fun x=>Q (fun y=>f (x+y)))
    rw [←map_smul]
    congr 1
    ext x
    simp only [Pi.smul_apply,←map_smul]
    rfl

theorem conv_loc (A:Supports A₀ L) (B:Supports B₀ Q):Supports (A₀+B₀) (conv L Q):=by
  intro f g E
  apply A
  intro x X
  apply B
  exact fun _ Y=>E _ (mem_add.mpr ⟨_,X,_,Y,rfl⟩)

theorem one_term (Q:Form p) (x:ZMod p) (n i:ℕ):
    Q (fun y=>x^i*y^(n-i)*n.choose i)=x^i*moment Q (n-i)*n.choose i:=by
  rw [mul_comm _ (n.choose i:ZMod p),←mul_assoc]
  change _=((n.choose i:ZMod p)*x^i) • Q (fun y=>y^(n-i))
  rw [←map_smul]
  congr 1
  ext y
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem conv_power (L Q:Form p) (n:ℕ):
    moment (conv L Q) n=∑i∈range (n+1),moment L i*moment Q (n-i)*n.choose i:=by
  change L (fun x=>Q (fun y=>(x+y)^n))=_
  have R (x:ZMod p):Q (fun y=>(x+y)^n)=
      ∑i∈range (n+1),x^i*moment Q (n-i)*n.choose i:=by
    rw [show (fun y:ZMod p=>(x+y)^n)=
      ∑i∈range (n+1),fun y:ZMod p=>x^i*y^(n-i)*n.choose i by
        ext y
        simp only [Finset.sum_apply,add_pow],map_sum]
    exact sum_congr rfl fun _ _=>one_term _ _ _ _
  rw [show (fun x=>Q (fun y=>(x+y)^n))=
      ∑i∈range (n+1),fun x:ZMod p=>x^i*moment Q (n-i)*n.choose i by
        ext x
        simp only [Finset.sum_apply,R],map_sum]
  apply sum_congr rfl
  intro i _
  rw [show moment L i*moment Q (n-i)*n.choose i=(moment Q (n-i)*n.choose i) • L (fun x=>x^i)
    by rw [smul_eq_mul,moment];ring,←map_smul]
  congr 1
  ext x
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
