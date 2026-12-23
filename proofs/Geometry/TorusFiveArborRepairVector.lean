import TorusFiveArborRepairAffine
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

variable {x y v₀:ι→ZMod p} {t₀ u₀:ZMod p} {S:Event ι p} {F G:Finset (Event ι p)}

def move (x v:ι→ZMod p) (t:ZMod p):ι→ZMod p:=fun i=>x i+t*v i

def Affects (S:Event ι p) (v:ι→ZMod p):Prop:=
  ∃x∈S,∃t,move x v t∉S

theorem still (A:¬Affects S v₀) (H:x∉S) (t:ZMod p):move x v₀ t∉S:=by
  intro V
  apply A
  refine ⟨_,V,-t,?_⟩
  have E:move (move x v₀ t) v₀ (-t)=x:=by
    ext i
    dsimp [move]
    ring
  rwa [E]

theorem Affine.once (H:Affine S) (A:Affects S v₀)
    (T:move x v₀ t₀∈S) (U:move x v₀ u₀∈S):t₀=u₀:=by
  by_contra N
  obtain ⟨w,W,b,B⟩:=A
  apply B
  have K:=H _ W _ T _ U (b/(t₀-u₀))
  have C:t₀-u₀≠0:=sub_ne_zero.mpr N
  convert K using 1
  funext i
  dsimp only [move]
  field_simp
  ring

def Avoids (F:Finset (Event ι p)) (x:ι→ZMod p):Prop:=
  ∀S∈F,x∉S

theorem scalar (H:∀S∈F,Affine S) (A:∀S∈F,Affects S v₀) (U:F.card<p)
    (x:ι→ZMod p):∃t,Avoids F (move x v₀ t):=by
  by_contra! R
  have B (t:ZMod p):∃S:F,move x v₀ t∈S.val:=by
    by_contra K
    exact R t (fun S G I=>K ⟨⟨S,G⟩,I⟩)
  choose f Z using B
  have I:Function.Injective f:=by
    intro t u L
    exact (Affine.once (H _ (f t).property) (A _ (f t).property) (Z t) (by rw [L];exact Z u))
  have V:=Fintype.card_le_of_injective f I
  rw [ZMod.card,Fintype.card_coe] at V
  exact U.not_ge V

#print axioms scalar

end Repair

end Torus.Compression
