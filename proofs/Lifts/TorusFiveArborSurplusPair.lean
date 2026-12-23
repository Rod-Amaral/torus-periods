import TorusFiveArborSurplusPoint
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime]
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι}
variable {c:ι→ℕ}  {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Surplus
variable {x y u v w:ι→ZMod p} {t₀ u₀:ZMod p} {S T U E:Event ι p} {F G B C:Finset (Event ι p)}

def Stack (G:Finset (Event ι p)):Prop:=
  G.card=p ∧ ∀S∈G,∀T∈G,S≠T → ∀x,x∈S → x∉T

def Fan (G:Finset (Event ι p)):Prop:=
  G.card=p+1 ∧ (∃x,∀S∈G,x∈S) ∧
  ∀S∈G,∀T∈G,S≠T → ∀x,x∈S → x∈T → ∀U∈G,x∈U

theorem affect (V:Affine S) (X:x∈S) (Y:move x v 1∈S):¬Affects S v:=by
  rintro ⟨z,Z,t,N⟩
  apply N
  have E:=V z Z _ Y _ X t
  convert E using 1
  funext i
  simp [move]

theorem subeq (V:Affine S) (H:Crosses T) (D:Equation S) (Z₀:T.Nonempty) (Q:T⊆S):S=T:=by
  obtain ⟨v,A⟩:=proper D
  have W:Affects T v:=by
    by_contra N
    obtain ⟨z,Z⟩:=Z₀
    exact affect V (Q Z) (Q (stays N Z 1)) A
  apply Set.Subset.antisymm _ Q
  intro x X
  obtain ⟨t,K⟩:=H _ W x
  have B:=V.once A (Q K) (t₀:=t) (u₀:=0) (by rwa [zero_move])
  rwa [B,zero_move] at K

theorem pair_move (V:Affine T) (L:Affine S) (H:Crosses T) (D:Equation S)
    (I:S≠T) (X:x∈S) (Y:x∈T):∃v,Affects S v ∧ ¬Affects T v:=by
  have G:¬T⊆S:=fun Q=>I (subeq (S:=S) (T:=T) L H D ⟨_,Y⟩ Q)
  obtain ⟨y,Z,N⟩:=Set.not_subset.mp G
  let v:ι→ZMod p:=fun i=>y i-x i
  have B:move x v 1=y:=by funext i;simp [move,v]
  exact ⟨v,⟨x,X,1,by rwa [B]⟩,affect V Y (by rwa [B])⟩

end Surplus

end Repair

end Torus.Compression
