import TorusFiveArborWordBand
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

namespace Fan
open Torus.Compression.Sums
variable {F₀ G:ι→ℤ} {I J K E:Finset ι} {α β γ δ μ ν ξ:ZMod p} {c₀ t₀:ℤ}

namespace Build
variable {x y z:ℤ×ℕ} {a₁ a₂ a₃:ℕ} {v₁ v₂:ℤ}

def Admits (p k a b c:ℕ) [Fact p.Prime]:Prop:=
  ∃(ι:Type) (F G:ι→ℤ) (I J K E:Finset ι) (α β γ:ZMod p),
    Clear p k F G E ∧ Fixed F I α ∧ Fixed F J β ∧ Fixed F K γ ∧
    I⊆E ∧ J⊆E ∧ K⊆E ∧ I.card=a ∧ J.card=b ∧ K.card=c ∧ α≠β ∧ β≠γ ∧ γ≠α

theorem upper (D:d<k) (H:(a-1)/p^d<p^(k-d)):a≤p^k:=by
  rw [Nat.div_lt_iff_lt_mul (pow_pos (Fact.out:p.Prime).pos _),←pow_add,Nat.sub_add_cancel D.le] at H
  omega

theorem achieve (hp:2<p) (V:Rounded p k a₁ a₂ a₃):Admits p k a₁ a₂ a₃:=by
  obtain ⟨d,D,H⟩:=V
  have P:¬(p:ℤ)∣2:=by
    intro N
    exact hp.not_ge (Nat.le_of_dvd (by decide:0<2)
      (Int.natCast_dvd_natCast.mp (show (p:ℤ)∣↑(2:ℕ) by simpa using N)))
  obtain ⟨W,W₂⟩:=Pencil.inverse P k
  have:=Nat.zero_le ((a₁-1)/p^d)
  have:=Nat.zero_le ((a₂-1)/p^d)
  have:=Nat.zero_le ((a₃-1)/p^d)
  have J:=clear D W₂ H (upper D (by omega)) (upper D (by omega)) (upper D (by omega))
  have L (r:ℤ) (a:ℕ):Fixed Prod.fst (band r a) (r:ZMod p):=by
    intro x X
    exact congrArg (fun z:ℤ=>(z:ZMod p)) (mem_band.mp X).1
  refine ⟨_,_,_,_,_,_,_,_,_,_,J,L _ _,L _ _,L _ _,subset_union_left,
    subset_union_left.trans subset_union_right,subset_union_right.trans subset_union_right,
    count _ _,count _ _,count _ _,by simp,by simp,?_⟩
  rw [Ne,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
  simpa using P

theorem exact_sizes (hp:2<p) (A:0<a₁) (B:0<a₂) (C:0<a₃):
    Admits p k a₁ a₂ a₃ ↔ Rounded p k a₁ a₂ a₃:=by
  refine ⟨?_,achieve hp⟩
  rintro ⟨ι,F,G,I,J,K,E,α,β,γ,P,X,Y,Z,H,L,U,rfl,rfl,rfl,V,W,T⟩
  exact (fit_iff A B C).mp (fit ι k P X Y Z H L U
    (card_pos.mp A) (card_pos.mp B) (card_pos.mp C) V W T)

#print axioms achieve
#print axioms exact_sizes

end Build

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
