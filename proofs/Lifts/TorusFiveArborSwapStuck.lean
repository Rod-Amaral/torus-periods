import TorusFiveArborSwapFrees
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

def AllOuter (p a d:ℕ) (z:ℕ→ℤ):Prop:=
  ∀q:ZMod p,∃x<p^(a+1),∃S:ℤ,Outer p a d z x S ∧ S≡q.val [ZMOD (p:ℤ)]

def Crowded (p a d:ℕ) (z:ℕ→ℤ):Prop:=
  ∃x<p^(a+1),∃y<p^(a+1),∃o<p^(a+1),x≠y ∧ x≠o ∧ y≠o ∧
    Bundle p a d z x y ∧ Bundle p a d z x o

def Fork (p a d:ℕ) (z:ℕ→ℤ):Prop:=
  ∃x<p^(a+1),∃y<p^(a+1),x≠y ∧ Bundle p a d z x y ∧
    ∃S T:ℤ,Outer p a d z x S ∧ Outer p a d z x T ∧ ¬S≡T [ZMOD (p:ℤ)]

def Stuck (p a d:ℕ) (z:ℕ→ℤ):Prop:=
  AllOuter p a d z ∨ Crowded p a d z ∨ Fork p a d z

theorem stuck_iff (D:0<d) (H:Feasible 3 (a+1) (a+1+(d+1)) z):
    Stuck 3 a d z ↔ ¬∃q,Frees 3 a d z q:=by
  simp_rw [criterion D H]
  constructor
  · rintro (V|V|V) ⟨q,M,B,S⟩
    · obtain ⟨i,X,R,N,E⟩:=V q
      exact M _ X _ N E
    · obtain ⟨i,X,j,Y,l,Z,I,J,K,T,U⟩:=V
      exact K (B i X j Y l Z I J T U)
    obtain ⟨i,X,j,Y,I,T,R,W,U,F,N⟩:=V
    exact N (S i X j Y I T R W U F)
  intro N
  by_cases B:Small 3 a d z
  · by_cases S:Single 3 a d z
    · left
      intro q
      have W:¬Omits 3 a d z q:=fun H=>N ⟨q,H,B,S⟩
      unfold Omits at W
      push Not at W
      exact W
    unfold Single at S
    push Not at S
    exact .inr (.inr S)
  unfold Small at B
  push Not at B
  obtain ⟨i,X,j,Y,l,Z,I,J,T,U,K⟩:=B
  exact .inr (.inl ⟨i,X,j,Y,l,Z,I,J,K,T,U⟩)

theorem obstruction (D:0<d) (H:Feasible 3 (a+1) (a+1+(d+1)) z) (hk:0<k)
    (B:n*(a+1+(d+1))+heightIndex 3 k<heightIndex 3 (n*(a+1)+k)):
    Stuck 3 a d z:=by
  apply (stuck_iff D H).mpr
  rintro ⟨q,w,_,F,L⟩
  rw [←Nat.add_assoc] at F
  rw [←Nat.add_assoc (a+1) d 1] at B
  exact B.not_ge (from_missing F L hk n)

theorem at27 (H:Feasible 3 3 7 z):Stuck 3 2 3 z:=by
  apply obstruction (n:=1) (k:=1) (by decide) H (by decide)
  rw [onePrice (by decide:2<3)]
  exact lt_of_lt_of_eq (by decide:1*(2+1+(3+1))+2<10) Torus.Pencil.Fuse.Wing.tenth.symm

theorem at243 (H:Feasible 3 5 12 z) (V:¬Stuck 3 4 6 z):
    exactFormula 729=4782969 ∧ ∀n,∀k,0<k → heightIndex 3 (n*5+k)≤n*12+heightIndex 3 k:=by
  obtain ⟨_,_,_,F,L⟩:=Classical.byContradiction
    (fun N=>V ((stuck_iff (by decide) H).mpr N))
  exact shorter729 F L

end Switch

end Torus.Compression.Repair.Prune
