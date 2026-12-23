import TorusFiveArborPruneDemand
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
open Torus.Compression.Pivot.Majority.Rays.Local
variable {x y o:Fin (p^a)} {u v h₀:ℕ} {c:ℕ→ℕ} {w₀:ℕ→ℤ}

def Votes (p a k b:ℕ) (z:ℕ→ℤ) (i:ℕ) (v:ℤ):Prop:=
  p^k<2*count p a k b z i v

omit [Fact p.Prime] in
theorem Votes.lower (V:Votes p a k d z u W) (B:b≤d):Votes p a k b z u W:=
  lt_of_lt_of_le V (Nat.mul_le_mul_left 2 (Shapes.fewer B _ _))

omit [Fact p.Prime] in
theorem Votes.agree (S:Votes p a k b z u X) (T:Votes p a k b z u Y):
    X≡Y [ZMOD (p:ℤ)^(a+b)]:=by
  let W (v:ℤ):Finset (Fin (p^k)):=univ.filter fun i=>z (u+p^a*i.val)≡v [ZMOD (p:ℤ)^(a+b)]
  change p^k<2*(W X).card at S
  change p^k<2*(W Y).card at T
  have B:=card_union_add_card_inter (W X) (W Y)
  have L:(W X ∪ W Y).card≤p^k:=by simpa using card_le_univ (W X ∪ W Y)
  obtain ⟨i,I⟩:=card_pos.mp (by omega:0<(W X ∩ W Y).card)
  obtain ⟨A,C⟩:=mem_inter.mp I
  exact (mem_filter.mp A).2.symm.trans (mem_filter.mp C).2

omit [Fact p.Prime] in
theorem Votes.change (S:Votes p a k b z u X)
    (E:Y≡X [ZMOD (p:ℤ)^(a+b)]):Votes p a k b z u Y:=by
  apply lt_of_lt_of_le S
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i I
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp I).2.trans E.symm⟩

omit [Fact p.Prime] in
theorem Votes.real (S:Votes p a k b z u X) (U:u<p^a):
    ∃y<p^(a+k),u≡y [MOD p^a] ∧ z y≡X [ZMOD (p:ℤ)^(a+b)]:=by
  have K:0<count p a k b z u X:=Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) S)
  obtain ⟨i,I⟩:=card_pos.mp K
  exact ⟨_,Rows.below ⟨_,U⟩ i,same (a:=a) ⟨_,U⟩ i,(mem_filter.mp I).2⟩

def Winner (p a k d:ℕ) (z:ℕ→ℤ) (i:ℕ) (v:ℤ):Prop:=
  (∃y<p^(a+k),i≡y [MOD p^a] ∧ v=z y) ∧
  ∀b≤d,∀x:ℤ,Votes p a k b z i x → v≡x [ZMOD (p:ℤ)^(a+b)]

theorem winner (k:ℕ) (U:u<p^a):∃v,Winner p a k d z u v:=by
  suffices G:∀e:ℕ,∃v,(∃y<p^(a+k),u≡y [MOD p^a] ∧ v=z y) ∧
      ∀b<e,∀x:ℤ,Votes p a k b z u x → v≡x [ZMOD (p:ℤ)^(a+b)] by
    obtain ⟨v,V,L⟩:=G (d+1)
    exact ⟨v,V,fun b B=>L b (by omega)⟩
  intro e
  induction e with
  | zero=>
    exact ⟨_,⟨u,U.trans_le (Nat.pow_le_pow_right (prime p).pos (by omega)),Nat.ModEq.refl _,rfl⟩,
      by intro b B;omega⟩
  | succ e ih=>
    by_cases A:∃x,Votes p a k e z u x
    · obtain ⟨x,X⟩:=A
      obtain ⟨y,Y,E,F⟩:=X.real U
      refine ⟨_,⟨_,Y,E,rfl⟩,?_⟩
      intro b B t T
      have L:b≤e:=by omega
      exact (F.of_dvd (pow_dvd_pow _ (Nat.add_le_add_left L a))).trans ((X.lower L).agree T)
    obtain ⟨v,V,H⟩:=ih
    refine ⟨v,V,?_⟩
    intro b B t T
    exact H _ (lt_of_le_of_ne (by omega) (fun K=>A ⟨t,K ▸ T⟩)) _ T

noncomputable def poll (p a k d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (i:ℕ):ℤ:=
  if I:i<p^a then (winner (z:=z) (d:=d) k I).choose else 0

theorem result (U:u<p^a):Winner p a k d z u (poll p a k d z u):=by
  rw [poll,dite_eq_left U]
  exact (winner _ U).choose_spec

end Torus.Compression.Repair.Prune
