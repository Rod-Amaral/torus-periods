import TorusFiveArborPruneLeaf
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

omit [Fact p.Prime] in
theorem stays (X:u<p^a) (I:u≠v)
    (L:Leaf p a d w u v b) (R:u<v ∨ ¬∃t,Leaf p a d w v u t):
    schedule p a d w v=d:=by
  rcases same_or_take p a d w v with Q|⟨t,_,_,V,A⟩
  · exact Q
  have E:=V.unique X I.symm (fun G=>L.1.blocks le_rfl G.symm)
  subst t
  have F:=R.resolve_right (fun P=>P ⟨_,V⟩)
  have G:=A.resolve_right (fun P=>P ⟨_,L⟩)
  omega

omit [Fact p.Prime] in
theorem one_moves (X:u<p^a) (Y:v<p^a) (I:u≠v) (L:Leaf p a d w u v b):
    schedule p a d w u<d ∨ schedule p a d w v<d:=by
  have G {i:ℕ} (T:∃t,Take p a d w i t):schedule p a d w i<d:=by
    simp only [schedule,dite_eq_left T]
    obtain ⟨_,_,_,K,_⟩:=T.choose_spec
    exact K.1.lt
  by_cases P:u<v ∨ ¬∃t,Leaf p a d w v u t
  · exact .inl (G ⟨_,_,Y,I,L,P⟩)
  push Not at P
  obtain ⟨U,_,K⟩:=P
  exact .inr (G ⟨_,_,X,I.symm,K,.inl (by omega)⟩)

omit [Fact p.Prime] in
theorem Flexible.at_max (F:Flexible p a d w)
    (X:u<p^a) (Y:v<p^a) (I:u≠v) (B:schedule p a d w u=d) (J:schedule p a d w v=d):
    Fast p a (d+1) w u v:=by
  by_contra G
  rcases F u X v Y I G with ⟨_,L⟩|⟨_,L⟩
  · have:=one_moves X Y I L;omega
  have:=one_moves Y X I.symm L;omega

omit [Fact p.Prime] in
theorem Flexible.plan (F:Flexible p a d w):Plan p a d w (schedule p a d w):=by
  refine ⟨fun i _=>scheduled _ _ _ _ i,?_,?_⟩
  · intro i X j Y l T ij il jl U _
    rcases (scheduled p a d w i).eq_or_lt with E|A
    · have R:=(scheduled p a d w j).antisymm (E.ge.trans U)
      rw [E]
      exact .inl (F.at_max X Y ij E R)
    obtain ⟨v,_,_,L,_⟩:=moved A
    by_cases V:v=j
    · exact .inr (L.2 l T il (V ▸ jl))
    exact .inl (L.2 j Y ij V)
  intro i X j Y ij U
  rcases (scheduled p a d w i).eq_or_lt with E|A
  · have R:=(scheduled p a d w j).antisymm (E.ge.trans U)
    rw [E]
    exact .inl (F.at_max X Y ij E R)
  obtain ⟨v,_,_,L,R⟩:=moved A
  by_cases V:v=j
  · subst v
    exact .inr ⟨A,stays X ij L R,L.1⟩
  exact .inl (L.2 j Y ij V)

end Torus.Compression.Repair.Prune
