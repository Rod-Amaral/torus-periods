import TorusFiveArborOrbitRayHaloBlock
namespace Torus.Duplex.Ridge.Halo
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}


def stash (F:Board q a (b+1) t) (x:ZMod 2) (T:Finset (Fin t)):Finset (ZMod (2^a)):=
  univ.filter (fun r=>(∃i∈T,F.S (i,x,0)=r) ∨
    ∃d≤a,(∃i u,F.h (i,x,u) ≡ r.val [ZMOD (2^d:ℕ)]) ∧
      ∀j v,F.h (j,x,v) ≡ r.val [ZMOD (2^d:ℕ)] → j∈T)

theorem stash_old (F:Board q a (b+1) t) (x:ZMod 2) (T:Finset (Fin t)):
    cash F x T⊆stash F x T:=by
  intro r R
  obtain ⟨i,u,H,G⟩:=(mem_filter.mp R).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases G with ⟨rfl,I⟩|G
  · exact .inl ⟨i,I,H⟩
  right
  refine ⟨a,le_rfl,⟨i,u,?_⟩,?_⟩
  · rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact H
  intro j v V
  rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val] at V
  exact G j v V

theorem stash_block (X:d≤a)
    (L:∀j v,F.h (j,x,v) ≡ F.h (i,x,u) [ZMOD (2^d:ℕ)] → j∈T):
    2^(a-d)≤(stash F x T).card:=by
  apply (block_size (F.h (i,x,u)) X).trans
  apply card_le_card
  intro r R
  have E:=in_block.mp R
  exact mem_filter.mpr ⟨mem_univ _,.inr ⟨d,X,⟨i,u,E.symm⟩,fun j v V=>L j v (V.trans E)⟩⟩

theorem stash_mono (F:Board q a (b+1) t) (x:ZMod 2) (A:T⊆W):
    stash F x T⊆stash F x W:=by
  intro r R
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases (mem_filter.mp R).2 with ⟨i,I,E⟩|⟨d,D,M,H⟩
  · exact .inl ⟨i,A I,E⟩
  exact .inr ⟨d,D,M,fun j v V=>A (H j v V)⟩

end
end Torus.Duplex.Ridge.Halo
