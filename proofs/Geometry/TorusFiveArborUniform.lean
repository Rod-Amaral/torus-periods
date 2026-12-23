import TorusFiveArborMargins
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

variable {f:ℕ→K} {e:K}

theorem enoughElse (W:offOne 2 f e) (U:Unpaired z h i p):
    ∃v<81,z v≡p [ZMOD (3:ℤ)^2] ∧ f v=e:=by
  obtain ⟨j,k,T⟩:=W
  obtain ⟨l,A,D⟩:∃l:K,l≠h ∧ l≠j:=(by decide:∀h j:K,∃l:K,l≠h ∧ l≠j) h j
  refine ⟨addr l 0 0 0,lt _ _ _ _,hit_all (d:=0) (U.away l A 0) 0 0,?_⟩
  exact T l 0 (by simp [D]) _ (put_lt (a:=1) 0 (ZMod.val_lt (0:K)))

theorem solid5 (H:Site 3 5 B z C) (g:3<B) (I:Intact 3 5 2 C)
    (P:Prefix 3 5 2 z) (L:Leftover 1 B z) (Q:margins C)
    (V:Tint 3 5 2 z f) (W:∀l:K,offOne 2 (f ∘ put l) e):
    Solid 3 5 f e:=by
  intro x hx
  obtain ⟨l,y,hy,rfl⟩:=Torus.Pencil.breakdown hx
  have E:Early (child z l) B (next4 z C l):=
    early_of (H.step P.flat l) g (I.step P l) (P.down H.ok.lip l) (L.move H.ok.lip P l)
  have D:Prefix 3 4 2 (child z l):=by
    apply E.extend
    intro h i p U
    obtain ⟨v,hv,S,T⟩:=enoughElse (W l) U
    exact ⟨v,hv,S,marginBound H P Q V W hv T⟩
  obtain ⟨t,ht,K0⟩:=(offOne.vote (W l)).2.many.present
  exact (((V.down H.ok.lip l).diff hy ht).mpr (D y hy t ht)).trans K0

theorem uniform5 (H:Site 3 5 B z C) (g:3<B) (I:Intact 3 5 2 C)
    (P:Prefix 3 5 2 z) (L:Leftover 1 B z) (Q:margins C):Prefix 3 5 3 z:=by
  obtain ⟨f,V⟩:=P.tint
  obtain ⟨Z,T,W⟩:=H.source
  rw [show 5+B+1=B+5+(0+1) by omega] at W
  obtain ⟨c,D⟩:=shade (a:=0) (d:=1) T le_rfl W (by omega) H.live P V L
  have R:=solid5 H g I P L Q V D
  exact fun _ hx _ hy=>(V.diff hx hy).mp ((R _ hx).trans (R _ hy).symm)

theorem advanceAt (H:Site 3 (n+5) B z C) (g:3<B) (I:Intact 3 (n+5) (n+3) C)
    (P:Prefix 3 (n+5) (n+2) z) (L:Leftover (n+1) B z)
    (V:Tint 3 (n+5) (n+2) z f) (W:sparseTree 2 (n+1) f e):Solid 3 (n+5) f e:=by
  induction n generalizing z C f with
  | zero=>
    have F:Intact 3 5 2 C:=fun _ hx _ hd _ hn=>I _ hx _ (by omega) _ hn
    have Q:margins C:=by
      intro x hx
      rw [I _ hx 2 (by decide) 1 (by decide), I _ hx 2 (by decide) 2 (by decide)]
      decide
    exact solid5 H g F P L Q V W
  | succ n ih=>
    intro x hx
    obtain ⟨l,y,hy,rfl⟩:=Torus.Pencil.breakdown hx
    have F:Intact 3 (n+6) (n+3) C:=fun _ hx _ hd _ hn=>I _ hx _ (by omega) _ hn
    exact ih (H.step P.flat l) (F.step P l) (P.down H.ok.lip l)
      (L.move H.ok.lip (P.lower (by omega)) l) (V.down H.ok.lip l) (W l) y hy

theorem noSecondPlace {A:ℕ} (a:5≤A) (H:Feasible 3 A (2*A+1) z)
    (P:Prefix 3 A (A-3) z):False:=by
  obtain ⟨n,T⟩:=Nat.exists_eq_add_of_le a
  rw [show A=n+5 by omega] at H P
  rw [show n+5-3=n+2 by omega] at P
  obtain ⟨f,V⟩:=P.tint
  have S:=initialSite (a:=n+3) (by decide:2<3) H
  have L:Leftover (n+1) (n+5) z:=fun _ hx=>initial H hx
  have Y:Below 3 (n+5) (2*(n+5)+1) z (n+5) (n+5+5+(0+(n+1))) z:=by
    rw [show n+5+5+(0+(n+1))=2*(n+5)+1 by omega];exact .start
  rw [zero_add] at Y
  have W:∃e:K,sparseTree 2 (n+1) f e:=by
    have U:=@shade 0 (n+1)
    simp only [zero_add] at U
    exact U H le_rfl Y (by omega) S.live P V L
  obtain ⟨e,R⟩:=W
  have D:=advanceAt S (by omega) (bank_full _ _ _) P L V R
  apply noLongPrefix (by omega) H
  rw [show n+5-2=n+2+1 by omega]
  exact fun _ hx _ hy=>(V.diff hx hy).mp ((D _ hx).trans (D _ hy).symm)

#print axioms uniform5
#print axioms noSecondPlace

end Torus.Pencil.Fuse.Arbor
