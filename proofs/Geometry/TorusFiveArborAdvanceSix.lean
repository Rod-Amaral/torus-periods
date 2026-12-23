import TorusFiveArborSolidSix
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

variable {f:ℕ→K} {e:K}

theorem childSpace (I:Intact 3 7 4 C) (P:Prefix 3 7 3 z)
    (V:Tint 3 7 3 z f) (W:narrowTree 3 1 f e) (l:K):
    space6 (Torus.Pencil.Arbor.next 6 z C l) (f ∘ put l) e:=by
  intro x hx X r N
  have E (a:K) (L:a≠l):mass 3 6 3 z l x 1 a+mass 3 6 3 z l x 2 a≤27:=by
    have Z:=adjacent_mass (a:=6) (i:=l) V P hx X L
    have R:=narrow.many (a:=3) (f:=f ∘ put a) (c:=e) (W a)
    norm_num at Z R
    omega
  have F (r:K):mass 3 6 3 z l x r l=0:=by simp [mass]
  have J:Torus.Tree.cross 6 3 1 z l x+Torus.Tree.cross 6 3 2 z l x≤54:=by
    change (∑a:K,mass 3 6 3 z l x 1 a)+(∑a:K,mass 3 6 3 z l x 2 a)≤_
    rw [sum3 _ l,sum3 _ l,F,F]
    have A:=E (l+1) (by simp)
    have D:=E (l-1) (by simp)
    omega
  have U:Torus.Tree.cross 6 3 r z l x≤54:=by
    rcases (digits r).resolve_left N with rfl|rfl <;> omega
  rw [Torus.Pencil.Arbor.next,I _ (put_lt (a:=6) l hx) 3 (by decide) r N]
  norm_num
  omega

theorem advanceSix (H:Site 3 (n+6) B z C) (g:3<B) (I:Intact 3 (n+6) (n+3) C)
    (P:Prefix 3 (n+6) (n+2) z) (L:Leftover (n+2) B z)
    (V:Tint 3 (n+6) (n+2) z f) (W:narrowTree 3 n f e) (Q:n=0 → space6 C f e):
    Solid 3 (n+6) f e:=by
  induction n generalizing z C f with
  | zero=>
    obtain ⟨i,F,U⟩:=W
    have S:Unit6 z B C f e i:=⟨H,g,I,P,L,V,Q rfl,F,U⟩
    exact S.solid
  | succ n ih=>
    intro x hx
    obtain ⟨l,y,hy,rfl⟩:=Torus.Pencil.breakdown hx
    have F:Intact 3 (n+7) (n+3) C:=fun _ hx _ hd _ hn=>I _ hx _ (by omega) _ hn
    refine ih (H.step P.flat l) (F.step P l) (P.down H.ok.lip l)
      (L.move H.ok.lip (P.lower (by omega)) l) (V.down H.ok.lip l) (W l) ?_ y hy
    intro N
    subst n
    exact childSpace I P V W l

theorem noTernarySmall {A:ℕ} (a:5≤A) (H:Feasible 3 A (2*A+1) z):False:=by
  by_cases E:A=5
  · subst A;exact no243 H
  obtain ⟨n,T⟩:=Nat.exists_eq_add_of_le (by omega:6≤A)
  rw [show A=n+6 by omega] at H
  obtain ⟨P,N⟩:=onePlace (by omega) H
  rw [show n+6-4=n+2 by omega] at P N
  obtain ⟨f,V⟩:=P.tint
  have S:=initialSite (a:=n+4) (by decide:2<3) H
  have L:Leftover (n+2) (n+6) z:=fun _ hx=>initial H hx
  have U:=@critical_narrow 0 n
  simp only [zero_add] at U
  obtain ⟨e,W⟩:=U H P V
  have D:=advanceSix S (by omega) (bank_full _ _ _) P L V W (by
    intro G;subst n;intro x _ _ r _;change 225≤3^(6-1);decide)
  exact N (fun _ hx _ hy=>(V.diff hx hy).mp ((D _ hx).trans (D _ hy).symm))

#print axioms childSpace
#print axioms advanceSix
#print axioms noTernarySmall

end Torus.Pencil.Fuse.Arbor
