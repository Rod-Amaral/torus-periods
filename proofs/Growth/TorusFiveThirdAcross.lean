import TorusFiveThirdEqual
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}

theorem Limited.three (P:Limited A N Z a n z r) : Prefix 3 (a+6) 3 z:=by
  obtain ⟨f,v⟩:=P.pre.tint
  obtain ⟨c,m⟩:=P.vote v
  intro x hx y hy
  apply (v.diff hx hy).mp
  have E (w:ℕ) (hw:w<3^(a+6)) : f w=c:=by
    obtain ⟨i,u,hu,rfl⟩:=breakdown hw
    exact P.solid v m i u hu
  exact (E _ hx).trans (E _ hy).symm

theorem Board.across (P:Board A N Z (a+1) n z) (b:Bill (a+1) n 0 z)
    (v:Tint 3 (a+7) 2 z f)
    (u:offOne (a+4) (f ∘ put i) c) (full:∀l:T,l≠i→Solid 3 (a+6) (f ∘ put l) c)
    (e:¬Solid 3 (a+6) (f ∘ put i) c) (li:l≠i) :
    Prefix 3 (a+6) 3 (child z l):=by
  have H:=P.ok
  have m (j:T) : 8*3^(a+4) ≤ groupSize 3 (a+6) (f ∘ put j) c:=by
    by_cases ji:j=i
    · subst j;exact u.vote.1
    rw [groupSize,filter_true_of_mem (fun _ hx=>full j ji _ (mem_range.mp hx)),card_range,
      pow_succ' 3 (a+5),pow_succ' 3 (a+4)]
    omega
  obtain ⟨s,si,sl⟩:=other li
  have W:Bill a n 1 (child z l):=b.move (b:=1) H.lip P.pre l (by
    intro x hx
    rw [one_mul]
    exact neighbors_one (a:=a+4) (i:=l) v P.pre hx (full l li _ hx) m sl (full s si))
  unfold Solid at e
  push Not at e
  obtain ⟨y,hy,ne⟩:=e
  let r:=(f (put i y)-c)/(i-l)
  have nr:r≠0:=div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr li.symm)
  have C:Board A N Z a n (child z l):=⟨P.top,P.bound,P.sub.branch l,(P.win l).live,
    P.fixed v (full l li),(P.win l).price⟩
  apply Limited.three (r:=r) (A:=A) (N:=N) (Z:=Z) (n:=n)
  refine ⟨C,nr,?_,W⟩
  intro x hx
  have d:=adjacent_nonzero (i:=l) (r:=r) v hx (full l li _ hx) hy li.symm
    (div_mul_cancel₀ _ (sub_ne_zero.mpr li.symm)).symm
  have g:=load_any (d:=2) H.free (put_lt l hx) nr
  rw [load_step H.lip,pow_succ' 3 (a+5)] at g
  omega

#print axioms Board.across

end Torus.Pencil.Trio.Deeper
