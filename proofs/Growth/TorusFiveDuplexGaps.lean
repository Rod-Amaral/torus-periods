import TorusFiveDuplexStill
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}

variable {U:ℤ}
theorem at_rest (h:Feasible 3 2 (n+6) z) (flat:¬Active (root 3 z))
    (p:Shared z c 3 U)
    (low:∀l j:T,color z l j=c→∀r:T,r≠0→load 2 2 r z (put l j.val)≤1)
    (f:color z i j=c) (nr:r≠0) : load 2 2 r z (put i j.val)=0:=by
  have E:cross 1 2 r z i j.val=0:=by
    apply sum_eq_zero
    intro l _
    apply sum_eq_zero
    intro y hy
    apply ite_eq_right
    rintro ⟨li,m⟩
    obtain ⟨t,rfl⟩:∃t:T,y=t.val:=⟨↑y,(ZMod.val_natCast_of_lt (mem_range.mp hy)).symm⟩
    have e:color z l t=c:=((low_two h.lip flat i j l t).mp (match_fixed nr li m).1).trans f
    apply (match_fixed nr li m).2
    simpa using dvd_sub (p l t e) (p i j f)
  have g:=low i j f r nr
  rw [load_step h.lip,E] at g ⊢
  omega

theorem late_cost (H:Label z) (h:Feasible 3 2 (n+6) z) (flat:¬Active (root 3 z))
    (act:∀l:T,Active (root 3 (child z l))) (b:Both 0 z)
    (p:divided (frequent H) (single H) c)
    (low:∀l j:T,color z l j=c→∀r:T,r≠0→load 2 2 r z (put l j.val)≤1) :
    ∃l j:T,color z l j=c ∧ early 2 z (put l j.val)≤6 ∧
        (∀r:T,r≠0→load 2 2 r z (put l j.val)=0) ∧
        ∃D,3≤D ∧ D≤n+3 ∧ ∃s:T,(D=n+3 ∨ s≠0) ∧ 1≤gap 2 D s z (put l j.val):=by
  obtain ⟨i,P,rfl,m,u⟩:=p
  have B:=five_still H h flat P b low
  obtain ⟨D,Hd,le,l,j,s,e,f,ns,g⟩:=deep_gap (b:=n+3) H h flat P (by omega)
  have a:color z l j=frequent H i:=e.elim (fun w=>w ▸ f) (by intro w;subst l;exact f.trans P.1.symm)
  have cost:early 2 z (put l j.val)≤6:=by
    rcases e with rfl|rfl
    · have:=row_upper H h flat act f P.2.2.1
      omega
    have:=row_upper H h flat act f P.2.2.2.1
    omega
  refine ⟨l,j,a,cost,fun _ nr=>at_rest h flat B low a nr,D,?_,le,s,ns,g⟩
  by_contra! no
  obtain rfl:D=2:=by omega
  have nr:s≠0:=ns.resolve_left (by omega)
  have w:gap 2 2 s z (put l j.val)≤0:=by
    apply gap_le
    intro y hy hy'
    obtain ⟨L,x,hx,rfl⟩:=breakdown hy
    obtain ⟨K,rfl⟩:∃t:T,x=t.val:=⟨↑x,(ZMod.val_natCast_of_lt hx).symm⟩
    have eq:=((low_two h.lip flat l j L K).mp hy').trans a
    rw [at_rest h flat B low eq nr]
    exact Nat.zero_le _
  omega

#print axioms late_cost

end Torus.Pencil.Trio.Deeper
