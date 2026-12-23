import TorusFiveArborUniform
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

variable {f:ℕ→K} {e:K}

theorem onePlace {A:ℕ} (a:5≤A) (H:Feasible 3 A (2*A+1) z):
    changesAt A (A-4) z:=by
  refine ⟨Trio.Deeper.last_four H,?_⟩
  rw [show A-4+1=A-3 by omega]
  exact noSecondPlace a H

theorem single243 (H:Feasible 3 5 11 z):
    ∃i j:K,Second 0 z i j (j+1) ∧ Trio.color z i (j-1)≠Trio.color z i j:=by
  have P:=onePlace (by decide:5≤5) H
  have G:Prefix 3 5 1 z:=P.1
  obtain ⟨h,m,c,V⟩:=Trio.wide_one_exception (a:=1) H G.flat
  have S:=initialSite (a:=3) (by decide:2<3) H
  have L:Trio.color z h m≠c:=by
    intro E
    have D (l v:K):Trio.color z l v=c:=by
      by_cases W:(l,v)=(h,m)
      · cases W;exact E
      exact V l v W
    apply P.2
    apply H.live_join G.flat (fun i=>(S.step G.flat i).live)
    intro i
    apply Trio.fixed_low (Lip.sub H.lip i)
    rintro ⟨v,w,W⟩
    exact W ((D i v).trans (D i w).symm)
  let i:=m+1
  have T:i-1=m:=add_sub_cancel_right m 1
  obtain ⟨_,A,D,F⟩:=Group.trio i
  have I:=V h i (by rw [←T];simp [D])
  have J:=V h (i+1) (by rw [←T];simp [F])
  have W:Trio.color z h (i-1)≠Trio.color z h i:=by rw [T,I];exact L
  exact ⟨h,i,⟨H,⟨_,_,W⟩,A.symm,J.trans I.symm⟩,W⟩

/-- All but one of the nine input classes modulo nine agree modulo 27.
Every input in the exceptional class differs already modulo nine. -/
theorem exception243 (H:Feasible 3 5 11 z):
    ∃i k:K,∃p:ℤ,(∀l j:K,(l,j)≠(i,k) → ∀x<27,
       z (put l (put j x))≡p [ZMOD 27]) ∧ (∀x<27,¬ z (put i (put k x))≡p [ZMOD 9]):=by
  obtain ⟨i,j,S,D⟩:=single243 H
  refine ⟨i,j-1,z (put i (put j 0)),?_,?_⟩
  · intro l v N x hx
    by_cases E:l=i
    · subst l
      have W:v=j ∨ v=j+1:=by
        have K0:=mem_univ v
        rw [(Group.trio j).1] at K0
        simp only [mem_insert,mem_singleton] at K0
        exact K0.elim Or.inl fun L=>.inr (L.resolve_right (fun T=>N (by rw [T])))
      have F:=Trio.twin_share (a:=1) H S.flat S.active S.ne S.same v W hx
      exact F.of_dvd (by decide)
    exact S.fixed l E (put_lt v hx)
  intro x _ G
  have E:child z i (put (j-1) x) ≡ child z i (put j 0) [ZMOD (3:ℤ)^1]:=down (d:=1) H.lip G
  rw [pow_one,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff,residue (Lip.sub H.lip i),
    residue (Lip.sub H.lip i)] at E
  exact D E

#print axioms onePlace
#print axioms single243
#print axioms exception243

end Torus.Pencil.Fuse.Arbor
