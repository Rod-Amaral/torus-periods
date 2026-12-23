import TorusFiveArborTwoPlaces
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

def agreesElse (z:ℕ→ℤ) (i j:K):Prop:=∀l:K,l≠i → ∀m:K,Trio.color z l m=Trio.color z i j

theorem clearElse (L:Lip 3 z) (flat:¬Active (root 3 z)) (D:agreesElse z i j)
    (nr:r≠0):Torus.Tree.cross 1 1 r z i j.val=0:=by
  obtain ⟨_,A,E,F⟩:=Group.trio i
  have g (k:K) (ki:k≠i):Trio.freq z k (Trio.color z i j+r*(k-i))=0:=by
    apply sum_eq_zero
    intro x _
    rw [D k ki x]
    have b:=mul_ne_zero nr (sub_ne_zero.mpr ki)
    simp [b]
  rw [Trio.hits L flat A.symm E.symm F.symm,g _ A.symm,g _ E.symm,add_zero]

theorem guard (P:Block n B z) (D:agreesElse z i j)
    (act:Active (root 3 (child z i))) (tj:t≠j) (same:Trio.color z i t=Trio.color z i j):
    ¬Quiet 3 (n+2) (Torus.Tree.cut 3 (n+2) (child (child z i) j)):=by
  intro Q
  obtain ⟨x,hx,L⟩:=P.need act tj same Q
  have h:Feasible 3 (n+4) (n+B+2+3) z:=by rw [show n+B+2+3=B+5+n by omega];exact P.ok
  have sub:=h.restrict i
  have w:=sub.restrict j
  have q:=no_second sub.lip sub.free act j
  have g (r:K) (nr:r≠0) : load (n+4) 1 r z (put i (put j x))=
      3*Torus.Tree.cross (n+2) 1 r (child z i) j x:=by
    rw [load_step h.lip,scale_cross h.lip P.flat,clearElse h.lip P.flat D nr,
      load_step sub.lip,shift_load w.lip q 0 r hx,Q x hx r (mem_units.mpr nr)]
    simp
  have b:=Trio.only_sum sub.lip act tj same x (n+2)
  rw [g 1 (by decide),g 2 (by decide)] at L
  have:=Nat.pow_pos (by decide:0<3) (n:=n+2)
  omega

theorem together (S:Site 3 (n+4) B z C) (P:Block n B z) (D:agreesElse z i j)
    (act:Active (root 3 (child z i))) (tj:t≠j) (same:Trio.color z i t=Trio.color z i j)
    (e:v=j ∨ v=t) (hx:x<3^(n+2)):
    z (put i (put v x)) ≡ z (put i (put j 0)) [ZMOD (3:ℤ)^3]:=by
  obtain ⟨Z,h,u⟩:=S.source
  rw [show n+4+B+1=n+B+2+3 by omega] at u
  have H:=u.valid h
  have R:=H.restrict i
  have A:Prefix 3 (n+2) 1 (child (child z i) j):=
    (Below.ternary_branch h le_rfl (u.branch i) act tj same).lower (by omega)
  have E:Prefix 3 (n+2) 1 (child (child z i) t):=
    (Below.ternary_branch h le_rfl (u.branch i) act tj.symm same.symm).lower (by omega)
  have f:child z i (put j 0)≡child z i (put t 0) [ZMOD (3:ℤ)^1]:=by
    rw [pow_one,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff,residue R.lip,residue R.lip]
    exact same.symm
  have g:=R.busy_next (no_second R.lip R.free act j) (guard P D act tj same) A E tj f
  have pos:=Nat.pow_pos (by decide:0<3) (n:=n+2)
  have W:child z i (put v x) ≡ child z i (put j 0) [ZMOD (3:ℤ)^2]:=by
    rcases e with rfl|rfl
    · exact A.mod_put R.lip hx pos
    exact (E.mod_put R.lip hx pos).trans g.symm
  rw [Int.modEq_iff_dvd,dy H.lip,pow_succ' _ 2]
  exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp W)

#print axioms together

end Torus.Pencil.Fuse.Arbor
