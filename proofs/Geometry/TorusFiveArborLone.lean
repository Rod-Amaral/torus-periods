import TorusFiveArborForcedSix
import TorusFiveArborOnePlace
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

structure Lone (z:ℕ→ℤ) (i k:K) (p:ℤ):Prop where
  lip : Lip 3 z
  pre : Prefix 3 5 1 z
  regular : ∀l j:K,(l,j)≠(i,k) → ∀x<27,z (put l (put j x))≡p [ZMOD (3:ℤ)^3]
  rare : ∀x<27,¬ z (put i (put k x))≡p [ZMOD (3:ℤ)^2]

theorem Lone.fixed (H:Lone z i k p) (L:l≠i) (X:x<81):
    z (put l x)≡p [ZMOD (3:ℤ)^3]:=by
  obtain ⟨j,t,T,rfl⟩:=Torus.Pencil.breakdown (p:=3) (a:=3) X
  exact H.regular _ _ (by simp [L]) t T

theorem Lone.childPre (H:Lone z i k p) (L:l≠i):
    Prefix 3 4 2 (child z l):=by
  intro x hx y hy
  exact Int.modEq_iff_dvd.mp (down (d:=2) H.lip ((H.fixed L hx).trans (H.fixed L hy).symm))

theorem Lone.shade (H:Lone z i k p) (L:l≠i) (a b:K):
    Trio.color z a b=Trio.color z l 0 ↔ (a,b)≠(i,k):=by
  let c:=put (0:K) 0
  have E:Trio.color z a b=Trio.color z l 0 ↔
      z (put a (put b 0))≡z (put l c) [ZMOD (3:ℤ)^2]:=by
    have V:child z a (put b 0)≡child z l c [ZMOD (3:ℤ)^1] ↔
        Trio.color z a b=Trio.color z l 0:=by
      unfold c
      rw [pow_one,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff,residue (Lip.sub H.lip a),
        residue (Lip.sub H.lip l)]
      rfl
    have F:root 3 z a=root 3 z l:=Classical.byContradiction fun P=>H.pre.flat ⟨a,l,P⟩
    rw [←V,digit_div H.lip a,digit_div H.lip l,F,Int.modEq_iff_dvd,Int.modEq_iff_dvd,
        add_sub_add_left_eq_sub,←mul_sub,show ((3:ℕ):ℤ)=3 from rfl,pow_succ' _ 1]
    exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).symm
  have W:=(H.fixed L (show c<81 by unfold c;decide)).of_dvd (pow_dvd_pow _ (by decide:2≤3))
  rw [E]
  constructor
  · intro S G
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj G
    exact H.rare 0 (by decide) (S.trans W)
  intro N
  exact ((H.regular _ _ N 0 (by decide)).of_dvd (pow_dvd_pow _ (by decide:2≤3))).trans W.symm

theorem oneCharge (lip:Lip 3 z) (P:Prefix 3 5 1 z) (L:l≠i)
    (Q:∀a b:K,Trio.color z a b=Trio.color z l 0 ↔ (a,b)≠(i,k)):
    (Torus.Tree.cross 4 1 1 z l 0=27 ∧ Torus.Tree.cross 4 1 2 z l 0=0) ∨
    (Torus.Tree.cross 4 1 1 z l 0=0 ∧ Torus.Tree.cross 4 1 2 z l 0=27):=by
  obtain ⟨s,U,F⟩:∃s:K,s≠l ∧ s≠i:=(by decide:∀i l:K,∃s:K,s≠l ∧ s≠i) i l
  let a:=Trio.color z l 0
  have T (r:K) (R:r≠0):
      Torus.Tree.cross 4 1 r z l 0=if Trio.color z i k=a+r*(i-l) then 27 else 0:=by
    have D (v:K) (V:v≠l):a≠a+r*(v-l):=by simp [mul_ne_zero R (sub_ne_zero.mpr V)]
    have B:Trio.freq z s (a+r*(s-l))=0:=by
      apply sum_eq_zero
      intro t _
      rw [(Q s t).mpr (by simp [F])]
      exact ite_eq_right (D s U)
    have G:Trio.freq z i (a+r*(i-l))=(if Trio.color z i k=a+r*(i-l) then 1 else 0):=by
      unfold Trio.freq
      rw [sum_eq_single k]
      · intro t _ N
        rw [(Q i t).mpr (by simp [N])]
        exact ite_eq_right (D i L.symm)
      simp
    have Q:=scale_cross lip P.flat r l 0 0 3
    rw [Trio.hits lip P.flat L.symm U F] at Q
    rw [show put (0:K) 0=0 by decide] at Q
    rw [Q,G,B]
    split <;> rfl
  have N:Trio.color z i k≠a:=fun E=>(Q i k).mp E rfl
  have E:∀a b i l:K,l≠i → b≠a →
      ((b=a+1*(i-l) ∧ b≠a+2*(i-l)) ∨ (b≠a+1*(i-l) ∧ b=a+2*(i-l))):=by decide
  rw [T 1 (by decide),T 2 (by decide)]
  rcases E _ _ _ _ L N with ⟨P,Q⟩|⟨P,Q⟩
  · rw [ite_eq_right Q,ite_eq_left P];exact .inl ⟨rfl,rfl⟩
  rw [ite_eq_right P,ite_eq_left Q];exact .inr ⟨rfl,rfl⟩

theorem Lone.paidOne (H:Lone z i k p) (L:l≠i):
    (Torus.Tree.cross 4 1 1 z l 0=27 ∧ Torus.Tree.cross 4 1 2 z l 0=0) ∨
    (Torus.Tree.cross 4 1 1 z l 0=0 ∧ Torus.Tree.cross 4 1 2 z l 0=27):=
  oneCharge H.lip H.pre L (H.shade L)

theorem Lone.paidTwo (H:Lone z i k p) (L:l≠i) (nr:r≠0):
    Torus.Tree.cross 4 2 r z l 0=0:=by
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro y hy
  apply ite_eq_right
  rintro ⟨N,M⟩
  have E:=H.fixed L (by decide:0<81)
  obtain ⟨b,t,T,rfl⟩:=Torus.Pencil.breakdown (p:=3) (a:=3) (mem_range.mp hy)
  obtain ⟨A,D⟩:=Trio.match_fixed nr N M
  by_cases P:(a,b)=(i,k)
  · obtain ⟨rfl,rfl⟩:=Prod.mk.inj P
    exact H.rare t T ((Int.modEq_iff_dvd.mpr A).symm.trans (E.of_dvd (by decide)))
  exact D (Int.modEq_iff_dvd.mp (E.trans (H.regular a b P t T).symm))

theorem Lone.ordinary (H:Lone z i k p) (L:l≠i) (S:Site 3 5 B z C)
    (g:3<B) (I:∀l:K,l≠i → ∀d<3,∀r:K,r≠0 → C (put l 0) d r=81):
    Ordinary (child z l) B (next4 z C l) (child z l 0)
      (next4 z C l 0 1 1) (next4 z C l 0 1 2):=by
  have V:=S.step H.pre.flat l
  have W:=H.childPre L
  have F (d:ℕ) (D:d<3) (r:K) (N:r≠0):
      next4 z C l 0 d r=(81-Torus.Tree.cross 4 d r z l 0)/3:=by
    rw [next4,Torus.Pencil.Arbor.next,I l L d D r N]
  have U (d:ℕ) (D:d<3) (r:K) (N:r≠0):
      fund (child z l) (next4 z C l) (child z l 0) d r=next4 z C l 0 d r:=
    account_at V.state (by decide) (by omega) (.inl N) (Int.ModEq.refl _)
  refine ⟨V,g,W,?_,?_,?_,⟨U _ (by decide) 1 (by decide),U _ (by decide) 2 (by decide)⟩,?_⟩
  · intro h a
    apply Wing.nine
    intro b c
    exact Int.modEq_iff_dvd.mpr (W _ (lt h a b c) 0 (by decide))
  · rw [F 1 (by decide) 1 (by decide),F 1 (by decide) 2 (by decide)]
    rcases H.paidOne L with ⟨A,D⟩|⟨A,D⟩ <;> rw [A,D] <;> decide
  · intro r N
    rw [U 0 (by decide) _ N,F 0 (by decide) _ N,noDebit H.pre (by decide) N]
  intro r N
  rw [U 2 (by decide) _ N,F 2 (by decide) _ N,H.paidTwo L N]

#print axioms Lone.paidOne
#print axioms Lone.ordinary

end Torus.Pencil.Fuse.Arbor
