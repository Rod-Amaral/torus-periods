import TorusFiveWingUniform
import TorusFiveKraftMark
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem hit_all (H:hits z h i p (d+2)=9) (j k:K):
    z (addr h i j k) ≡ p [ZMOD (3:ℤ)^(d+2)]:=by
  have E:=full H j
  rw [total] at E
  have T:take z h i p d j=univ:=eq_univ_of_card _ (E.trans (ZMod.card 3).symm)
  exact (mem_filter.mp (T.symm ▸ mem_univ k: k∈take z h i p d j)).2

theorem down (lip:Lip 3 z)
    (Q:z (put i x) ≡ z (put i y) [ZMOD (3:ℤ)^(d+1)]):
    child z i x ≡ child z i y [ZMOD (3:ℤ)^d]:=by
  rw [Int.modEq_iff_dvd,dy lip,pow_succ',show ((3:ℕ):ℤ)=3 by rfl] at Q
  exact Int.modEq_iff_dvd.mpr (Int.dvd_of_mul_dvd_mul_left (by decide:(3:ℤ)≠0) Q)

theorem root_eq (Q:z i.val ≡ z j.val [ZMOD (3:ℤ)^1]):root 3 z i=root 3 z j:=by
  rw [root,root,ZMod.intCast_eq_intCast_iff]
  exact Q

theorem shift_marks (A:¬Active (root 3 z)) (i:K) (x d:ℕ):
    Coding.marks 3 (d+1) z (put i x)=Coding.marks 3 d (child z i) x:=by
  rw [Coding.marks,ite_eq_right A,zero_add,put_cast,put_div]

theorem late_mark (H:Feasible 3 4 9 z) (P:hits (trim z) h i p 3=9) (j:K):
    Active (root 3 (child (child (child z h) i) j)):=by
  have A:¬Active (root 3 z):=Trio.no_first_trit H
  have B:¬Active (root 3 (child z h)):=by
    obtain ⟨c,E⟩:=second_flat H
    rintro ⟨s,t,W⟩
    exact W ((E h s).trans (E h t).symm)
  have C:¬Active (root 3 (child (child z h) i)):=by
    have D (k:K):z (put h (put i k.val)) ≡ p [ZMOD (3:ℤ)^3]:=by
      have W:=(reduction z _ (by decide:3≤8)).symm.trans (hit_all (d:=1) P k 0)
      simp only [addr,ZMod.val_zero,put_zero] at W
      exact W
    rintro ⟨s,t,W⟩
    exact W (root_eq (down (Lip.sub H.lip h) (down H.lip ((D s).trans (D t).symm))))
  have T:=Coding.unique_mark (a:=2) (by decide:2<3) H (addr h i j 0)
  by_contra G
  rw [addr,shift_marks A,shift_marks B,shift_marks C,Coding.marks,ite_eq_right G,Coding.marks] at T
  contradiction

#print axioms late_mark

theorem split_at_end (H:Feasible 3 4 9 z) (P:hits (trim z) h i p 3=9) (j u:K):
    arr (trim z) h i p 1 j u<3:=by
  by_contra! L
  have E:part (trim z) h i p 1 j u=univ:=eq_univ_of_card _ (by
    rw [ZMod.card]
    exact le_antisymm ((card_le_univ _).trans (ZMod.card 3).le) L)
  have D (k:K):z (addr h i j k) ≡ addDigit p 1 u [ZMOD (3:ℤ)^4]:=by
    have B:k∈part (trim z) h i p 1 j u:=by rw [E];exact mem_univ _
    exact (reduction z _ (by decide:4≤8)).symm.trans (mem_filter.mp B).2
  obtain ⟨s,t,W⟩:=late_mark H P j
  exact W (root_eq (down (Lip.sub (Lip.sub H.lip h) i)
    (down (Lip.sub H.lip h) (down H.lip ((D s).trans (D t).symm)))))

theorem last_letter (H:Feasible 3 4 9 z) (P:hits (trim z) h i p 3=9)
    (A:Profile (arr (trim z) h i p 1) j a):kind a=5:=by
  have D:=full (d:=1) P j
  obtain ⟨u,F⟩:=A
  have L:=split_at_end H P j u
  rw [F 0,F 1,F 2,form_size] at D
  rw [F,sub_self] at L
  exact (by decide:∀a:Letter,qty a=3 → form a 0<3 → kind a=5) a D L

#print axioms split_at_end
#print axioms last_letter

end Torus.Pencil.Fuse.Wing
