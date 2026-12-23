import TorusFiveArborCellFour
import TorusFiveArborTwin729
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Trio
variable {A n:ℕ}

theorem alternativeHit (L:Lip 3 z) (flat:¬Active (root 3 z))
    (li:l≠i) (other:Active (root 3 (child z l)))
    (missing:¬∃t:K,color z i j=color z l t) (N:r≠0):
    Torus.Tree.cross 1 1 r z i j.val≠0:=by
  obtain ⟨u,v,E⟩:=other
  have K3:=Trio.three (color z i j) (color z l u) (color z l v)
    (fun e=>missing ⟨u,e⟩) (fun e=>missing ⟨v,e⟩) E
  obtain ⟨t,W⟩:∃t:K,color z i j+r*(l-i)=color z l t:=by
    have d:=mem_univ (color z i j+r*(l-i))
    rw [K3,mem_insert,mem_insert,mem_singleton] at d
    rcases d with D|D|D
    · exact False.elim (mul_ne_zero N (sub_ne_zero.mpr li) (add_left_cancel (D.trans (add_zero _).symm)))
    · exact ⟨u,D⟩
    exact ⟨v,D⟩
  intro Z
  apply no_match li (by rw [pow_one];exact ZMod.val_lt t) Z
  rw [second_match L flat]
  unfold color at W
  linear_combination -W

theorem equalCells {b:ℕ} (U:b=A+1) (ha:0<A) (H:Feasible 3 (A+3) n z)
    (fit:n=heightIndex 3 b+4) (flat:¬Active (root 3 z))
    (V:Active (root 3 (child z i))) (li:l≠i) (other:Active (root 3 (child z l)))
    (tj:t≠j) (E:color z i j=color z i t) (hx:x<3^(A+1)) (hy:y<3^(A+1)):
    z (put i (put j x)) ≡ z (put i (put t y)) [ZMOD (3:ℤ)^4]:=by
  subst b n
  apply entryFour ha H flat V li other tj _ hx hy
  by_cases W:∃u:K,color z i j=color z l u
  · obtain ⟨u,M⟩:=W
    exact sharedThree ha H flat V li other E M
  exact coveredThree H flat V tj E (fun _ N=>alternativeHit H.lip flat li other W N)

/-- With two varying rows every pair of equally colored cells in either row agrees modulo 81. -/
theorem equal729 (H:Feasible 3 (3+3) 14 z) (flat:¬Active (root 3 z))
    (V:Active (root 3 (child z i))) (li:l≠i) (other:Active (root 3 (child z l)))
    (tj:t≠j) (E:color z i j=color z i t) (hx:x<3^(3+1)) (hy:y<3^(3+1)):
    z (put i (put j x)) ≡ z (put i (put t y)) [ZMOD (3:ℤ)^4]:=by
  exact equalCells (A:=3) (b:=4) rfl (by decide) H fit729 flat V li other tj E hx hy

#print axioms alternativeHit
#print axioms equalCells
#print axioms equal729

end Torus.Pencil.Fuse.Arbor
