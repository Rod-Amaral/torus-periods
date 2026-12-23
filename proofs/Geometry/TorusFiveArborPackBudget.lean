import TorusFiveArborPackLabel
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

def Budget (p a b d:ℕ) [Fact p.Prime] (S:Finset ι) (cols heights:ι→ℤ):Prop:=
  ∀v:ZMod (p^b),need p a (child (p^b) S heights v) cols≤p^d

theorem restore_pow (p b:ℕ) [Fact p.Prime] (H:ι→ℤ) (i:ι):
    H i=(Branch.digit (p^b) H i).val+(p:ℤ)^b*tail (p^b) H i:=by
  unfold Branch.digit Branch.tail
  rw [ZMod.val_intCast,←Int.natCast_pow]
  exact (Int.emod_add_mul_ediv _ _).symm

theorem budget_iff (ha:0<a):
    Budget p a b d S cols heights ↔
      ∃W,Same p b S heights W ∧ Labels p a (b+d) S cols W:=by
  constructor
  · intro B
    have Q (v:ZMod (p^b)):= (label_iff (p:=p) ha).mpr (B v)
    choose H K using Q
    let V:=Branch.digit (p^b) heights
    let W:=fun i=>(↑(V i).val:ℤ)+(p:ℤ)^b*H (V i) i
    have A (i:ι):heights i≡W i [ZMOD (p^b:ℕ)]:=by
      rw [restore_pow p b heights i,Int.natCast_pow]
      unfold W V
      exact (show (↑(Branch.digit (p^b) heights i).val:ℤ)+(p:ℤ)^b*tail (p^b) heights i≡
        ↑(Branch.digit (p^b) heights i).val [ZMOD (p:ℤ)^b] by simp).trans (by simp)
    refine ⟨W,fun i _=>A i,?_⟩
    intro i hi j hj N
    by_cases E:V i=V j
    · unfold W
      rw [E]
      exact (scaleGap (b:=b) (d:=d) _).mpr
        (K (V j) _ (mem_filter.mpr ⟨hi,E⟩) _ (mem_filter.mpr ⟨hj,rfl⟩) N)
    refine ⟨0,ha,by simp,?_⟩
    intro R
    have L:W i≡W j [ZMOD (p^b:ℕ)]:=by
      rw [Int.natCast_pow,Int.modEq_iff_dvd]
      exact (pow_dvd_pow _ (by omega:b≤0+(b+d)+1)).trans R
    exact E ((ZMod.intCast_eq_intCast_iff ..).mpr ((A i).trans (L.trans (A j).symm)))
  rintro ⟨W,R,L⟩ v
  apply (label_iff ha).mp
  refine ⟨tail (p^b) W,?_⟩
  intro i hi j hj N
  obtain ⟨I,X⟩:=mem_filter.mp hi
  obtain ⟨J,Y⟩:=mem_filter.mp hj
  have P (u:ι) (U:u∈S):Branch.digit (p^b) heights u=Branch.digit (p^b) W u:=
    (ZMod.intCast_eq_intCast_iff ..).mpr (R u U)
  have E:Branch.digit (p^b) W i=Branch.digit (p^b) W j:=
    (P _ I).symm.trans ((X.trans Y.symm).trans (P _ J))
  have Z:=L i I j J N
  rw [restore_pow p b W i,restore_pow p b W j,E] at Z
  exact (scaleGap _).mp Z

#print axioms budget_iff

end Packing

end Torus.Compression
