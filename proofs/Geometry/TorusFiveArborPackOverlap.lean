import TorusFiveArborPackAlign
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

variable {W:ι→ℤ}

omit [Fact p.Prime] in
theorem agree (R:Same p b S heights W) (I:i∈S):heights i≡W i [ZMOD (p:ℤ)^b]:=by
  rw [←Int.natCast_pow]
  exact R i I

omit [Fact p.Prime] in
theorem mustAlign (R:Same p (D+t) S heights W) (L:Labels p (t+a) D S cols W):
    Aligned p D t a S cols heights:=by
  intro i hi j hj N
  have B:=agree R hi
  have C:=agree R hj
  have F:=L _ hi _ hj N
  constructor
  · intro E
    exact keepsPrefix F (B.symm.trans (E.trans C))
  intro E
  exact transferGap F B.symm C.symm (fun Q=>E (B.trans (Q.trans C.symm)))

theorem mustFit (R:Same p (D+t) S heights W) (L:Labels p (t+a) D S cols W):
    Remaining p D t a S cols heights:=by
  intro v
  apply tagsOne.mp
  refine ⟨tail (p^(D+t)) W,?_⟩
  intro i hi j hj N
  obtain ⟨I,X⟩:=mem_filter.mp hi
  obtain ⟨J,Y⟩:=mem_filter.mp hj
  have K:=(digit_iff p (D+t) heights i j).mp (X.trans Y.symm)
  have E:=(digit_iff p (D+t) W i j).mpr ((agree R I).symm.trans (K.trans (agree R J)))
  have F:=L _ I _ J N
  rw [restore_pow p (D+t) W i,restore_pow p (D+t) W j,E] at F
  exact (stripCols ((mustAlign R L _ I _ J N).1 K) _).mp F

theorem overlap_iff :
    Aligned p D t a S cols heights ∧ Remaining p D t a S cols heights ↔
      ∃W,Same p (D+t) S heights W ∧ Labels p (t+a) D S cols W:=by
  constructor
  · rintro ⟨G,B⟩
    choose H K using (fun v=>tagsOne.mpr (B v))
    let V:=Branch.digit (p^(D+t)) heights
    let W:=fun i=>(↑(V i).val:ℤ)+(p:ℤ)^(D+t)*H (V i) i
    have A:Same p (D+t) S heights W:=by
      intro i _
      rw [restore_pow p (D+t) heights i,Int.natCast_pow]
      unfold W V
      exact (show (↑(Branch.digit (p^(D+t)) heights i).val:ℤ)+(p:ℤ)^(D+t)*tail (p^(D+t)) heights i≡
        ↑(Branch.digit (p^(D+t)) heights i).val [ZMOD (p:ℤ)^(D+t)] by simp).trans (by simp)
    refine ⟨W,A,?_⟩
    intro i hi j hj N
    obtain ⟨M,L⟩:=G _ hi _ hj N
    by_cases E:V i=V j
    · unfold W
      rw [E]
      exact (stripCols (M ((digit_iff ..).mp E)) _).mpr
        (K (V j) _ (mem_filter.mpr ⟨hi,E⟩) _ (mem_filter.mpr ⟨hj,rfl⟩) N)
    have Q:=mt (digit_iff p (D+t) heights i j).mpr E
    exact transferGap (L Q) (agree A hi) (agree A hj) Q
  rintro ⟨_,R,L⟩
  exact ⟨mustAlign R L,mustFit R L⟩

#print axioms overlap_iff

end Packing

end Torus.Compression
