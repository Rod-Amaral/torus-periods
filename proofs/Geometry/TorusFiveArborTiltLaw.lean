import TorusFiveArborTiltEvery
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Law
variable {M:Type} [AddCommGroup M] {w:ι→M} {u:ℤ→ℤ} {S:AddSubgroup M}

noncomputable def response (m:ℕ) (u:ℤ→ℤ) (f:ι→Point) (w:ι→M) (V:Finset ι):M:=
  ∑i∈pick m u f V,w i

def Straight (m:ℕ) (f:ι→Point) (w:ι→M) (V:Finset ι) (S:AddSubgroup M):Prop:=
  ∀t c:ℤ,response m (fun y=>t*y+c) f w V∈S

/-- No m-torsion in the quotient by S. -/
def Cancel (m:ℕ) (S:AddSubgroup M):Prop:=∀z:M,m • z∈S → z∈S

theorem Cancel.of_dvd (C:Cancel m S) (D:d∣m):Cancel d S:=by
  obtain ⟨a,rfl⟩:=D
  intro z h
  apply C
  rw [mul_comm,mul_smul]
  exact S.nsmul_mem h a

theorem response_eq :
    response m u f w V=∑i∈V,if (f i).1 ≡ u (f i).2 [ZMOD m] then w i else 0:=by
  rw [response,pick,sum_filter]

theorem lower_identity [NeZero m] (D:d∣m) (x y:ℤ) (w:M):
    (∑t:ZMod m,if (t.val:ℤ) ≡ 0 [ZMOD d] then
      (if x ≡ y+t.val [ZMOD m] then w else 0) else 0)=
    if x ≡ y [ZMOD d] then w else 0:=by
  let c:ZMod m:=↑x-↑y
  have E (t:ZMod m):x ≡ y+t.val [ZMOD m] ↔ c=t:=by
    simp only [←ZMod.intCast_eq_intCast_iff,Int.cast_add,Int.cast_natCast,
      ZMod.natCast_zmod_val,c,sub_eq_iff_eq_add']
  have L:=((E c).mpr rfl).of_dvd (show (d:ℤ)∣m by exact_mod_cast D)
  rw [sum_eq_single_of_mem c (mem_univ c)]
  · have K:(c.val:ℤ) ≡ 0 [ZMOD d] ↔ x ≡ y [ZMOD d]:=by
      constructor
      · intro h
        exact L.trans (by simpa using h.add_left y)
      intro h
      simpa using (L.symm.trans h).sub_right y
    simp only [K,ite_eq_left ((E c).mpr rfl)]
  intro t _ ne
  simp only [ite_eq_right ((not_congr (E t)).mpr (Ne.symm ne)),ite_self]

theorem Straight.restrict (hm:0<m) (H:Straight m f w V S) (D:d∣m):
    Straight d f w V S:=by
  let _:NeZero m:=⟨hm.ne'⟩
  intro t c
  have E:response d (fun y=>t*y+c) f w V=
      ∑b:ZMod m,if (b.val:ℤ) ≡ 0 [ZMOD d] then
        response m (fun y=>t*y+(c+b.val)) f w V else 0:=by
    simp only [response_eq,←add_assoc,ite_sum_zero]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _=>(lower_identity D _ _ _).symm
  rw [E]
  apply S.sum_mem
  intro b _
  split
  · exact H _ _
  exact S.zero_mem

#print axioms Straight.restrict

end Law

end Torus.Projection
