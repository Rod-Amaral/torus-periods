import TorusFiveArborPackSharp
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

variable [Fintype ι]

omit [Fact p.Prime] in
theorem slice_bound (hr:0<r) (co:(r*s).Coprime p)
    (G:Cap (r*p^a) (s*p^b) g) (v:ZMod (p^b)):
    (child (p^b) univ (fun i=>(g i).2) v).card≤tau r s:=by
  let V:=child (p^b) univ (fun i=>(g i).2) v
  let e:=(equivFin V).symm
  apply le_tau hr
  refine ⟨fun i=>g (e i),?_⟩
  have E (i:Fin V.card):((g (e i)).2:ZMod (p^b))=v:=(mem_filter.mp (e i).2).2
  have I:Function.Injective (fun i=> (e i).val):=Subtype.val_injective.comp e.injective
  intro i j k ij ik jk L
  apply G _ _ _ (I.ne ij) (I.ne ik) (I.ne jk)
  apply (Torus.split ((co.pow_right a).mul_right (co.pow_right b)) _ _ _).mpr
  have K (j:Fin V.card):(g (e j)).2-(g (e i)).2≡0 [ZMOD (p^b:ℕ)]:=by
    have H:=(ZMod.intCast_eq_intCast_iff ..).mp ((E j).trans (E i).symm)
    simpa using H.sub (Int.ModEq.refl (n:=((p^b:ℕ):ℤ)) (g (e i)).2)
  exact ⟨L,(g (e j)).1-(g (e i)).1,(g (e k)).1-(g (e i)).1,1,0,by simp,by simpa using K j,by simp,by simpa using K k⟩

theorem automatic (hr:0<r) (co:(r*s).Coprime p) (G:Cap (r*p^a) (s*p^b) g)
    (U:tau r s<threshold p a (p^d+1)):
    Budget p a b d univ (fun i=>(g i).1) (fun i=>(g i).2):=by
  intro v
  exact packed_iff.mp ((sharp _).mpr ((slice_bound hr co G v).trans_lt U) _)

#print axioms automatic

end Packing

end Torus.Compression
