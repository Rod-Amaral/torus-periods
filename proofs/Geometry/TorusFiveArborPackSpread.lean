import TorusFiveArborPackBound
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

omit [Fact p.Prime] in
theorem distribute (f:ZMod p→ℕ) [NeZero p] (A:(∑r,f r)≤S.card):
    ∃C:ι→ZMod p, ∀r,f r≤(S.filter (fun i=>C i=r)).card:=by
  let I:=Σr:ZMod p,Fin (f r)
  have size:Fintype.card I≤Fintype.card ↥S:=by
    simpa [I,Fintype.card_sigma] using A
  obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le size
  let L:=fun i:ι=>∃u:I,(e u).val=i
  let C:=fun i=>if h:L i then (Classical.choose h).1 else (0:ZMod p)
  have B (u:I):C (e u).val=u.1:=by
    have H:L (e u).val:=⟨u,rfl⟩
    have E:Classical.choose H=u:=e.injective (Subtype.ext (Classical.choose_spec H))
    simp only [C,dite_eq_left H,E]
  refine ⟨C,?_⟩
  intro r
  let g:Fin (f r)→↥(S.filter (fun i=>C i=r)):=fun i=>
    ⟨(e ⟨r,i⟩).val,mem_filter.mpr ⟨(e _).2,B _⟩⟩
  have K:Function.Injective g:=by
    intro i j E
    have V:=(congrArg Subtype.val E)
    have Q:e ⟨r,i⟩=e ⟨r,j⟩:=Subtype.ext V
    exact eq_of_heq (Sigma.mk.inj_iff.mp (e.injective Q)).2
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective g K

theorem sameNeed {cols':ι→ℤ} (Q:∀i∈S,cols i=cols' i):
    need p a S cols≤need p a S cols':=by
  apply packed_iff.mp
  obtain ⟨F,H,I,G⟩:=enough (cols:=cols') (a:=a) (S:=S) (p:=p) le_rfl
  refine ⟨F,H,I,?_⟩
  intro i hi j hj N T
  rw [Q _ hi,Q _ hj]
  exact G i hi j hj N T

theorem assemble (C:ι→ZMod p) (L:ZMod p→ι→ℤ):
    ∃X:ι→ℤ,∀r,need p a (S.filter (fun i=>C i=r)) (L r)≤
      need p a (child p S X r) (tail p X):=by
  let X:=fun i=>(↑(C i).val:ℤ)+p*L (C i) i
  have B:Branch.digit p X=C:=by
    funext i
    simp [X,Branch.digit]
  refine ⟨X,?_⟩
  intro r
  rw [Branch.child,B]
  apply sameNeed
  intro i hi
  have Q:=(mem_filter.mp hi).2
  rw [Branch.tail]
  unfold X
  rw [Q,Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr (prime p).ne_zero),
    Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast r.val_lt),zero_add]

#print axioms distribute
#print axioms assemble

end Packing

end Torus.Compression
