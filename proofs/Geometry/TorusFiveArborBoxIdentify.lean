import TorusFiveArborBoxBase
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

variable {u v w:ℤ→ℤ} {l:ι}


theorem Family.identify (hr:1<r) (hp:p.Prime) (H:Family r p a f V)
    (U:Local (p^a) u) (B:Local r v)
    (I:i∈pick r v f (pick (p^a) u f V)) (J:j∈pick r v f (pick (p^a) u f V))
    (D:label f p i≠label f p j) (W:Local (p^a) w):
    ∃x∈pick (p^a) w f V,∀l∈pick (p^a) w f V,
      sameSide p r f i j l ↔ ¬Apart r f x l:=by
  obtain ⟨g,G,S⟩:=mixing (f:=f) (V:=V) hp W U (label f p i)
  obtain ⟨h,K,T⟩:=mixing (f:=f) (V:=V) hp U W (label f p i)
  have Y:j∈pick r v f (pick (p^a) g f V):=by
    obtain ⟨A,E⟩:=mem_filter.mp J
    exact mem_filter.mpr ⟨(S j).mpr (by rwa [ite_eq_right D.symm]),E⟩
  have X:i∈pick r v f (pick (p^a) h f V):=by
    obtain ⟨A,E⟩:=mem_filter.mp I
    exact mem_filter.mpr ⟨(T i).mpr (by rwa [ite_eq_left rfl]),E⟩
  have N:0<r:=by omega
  have ij:i≠j:=fun e=>D (by rw [e])
  have only (z) (A:z∈pick r v f (pick (p^a) u f V)):z=i ∨ z=j:=by
    obtain ⟨y,_,_,R⟩:=second_of_pair ((H _ U).size.every N B) I
    by_cases E:z=i
    · exact .inl E
    exact .inr ((R z A E).trans (R j J ij.symm).symm)
  obtain ⟨x,R,jx,_⟩:=second_of_pair ((H _ G).size.every N B) Y
  obtain ⟨y,P,iy,_⟩:=second_of_pair ((H _ K).size.every N B) X
  have O:label f p x=label f p i:=by
    by_contra e
    have Hx:=mem_filter.mp R
    have L:=(S x).mp Hx.1
    rw [ite_eq_right e] at L
    exact e (by rw [(only x (mem_filter.mpr ⟨L,Hx.2⟩)).resolve_right jx.symm])
  have Q:label f p y≠label f p i:=by
    intro e
    have Hy:=mem_filter.mp P
    have L:=(T y).mp Hy.1
    rw [ite_eq_left e] at L
    exact D (e.symm.trans (congrArg (label f p) ((only y
      (mem_filter.mpr ⟨L,Hy.2⟩)).resolve_left iy.symm)))
  have C:x∈pick r v f (pick (p^a) w f V):=by
    have L:=(S x).mp (mem_filter.mp R).1
    rw [ite_eq_left O] at L
    exact mem_filter.mpr ⟨L,(mem_filter.mp R).2⟩
  have F:y∈pick r v f (pick (p^a) w f V):=by
    have L:=(T y).mp (mem_filter.mp P).1
    rw [ite_eq_right Q] at L
    exact mem_filter.mpr ⟨L,(mem_filter.mp P).2⟩
  have xy:x≠y:=fun e=>Q (e ▸ O)
  refine ⟨x,(mem_filter.mp C).1,?_⟩
  intro l L
  unfold sameSide
  split
  next e=>
    have Z:=(S l).mpr (by rwa [ite_eq_left e])
    exact ((H _ G).opposite hr (mem_filter.mp R).1 (mem_filter.mp Y).1 Z
      ((H _ G).labels hr B R Y jx.symm)).symm
  next e=>
    have Z:=(T l).mpr (by rwa [ite_eq_right e])
    exact ((H _ K).opposite hr (mem_filter.mp X).1 (mem_filter.mp P).1 Z
      ((H _ K).labels hr B X P iy)).trans
        ((H _ W).opposite hr (mem_filter.mp C).1 (mem_filter.mp F).1 L
          ((H _ W).labels hr B C F xy)).symm

#print axioms Family.identify

end Box

end Torus.Projection
