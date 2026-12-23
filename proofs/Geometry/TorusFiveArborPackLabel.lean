import TorusFiveArborPackUpper
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

theorem scaleGap (R:ℤ) :
    Gap p a (b+d) (X,R+(p:ℤ)^b*Y) (U,R+(p:ℤ)^b*V) ↔ Gap p a d (X,Y) (U,V):=by
  simp only [Gap,add_sub_add_left_eq_sub,←mul_sub,
    show ∀t:ℕ,t+(b+d)+1=b+(t+d+1) by intro t;omega,pow_add _ b,
    Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))]

omit [Fact p.Prime] in
theorem highDigit (ha:0<a) (i j:ℕ) (I:i<p^d) (J:j<p^d) (N:i≠j):
    Gap p a d (X,(i:ℤ)+(p:ℤ)^d*Y) (U,(j:ℤ)+(p:ℤ)^d*V):=by
  refine ⟨0,ha,by simp,?_⟩
  intro T
  have B:((i:ℤ)+(p:ℤ)^d*Y)≡((j:ℤ)+(p:ℤ)^d*V) [ZMOD (p:ℤ)^d]:=
    Int.modEq_iff_dvd.mpr ((pow_dvd_pow _ (by omega:d≤0+d+1)).trans T)
  have G:(i:ℤ)≡j [ZMOD (p:ℤ)^d]:=
    (Int.ModEq.trans (show (i:ℤ)≡(i:ℤ)+(p:ℤ)^d*Y [ZMOD (p:ℤ)^d] by simp) B).trans (by simp)
  rw [←Int.natCast_pow,Int.natCast_modEq_iff] at G
  exact N (G.eq_of_lt_of_lt I J)

def Labels (p a d:ℕ) (S:Finset ι) (cols heights:ι→ℤ):Prop:=
  ∀i∈S,∀j∈S,i≠j → Gap p a d (cols i,heights i) (cols j,heights j)

theorem label_iff (ha:0<a):
    (∃H,Labels p a d S cols H) ↔ need p a S cols≤p^d:=by
  constructor
  · rintro ⟨H,G⟩
    let F:=fun i=> (Branch.digit (p^d) H i).val
    apply packed_iff.mp
    refine ⟨F,tail (p^d) H,?_,?_⟩
    · have R:S.image F⊆range (p^d):=by
        intro x hx
        obtain ⟨i,_,rfl⟩:=mem_image.mp hx
        exact mem_range.mpr (Branch.digit (p^d) H i).val_lt
      exact (card_le_card R).trans (card_range _).le
    intro i hi j hj N Q
    have B (i:ι):H i=(F i:ℤ)+(p:ℤ)^d*tail (p^d) H i:=by
      unfold F Branch.digit Branch.tail
      rw [ZMod.val_intCast,←Int.natCast_pow]
      exact (Int.emod_add_mul_ediv _ _).symm
    have K:=G _ hi _ hj N
    rw [B i,B j,Q] at K
    exact (scaleGap (b:=d) (d:=0) _).mp K
  intro L
  obtain ⟨F,H,I,G⟩:=packed_iff.mpr L
  obtain ⟨e,Q,A⟩:=rank (S.image F)
  refine ⟨fun i=>(↑(e (F i)):ℤ)+(p:ℤ)^d*H i,?_⟩
  intro i hi j hj N
  have K:=mem_image_of_mem F hi
  have B:=mem_image_of_mem F hj
  by_cases R:e (F i)=e (F j)
  · dsimp only
    rw [R]
    exact (scaleGap (b:=d) (d:=0) _).mpr (G _ hi _ hj N (A K B R))
  exact highDigit ha _ _ ((Q _ K).trans_le I) ((Q _ B).trans_le I) R

#print axioms label_iff

end Packing

end Torus.Compression
