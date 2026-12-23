import TorusFiveArborBoxRequired
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

variable {g:ι→Point}

def Rescale (p:ℕ) (f g:ι→Point):Prop:=
  ∃y:ℤ,∀i,(f i).1=(g i).1 ∧ (f i).2=y+p*(g i).2

theorem shrink (hp:p.Prime) (x:ι) (D:∀i j,label f p i=label f p j):
    ∃g,Rescale p f g:=by
  let :NeZero p:=⟨hp.ne_zero⟩
  have E (i):(p:ℤ)∣(f i).2-(f x).2:=Int.modEq_iff_dvd.mp
    ((ZMod.intCast_eq_intCast_iff ..).mp (ZMod.val_injective p (D x i)))
  choose z Z using E
  exact ⟨fun i=>((f i).1,z i),(f x).2,fun i=>⟨rfl,by dsimp only;rw [←Z];ring⟩⟩

theorem Rescale.test (E:Rescale p f g) (H:AffineTest m k g V):AffineTest m k f V:=by
  obtain ⟨y,T⟩:=E
  intro t c
  rw [←H (t*p) (t*y+c)]
  congr 1
  ext i
  rw [pick,pick,mem_filter,mem_filter,(T i).1,(T i).2]
  ring_nf

theorem Rescale.down (E:Rescale p f g) (H:Cap m (p*n) f):Cap m n g:=by
  obtain ⟨y,T⟩:=E
  have K (x i):(f x).2-(f i).2=p*((g x).2-(g i).2):=by
    rw [(T x).2,(T i).2];ring
  intro i j l ij il jl
  rintro ⟨a,b,u,v,X,Y,R,B⟩
  apply H _ _ _ ij il jl
  refine ⟨a,b,u,p*v,?_,?_,?_,?_⟩
  · rwa [(T j).1,(T i).1]
  · rw [K,mul_left_comm a,Nat.cast_mul]
    exact Y.mul_left'
  · rwa [(T l).1,(T i).1]
  rw [K,mul_left_comm b,Nat.cast_mul]
  exact B.mul_left'

theorem OtherMin.down (D:OtherMin m (p*n) r) (hp:p.Prime) (hn:0<n)
    (co:r.Coprime p):OtherMin m n r:=by
  intro q Q
  obtain ⟨A,E⟩:=D q Q
  have F:q≠p:=by
    rintro rfl
    exact (hp.coprime_iff_not_dvd.mp co.symm) (Nat.dvd_of_mem_primeFactors Q)
  rw [Nat.factorization_mul hp.ne_zero hn.ne',add_apply,hp.factorization,
    Finsupp.single_eq_of_ne F,zero_add] at E
  exact ⟨A,E⟩

#print axioms Rescale.down

end Box

end Torus.Projection
