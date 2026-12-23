import TorusFiveArborTiltCurves
import TorusFiveArborTiltInterval
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Rigid
open Transversal Strips Paired
variable [Fact p.Prime] {W:Finset ι} {u:ℤ→ℤ} {i j l:ι}
local notation "F" => ZMod p

def safe (m n:ℕ) (f:ι→Point) (W:Finset ι):Prop:=
  ∀i∈W,∀j∈W,∀l∈W,i≠j → i≠l → j≠l → ¬Line m n (f i) (f j) (f l)

def first (p:ℕ) (f:ι→Point) (i:ι):ZMod p:=(f i).1
def bottom (p:ℕ) (f:ι→Point) (i:ι):ZMod p:=(f i).2
def top (p:ℕ) (f:ι→Point) (i:ι):ZMod p:=((f i).2/p:ℤ)

theorem safe.bound (hm:0<m) (H:safe m n f W):Energy.Bound m 2 f W:=by
  intro t c
  by_contra! h
  obtain ⟨i,hi,j,hj,l,hl,ij,il,jl⟩:=two_lt_card.mp h
  have E {i:ι} (hi:i∈pick m (fun y=>t*y+c) f W):i∈W ∧ readout (t:ZMod m) (f i)=c:=by
    simp only [pick,mem_filter,←ZMod.intCast_eq_intCast_iff,Int.cast_add,Int.cast_mul,
      readout,col,low,sub_eq_iff_eq_add'] at hi ⊢
    exact hi
  exact H i (E hi).1 j (E hj).1 l (E hl).1 ij il jl (vertical_line hm
    ((E hj).2.trans (E hi).2.symm) ((E hl).2.trans (E hi).2.symm))

theorem safe.fullTest (hm:0<m) (H:safe m n f W) (size:W.card=m*2):
    AffineTest m 2 f W:=by
  intro t c
  apply le_antisymm (H.bound hm t c)
  have L:=Energy.lower_bound (V:=W) (f:=f) (k:=2) (d:=0) hm (fun y=>t*y+c)
    (by omega) (fun b=>by simp only [add_assoc];exact H.bound hm t (c+b))
  exact L

theorem safe.regular (H:safe p n f W) (size:W.card=p*2):
    Paired.regular W (first p f) (bottom p f):=by
  intro i hi t
  let c:=first p f i-t*bottom p f i
  let T:=W.filter fun j=>first p f j-t*bottom p f j=c
  have E:T=pick p (fun y=>t.val*y+c.val) f W:=by
    ext j
    simp only [T,pick,mem_filter,sub_eq_iff_eq_add',first,bottom,←ZMod.intCast_eq_intCast_iff,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  have M:T.card=2:=by rw [E];exact H.fullTest (Tree.prime p).pos size _ _
  have I:i∈T:=mem_filter.mpr ⟨hi,rfl⟩
  have J:=card_erase_of_mem I
  rw [M] at J
  obtain ⟨j,hj⟩:=card_eq_one.mp J
  have G (l:ι):l=j ↔ l∈W ∧ i≠l ∧ first p f l-first p f i=t*(bottom p f l-bottom p f i):=by
    rw [←mem_singleton,←hj,mem_erase]
    unfold T c
    rw [mem_filter,mul_sub]
    constructor
    · rintro ⟨ne,hl,h⟩
      exact ⟨hl,ne.symm,by linear_combination h⟩
    rintro ⟨hl,ne,h⟩
    exact ⟨ne.symm,hl,by linear_combination h⟩
  exact ⟨j,(G _).mp rfl,fun l=> (G l).mpr⟩

theorem safe.mixed (odd:2<p) (H:safe p (p^2) f W) (size:W.card=p*2):
    Paired.mixed W (bottom p f):=by
  by_contra no
  have eq {i j} (hi:i∈W) (hj:j∈W):bottom p f i=bottom p f j:=
    by_contra fun e=>no ⟨i,hi,j,hj,e⟩
  let e:=(equivFin W).symm
  have inj:Function.Injective (fun i=>(e i).val):=fun _ _ h=>e.injective (Subtype.ext h)
  have cap:HasCap p p W.card:=by
    refine ⟨fun i=>Paired.reduce p (f (e i)),?_⟩
    intro i j k ij ik jk L
    exact H _ (e i).property _ (e j).property _ (e k).property
      (inj.ne ij) (inj.ne ik) (inj.ne jk)
      (restore (eq (e j).property (e i).property) (eq (e k).property (e i).property) L)
  have h:=le_tau (Tree.prime p).pos cap
  rw [plane p (Tree.prime p) odd] at h
  omega

#print axioms safe.regular
#print axioms safe.mixed

end Rigid

end Torus.Projection
