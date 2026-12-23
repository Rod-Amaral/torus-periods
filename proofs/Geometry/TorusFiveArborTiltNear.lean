import TorusFiveArborTiltMissing
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Near
open Transversal Strips
variable {x y:ℤ} {i j:ι} {W:Finset ι}

/-- No slope reads more than two indices in a single position. -/
def Bound (m:ℕ) (f:ι→Point) (V:Finset ι):Prop:=
  ∀ t c:ℤ,(V.filter fun i=>(f i).1 ≡ t*(f i).2+c [ZMOD m]).card≤2

def Apart (p a:ℕ) (X Y:Point):Prop:=
  (¬(p:ℤ)^a∣Y.1-X.1) ∧ ∀d<a,(p:ℤ)^d∣Y.1-X.1 → (p:ℤ)^(d+1)∣Y.2-X.2

def Split (p a:ℕ) (f:ι→Point) (V:Finset ι):Prop:=
  ∃u:ι→Bool,∀i∈V,∀j∈V,i≠j → u i=u j → Apart p a (f i) (f j)

theorem fromCap [Fintype ι] (hm:0<m) (H:Cap m n f):Bound m f univ:=by
  let _:NeZero m:=⟨hm.ne'⟩
  intro t c
  apply le_trans _ (capBound H t c)
  apply card_le_card
  intro i hi
  simp only [panel,mem_filter,←ZMod.intCast_eq_intCast_iff,Int.cast_add,Int.cast_mul,
    readout,col,low,sub_eq_iff_eq_add',mem_univ] at hi ⊢
  exact hi

theorem Bound.size (hm:0<m) (H:Bound m f V):V.card≤2*m:=by
  let _:NeZero m:=⟨hm.ne'⟩
  let g:ι→ZMod m:=fun i=>(f i).1
  have E:(∑c:ZMod m,(V.filter fun i=>g i=c).card)=V.card:=by
    rw [sum_card_fiberwise_eq_card_filter V univ g]
    simp
  rw [←E,mul_comm]
  apply le_trans (sum_le_card_nsmul _ _ 2 ?_)
  · simp [ZMod.card]
  intro c _
  apply le_trans _ (H 0 c.val)
  apply card_le_card
  intro i hi
  simpa only [mem_filter,g,zero_mul,zero_add,←ZMod.intCast_eq_intCast_iff,
    Int.cast_natCast,ZMod.natCast_zmod_val] using hi

theorem Bound.mass (H:Bound m f V) (x y:ℤ):
    (∑i∈V,hits m ((f i).1-x) ((f i).2-y))≤2*m:=by
  unfold hits
  rw [sum_comm,mul_comm]
  apply le_trans (sum_le_card_nsmul _ _ 2 ?_)
  · simp
  intro t _
  rw [←card_filter]
  apply le_trans _ (H t.val (x-t.val*y))
  apply card_le_card
  intro i hi
  have A:=(mem_filter.mp hi).2
  rw [Int.modEq_iff_dvd] at A
  refine mem_filter.mpr ⟨(mem_filter.mp hi).1,?_⟩
  rw [Int.modEq_iff_dvd]
  convert A using 1
  ring

theorem zeroApart (hp:p.Prime) {X Y:Point}
    (Z:hits (p^a) (Y.1-X.1) (Y.2-X.2)=0):Apart p a X Y:=by
  rw [hits_eq (Nat.pow_pos hp.pos)] at Z
  obtain ⟨d,h,E⟩:=(Nat.dvd_prime_pow hp).mp
    (Int.ofNat_dvd.mp (Int.gcd_dvd_right (Y.2-X.2) (p^a:ℕ)))
  rw [E,Nat.cast_pow] at Z
  have D:¬(p:ℤ)^d∣Y.1-X.1:=by
    intro w
    rw [ite_eq_left w] at Z
    exact (pow_ne_zero _ hp.ne_zero) Z
  refine ⟨fun g=>D ((pow_dvd_pow _ h).trans g),?_⟩
  intro j _ w
  have L:j+1≤d:=by by_contra! h; exact D ((pow_dvd_pow _ (show d≤j by omega)).trans w)
  have G:=Int.gcd_dvd_left (Y.2-X.2) (p^a:ℕ)
  rw [E,Nat.cast_pow] at G
  exact (pow_dvd_pow _ L).trans G

#print axioms Bound.mass
#print axioms zeroApart

end Near

end Torus.Projection
