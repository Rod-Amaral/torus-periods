import TorusFiveArborBoxDouble
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

def Apart (m:ℕ) (f:ι→Point) (i j:ι):Prop:=
  ∀p∈m.primeFactors,label f p i≠label f p j

theorem Apart.symm (E:Apart m f i j):Apart m f j i:=fun p h=>(E p h).symm

theorem hit_eq (hm:0<m) (H:AffineTest m k f V) (u:ℤ→ℤ) (U:Local m u):
    pick m u f V=hitsAll m.primeFactors (fun p=>m.factorization p) f V
      (fun p=>⟨u,U.restrict (Nat.ordProj_dvd m p)⟩):=by
  let e (p:ℕ):=m.factorization p
  let g (p:ℕ):Rule e p:=⟨u,U.restrict (Nat.ordProj_dvd m p)⟩
  have P (p) (h:p∈m.primeFactors):=Nat.prime_of_mem_primeFactors h
  have F:m=∏p∈m.primeFactors,p^e p:=Nat.prod_primeFactors_pow_factorization hm.ne'
  obtain ⟨v,B,E⟩:=hitsAll_eq P e V f g
  rw [←F] at B E
  apply eq_of_subset_of_card_le
  · intro x h
    obtain ⟨A,T⟩:=mem_filter.mp h
    exact mem_filter.mpr ⟨A,fun p _=>T.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd m p))⟩
  change (hitsAll m.primeFactors e f V g).card≤_
  rw [←E,H.every hm U,H.every hm B]

/-- Force one point without moving any choices at points whose height
    differs from the target at every prime. -/
theorem force (hm:0<m) (H:AffineTest m k f V) (X:i∈V) {u:ℤ→ℤ} (U:Local m u):
    ∃v,Local m v ∧ i∈pick m v f V ∧
      ∀j,Apart m f i j → (j∈pick m v f V ↔ j∈pick m u f V):=by
  let e (p:ℕ):=m.factorization p
  let a (p:ℕ):Rule e p:=⟨u,U.restrict (Nat.ordProj_dvd m p)⟩
  let b (p:ℕ):Rule e p:=⟨fun _=>(f i).1,fun _ _ _ _ _=>.refl _⟩
  have P (p) (h:p∈m.primeFactors):=Nat.prime_of_mem_primeFactors h
  have F:m=∏p∈m.primeFactors,p^e p:=Nat.prod_primeFactors_pow_factorization hm.ne'
  have K (p:ℕ):∃d:Rule e p,∀_h:p∈m.primeFactors,∀y:ℤ,
      d.val y=if (y:ZMod p).val=label f p i then (f i).1 else u y:=by
    by_cases h:p∈m.primeFactors
    · obtain ⟨d,D⟩:=splice (P p h) (a p) (b p) (label f p i)
      exact ⟨d,fun _=>D⟩
    exact ⟨a p,fun h'=>False.elim (h h')⟩
  choose g G using K
  obtain ⟨v,B,E⟩:=hitsAll_eq P e V f g
  rw [←F] at B E
  refine ⟨v,B,?_,?_⟩
  · rw [E]
    refine mem_filter.mpr ⟨X,?_⟩
    intro p h
    rw [G _ h,ite_eq_left (show ((f i).2:ZMod p).val=label f p i from rfl)]
  intro j J
  rw [E,hit_eq hm H u U,hitsAll,hitsAll,mem_filter,mem_filter]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro h
  rw [G _ h,ite_eq_right (show ((f j).2:ZMod p).val≠label f p i from J.symm p h)]

#print axioms force

end Box

end Torus.Projection
