import TorusFiveArborBoxJoined
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

theorem Minimal.dvd (hm:0<m) (hn:0<n) (D:Minimal m n):m∣n:=by
  apply (Nat.factorization_le_iff_dvd hm.ne' hn.ne').mp
  intro p
  by_cases Z:m.factorization p=0
  · rw [Z];exact Nat.zero_le _
  have P:p∈m.primeFactors:=by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    exact Z
  let :Fact p.Prime:=⟨Nat.prime_of_mem_primeFactors P⟩
  rw [D p P]
  exact Pencil.index_le p (Nat.pos_of_ne_zero Z)

variable [Fintype ι]

noncomputable def side (m:ℕ) (f:ι→Point) (i:ι):Finset ι:=
  univ.filter fun j=>¬Nat.Coprime m ((f j).2-(f i).2).natAbs

def CompletePair (m n:ℕ) (f:ι→Point) (V:Finset ι):Prop:=
  (Sheet m f V ∧ safe m n f V) ∧ (Sheet m f (univ \ V) ∧ safe m n f (univ \ V)) ∧
  ∀i∈V,∀j∈univ \ V,Apart m f i j

theorem CompletePair.cap (hm:0<m) (d:m∣n) (A:CompletePair m n f V):Cap m n f:=by
  have K:=combined hm d A.1.1 A.2.1.1 A.2.2 A.1.2 A.2.1.2
  rw [union_sdiff_of_subset (subset_univ V)] at K
  exact fun i j l=>K i (mem_univ i) j (mem_univ j) l (mem_univ l)

theorem side_iff (hm:1<m) (hn:0<n) (D:Minimal m n) (size:Fintype.card ι=2*m) (i:ι):
    Cap m n f ↔ CompletePair m n f (side m f i):=by
  have N:0<m:=by omega
  refine ⟨?_,fun K=>K.cap N (D.dvd N hn)⟩
  intro H
  obtain ⟨W,⟨Y,B,C,_⟩,_⟩:=two_sheets N hn D H size i
  have A:∀x∈W,∀y∈univ \ W,Apart m f x y:=by
    intro x X y Z
    exact apart_sheets N (two_test N H size) (at_minimum N hn D H size)
      (mem_univ _) (subset_univ _) C (fun E=>(mem_sdiff.mp E).2 X) Z
  have E:side m f i=W:=by
    ext x
    simp only [side,mem_filter,mem_univ,true_and,←apart_iff N]
    exact ⟨fun h=>Classical.byContradiction fun K=>h (A _ Y _ (mem_sdiff.mpr ⟨mem_univ _,K⟩)),
      B.common hm Y⟩
  rw [E]
  exact ⟨⟨B,fun x _ y _ z _=>H x y z⟩,⟨C,fun x _ y _ z _=>H x y z⟩,A⟩

#print axioms side_iff

end Box

end Torus.Projection
