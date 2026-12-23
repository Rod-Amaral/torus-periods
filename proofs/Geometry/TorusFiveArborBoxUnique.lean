import TorusFiveArborBoxLayers
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

variable {W T:Finset ι}

theorem hits_mono (A:W⊆V) (g:∀p,Rule e p):
    hitsAll S e f W g⊆hitsAll S e f V g:=by
  intro i hi
  obtain ⟨E,F⟩:=mem_filter.mp hi
  exact mem_filter.mpr ⟨A E,F⟩

theorem included (N:0<m) (H:AffineTest m k f V) (J:Separates m f V)
    (A:W⊆V) (B:T⊆V) (U:AffineTest m 1 f W) (D:AffineTest m 1 f T)
    (I:i∈W) (Y:i∈T):W⊆T:=by
  let S:=m.primeFactors
  let e (p:ℕ):=m.factorization p
  have P (p) (h:p∈S):=Nat.prime_of_mem_primeFactors h
  have F:m=∏p∈S,p^e p:=Nat.prod_primeFactors_pow_factorization N.ne'
  have AV:=atlas P N F H J
  have AW:=atlas P N F U (J.restrict A)
  have AT:=atlas P N F D (J.restrict B)
  let c (x:ι) (p:ℕ):Rule e p:=⟨fun _=>(f x).1,fun _ _ _ _ _=>.refl _⟩
  intro j hj
  have X (s:Finset ℕ) (Z:s⊆S):∃x,x∈hitsAll S e f W (patch s (c i) (c j)) ∧
      x∈hitsAll S e f T (patch s (c i) (c j)):=by
    induction s using Finset.induction_on with
    | empty=>
      have R:patch ∅ (c i) (c j)=c i:=by funext p;simp [patch]
      rw [R]
      exact ⟨i,mem_filter.mpr ⟨I,fun _ _=>.refl _⟩,mem_filter.mpr ⟨Y,fun _ _=>.refl _⟩⟩
    | @insert p s _ ih=>
      obtain ⟨M,sub⟩:=insert_subset_iff.mp Z
      obtain ⟨x,K,L⟩:=ih sub
      obtain ⟨y,E,G⟩:=AW.reach M (patchStep p s (c i) (c j)) K
      obtain ⟨z,Q,R⟩:=AT.reach M (patchStep p s (c i) (c j)) L
      have eq:y=z:=AV.unique p M _ (hits_mono A _ E) (hits_mono B _ Q) (G.trans R.symm)
      exact ⟨y,E,eq ▸ Q⟩
  obtain ⟨x,K,L⟩:=X S Subset.rfl
  rw [(hitsAll_product _ _ _ _).fixed] at K L
  obtain ⟨u,M,Z⟩:=hitsAll_eq P e W f (c j)
  rw [←F] at M Z
  have E:(hitsAll S e f W (c j)).card=1:=by rw [←Z,U.every N M]
  have jj:j∈hitsAll S e f W (c j):=mem_filter.mpr ⟨hj,fun _ _=>.refl _⟩
  have eq:j=x:=card_le_one.mp E.le _ jj _ K
  exact eq.symm ▸ (mem_filter.mp L).1

theorem unique (N:0<m) (H:AffineTest m k f V) (J:Separates m f V)
    (A:W⊆V) (B:T⊆V) (U:AffineTest m 1 f W) (D:AffineTest m 1 f T)
    (I:i∈W) (Y:i∈T):W=T:=
  Subset.antisymm (included N H J A B U D I Y) (included N H J B A D U Y I)

#print axioms unique

end Box

end Torus.Projection
