import TorusFiveArborBoxSwitch
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

def Separates (m:ℕ) (f:ι→Point) (V:Finset ι):Prop:=
  ∀p∈m.primeFactors,Columnar m f V (label f p)

theorem one (N:0<m) (H:AffineTest m k f V) (J:Separates m f V) (X:i∈V):
    ∃W⊆V,i∈W ∧ AffineTest m 1 f W:=by
  let S:=m.primeFactors
  let e (p:ℕ):=m.factorization p
  have D (p) (P:p∈S):=Nat.prime_of_mem_primeFactors P
  have A:m=∏p∈S,p^e p:=(Nat.prod_primeFactors_pow_factorization N.ne')
  have G:=atlas D N A H J
  let c (p:ℕ):Rule e p:=⟨fun _=>(f i).1,fun _ _ _ _ _=>.refl _⟩
  have E:i∈hitsAll S e f V c:=mem_filter.mpr ⟨X,fun _ _=>.refl _⟩
  obtain ⟨W,Y,T,K⟩:=G.sheet (hitsAll_product _ _ _ _) E (V:=V) (fun _=>filter_subset _ _)
  refine ⟨W,Y,T,?_⟩
  intro t b
  let g (p:ℕ):Rule e p:=⟨fun y=>t*y+b,fun _ _ _ _ h=>(h.mul_left t).add_right b⟩
  have R:pick m (fun y=>t*y+b) f V⊆hitsAll S e f V g:=by
    intro x h
    obtain ⟨Z,B⟩:=mem_filter.mp h
    refine mem_filter.mpr ⟨Z,fun p _=>B.of_dvd ?_⟩
    exact Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd m p)
  have L:(hitsAll S e f V g).card=k:=by
    obtain ⟨u,U,F⟩:=hitsAll_eq D e V f g
    rw [←A] at U F
    rw [←F,H.every N U]
  have F:=eq_of_subset_of_card_le R (by rw [L,H t b])
  have Z:pick m (fun y=>t*y+b) f W=W∩hitsAll S e f V g:=by
    rw [←F]
    ext x
    simp only [pick,mem_filter,mem_inter]
    exact and_congr_right fun h=>iff_and_self.mpr fun _=>Y h
  rw [Z,K]

#print axioms one

end Box

end Torus.Projection
