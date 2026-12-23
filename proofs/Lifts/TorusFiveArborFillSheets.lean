import TorusFiveArborFillTwo
import TorusFiveArborDoubleLaw
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


open Box Box.Cycle.Pattern

def Thin (m:ℕ) (f:ι→Point) (V:Finset ι) :=
  ∀u:ℤ→ℤ,Local m u → (pick m u f V).card≤1

def Pair (m:ℕ) (f:ι→Point) (V:Finset ι) :=
  ∃S⊆V,Thin m f S ∧ Thin m f (V \ S)

theorem thin_left (hm:0<m) {g:κ→Point} {S:Finset (ι⊕κ)}
    (T:AffineTest m 1 (Sum.elim f g) S)
    (L:∀i∈V,Sum.inl i∈S) : Thin m f V :=by
  intro u U
  rw [←T.every hm U]
  apply card_le_card_of_injOn Sum.inl
  · intro i I
    obtain ⟨A,B⟩:=mem_filter.mp I
    exact mem_filter.mpr ⟨L _ A,B⟩
  exact Sum.inl_injective.injOn

theorem minus {A B:Finset ι} {i:ι} (X:i∈A) (Y:i∉B) : i∈A \ B:=mem_sdiff.mpr ⟨X,Y⟩

theorem pair (hm:0<m) (D:Margin m d) (F:m.primeFactors.card≤2)
    (H:Abundant m 2 d f V) : Pair m f V:=by
  obtain ⟨κ,g,U,_,_,A⟩:=(two hm D).finish hm H
  have K:=of_few hm F _ _ _ _ A.test
  cases K with
  | @next k V' W L B _ =>
    let S:=V.filter fun i=>Sum.inl i∈W
    refine ⟨S,filter_subset _ _,thin_left hm B (fun _ I=>(mem_filter.mp I).2),?_⟩
    apply thin_left hm (Box.peel (k:=1) A.test L B)
    intro i I
    obtain ⟨P,Q⟩:=mem_sdiff.mp I
    exact minus (by simpa using P) (fun Z=>Q (mem_filter.mpr ⟨P,Z⟩))

theorem actual [Fintype ι] (hm:0<m) (D:Margin m d) (F:m.primeFactors.card≤2)
    (H:Cap m n f) (J:2*m≤Fintype.card ι+d):Pair m f univ:=by
  apply pair hm D F
  exact ⟨Near.fromCap hm H,by rw [card_univ,mul_comm m];exact J⟩

open Transversal Strips

theorem projection [Fintype ι] {s:ℕ} (hm:0<m) (hr:0<r)
    (co:(r*s).Coprime (m*n)) (cap:Cap (r*m) (s*n) f)
    (size:Fintype.card ι+d=m*tau r s) (D:Small m d) :
    ∃(κ:Type) (g:κ→Point) (U:Finset κ),U.card=d ∧
      ∀u:ℤ→ℤ,Local m u → (pick m u f univ).card+(pick m u g U).card=tau r s :=by
  let _:NeZero m:=⟨hm.ne'⟩
  exact reconstruction hm D (ofAtMost (projectionBound hr co cap)) (by rwa [card_univ])

end Torus.Projection.Energy.Fill
