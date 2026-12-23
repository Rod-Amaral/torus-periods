import TorusFiveArborBoxIdentify
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

variable {u v w:ℤ→ℤ} {l:ι}


theorem Family.uniform (hr:1<r) (hp:p.Prime) (H:Family r p a f V)
    (I:i∈V) (J:j∈V) (D:label f p i≠label f p j):
    ∃W⊆V,∀w,Local (p^a) w → Sheet r f (pick (p^a) w f W):=by
  obtain ⟨u,v,U,B,x,X,y,Y,E⟩:=H.base hr hp I J D
  refine ⟨V.filter (sameSide p r f x y),filter_subset _ _,?_⟩
  intro w W
  obtain ⟨z,Z,T⟩:=H.identify hr hp U B X Y E W
  have K:pick (p^a) w f (V.filter (sameSide p r f x y))=
      (pick (p^a) w f V).filter (fun l=>¬Apart r f z l):=by
    ext l
    simp only [pick,mem_filter]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨⟨a,c⟩,(T l (mem_filter.mpr ⟨a,c⟩)).mp b⟩
    rintro ⟨⟨a,c⟩,b⟩
    exact ⟨⟨a,(T l (mem_filter.mpr ⟨a,c⟩)).mpr b⟩,c⟩
  rw [K]
  exact ((H _ W).sides hr Z).1

def Partial (m r:ℕ) (f:ι→Point) (V:Finset ι):Prop:=
  ∀q∈r.primeFactors,Columnar m f V (label f q)

theorem family_of (hm:0<m) (A:m=p^a*r) (co:(p^a).Coprime r)
    (H:AffineTest m 2 f V) (J:Partial m r f V):Family r p a f V:=by
  subst m
  intro u U
  constructor
  · intro t c
    obtain ⟨w,W,E⟩:=merge (f:=f) (V:=V) co U
      (show Local r (fun y=>t*y+c) from fun _ _ _ _ h=>(h.mul_left t).add_right c)
    rw [←E,H.every hm W]
  intro q Q t c
  obtain ⟨w,W,E⟩:=merge (f:=f) (V:=V) co U
    (show Local r (fun y=>t*y+c) from fun _ _ _ _ h=>(h.mul_left t).add_right c)
  rw [←E]
  exact (J q Q).every hm W

theorem extract (hr:1<r) (hp:p.Prime) (hm:0<m) (A:m=p^a*r) (co:(p^a).Coprime r)
    (H:AffineTest m 2 f V) (J:Partial m r f V)
    (X:i∈V) (Y:j∈V) (D:label f p i≠label f p j):
    ∃W⊆V,AffineTest m 1 f W ∧ AffineTest m 1 f (V \ W):=by
  obtain ⟨W,K,T⟩:=(family_of hm A co H J).uniform hr hp X Y D
  suffices B:AffineTest m 1 f W from ⟨W,K,B,peel (k:=1) H K B⟩
  subst m
  intro t c
  have L (l):Local l (fun y=>t*y+c):=fun _ _ _ _ h=>(h.mul_left t).add_right c
  rw [pick_mul (u:=fun y=>t*y+c) (v:=fun y=>t*y+c) co (fun _=>.refl _) (fun _=>.refl _)]
  exact T _ (L _) _ (L _)

#print axioms extract

end Box

end Torus.Projection
