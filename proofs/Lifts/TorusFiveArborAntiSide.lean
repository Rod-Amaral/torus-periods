import TorusFiveArborAntiUp
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ}
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}


namespace Opposite
variable {d₀ e h:ℕ} {A₀ B₀ C₀:Point}

theorem oppose (Q:1<q) (R:1<r) (G:q.Coprime r) (D:0<d₀)
    (X:A₀.2=high d₀ q r n a)
    (Y:B₀.2=high d₀ q r n b)
    (Z:C₀.2=high d₀ q r n k)
    (I:a≠b) (U:a<n) (V:b<n)
    (N:¬A₀.1≡C₀.1 [ZMOD q]) (M:¬B₀.1≡C₀.1 [ZMOD q])
    (N₁:¬A₀.1≡C₀.1 [ZMOD r]) (M₁:¬B₀.1≡C₀.1 [ZMOD r]):
    ¬Line (q*r) (d₀*(q*r)^n) A₀ B₀ C₀:=by
  intro H
  have E:=swap (rotate H)
  rcases lt_or_gt_of_ne I with L|L
  · by_cases T:a<k
    · exact M (down Q G D X Y Z L T U H)
    exact N₁ (up R G D Y X Z L (by omega) V E)
  by_cases T:b<k
  · exact N (down Q G D Y X Z L T V E)
  exact M₁ (up R G D X Y Z L (by omega) U H)

abbrev Place (m:ℕ):=Fin 2×Fin m
abbrev Item (m p:ℕ):=Place m×Fin p

def special (x:Place m):Prop:=x.1.val=0 ∧ x.2.val<2
instance (x:Place m):Decidable (special x):=by unfold special;infer_instance

def step (x:Place m):ℕ:=if x.2.val<2 then m else x.2.val
def number (x:Item m p):ℕ:=2*x.2.val+x.1.2.val

def height (q r:ℕ) (x:Item m p):ℕ:=x.1.1.val+
  (if x.1.2.val<2 then 0 else m^x.1.2.val)+high (m^m) q r (2*p) (number x)

def side (q r:ℕ) (x:Item m p):Point:=(x.1.2.val,height q r x)

def base (x:Place m):ℕ:=if special x then 0 else x.1.val*m+x.2.val

def graph (x:Item m p):Point:=(x.2.val,base x.1+p*(x.2.val^2+x.1.2.val*x.2.val:ℕ))

#print axioms oppose

end Opposite

end Torus.Projection.Box.Copies.Secant
