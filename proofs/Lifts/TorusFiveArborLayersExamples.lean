import TorusFiveArborLayersHeight
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}


namespace Layers
open Genuine
variable {F G:ι→Point} {x₀ y₀:ι} {R:Root p (p*m)} {Z:Play (p*m)→Play n→ℤ} {X Y:Play (p*m)}

open Crossing.Collapse

theorem at91125 (hn:0<n) (L:n.factorization 3≤15)
    (H:Cap 91125 n f) (J:182237≤V.card):
    FullCount 91125 2 f V ∧ Pair 91125 f V:=by
  have K:2*91125≤V.card+13:=by omega
  have E:excess n 3 6≤3:=by unfold excess;simp;omega
  have T:=Nat.pow_le_pow_right (by decide:0<3) (by omega:3≤6-excess n 3 6)
  exact actual (p:=3) (q:=5) (a:=6) (b:=3) (by decide) (by decide) (by decide)
    (by decide) (by decide) hn (by decide:13<edge 3 6) H K
    (Crossing.Collapse.at91125 hn L _ _ H V K) (by omega) (by omega)

theorem at91125_low (hn:0<n) (L:n.factorization 3≤14)
    (H:Cap 91125 n f) (J:182231≤V.card):
    FullCount 91125 2 f V ∧ Pair 91125 f V:=by
  have K:2*91125≤V.card+19:=by omega
  have E:excess n 3 6≤2:=by unfold excess;simp;omega
  have T:=Nat.pow_le_pow_right (by decide:0<3) (by omega:4≤6-excess n 3 6)
  exact actual (p:=3) (q:=5) (a:=6) (b:=3) (by decide) (by decide) (by decide)
    (by decide) (by decide) hn (by decide:19<edge 3 6) H K
    (Crossing.Collapse.at91125_low hn L _ _ H V K) (by omega) (by omega)

theorem at91125_points (hn:0<n) (L:n.factorization 3≤15)
    (H:Cap 91125 n f) (J:182237≤V.card) :
    ∃A⊆V,Fill.Thin 91125 f A ∧ Fill.Thin 91125 f (V \ A):=(at91125 hn L H J).2

end Layers


end Rect

end Torus.Projection.Energy.Fill
