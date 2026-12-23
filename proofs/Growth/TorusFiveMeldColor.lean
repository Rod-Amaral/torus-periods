import TorusFiveMeldBound
import TorusFiveRidgeExamples
namespace Torus.Duplex.Ridge.Meld
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

open Mirror.Spin Strips
variable [Fact q.Prime] {F:Board q a b t} {P Q:Row t}

theorem all_values (big:23≤q) (x:P.2≠Q.2) (p:F.Solid P) (r:F.Solid Q) (eq:F.e P=F.e Q) :
    (F.pal P).card=q := by
  have R := clear x p r eq
  have S := clear x.symm r p eq.symm
  have c := Duo.coincide Nat.prime_two (Mirror.Spin.Meld.sufficient big) (arc p) (arc r) R S
  have inj : Function.Injective (fun u => F.S (pos P u)) := by
    intro u v e
    by_contra n
    exact R.free u v u n (by rw [c];simp [det]) (Fair.twin e)
  rw [Board.pal,card_image_of_injective _ inj,card_univ,ZMod.card]


end Torus.Duplex.Ridge.Meld
