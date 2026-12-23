import TorusFiveInkSharp
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

open Mirror.Spin Strips
variable [Fact q.Prime] {F:Board q a b t} {P Q:Row t}

theorem all_values (big:17≤q) (x:P.2≠Q.2) (p:F.Solid P) (r:F.Solid Q) (eq:F.e P=F.e Q) :
    (F.pal P).card=q := by
  have R := clear x p r eq
  have S := clear x.symm r p eq.symm
  have c := Duo.coincide Nat.prime_two (Mirror.Spin.Ink.sufficient big) (arc p) (arc r) R S
  have inj : Function.Injective (fun u => F.S (pos P u)) := by
    intro u v e
    by_contra n
    exact R.free u v u n (by rw [c];simp [det]) (Fair.twin e)
  rw [Board.pal,card_image_of_injective _ inj,card_univ,ZMod.card]


theorem rate (F:Board q a b t) (big:17≤q) : F.rate (q-1) := by
  intro i k x y xy h c e
  rw [all_values big (P:=(i,x)) (Q:=(k,y)) xy h c e,
    all_values big (P:=(k,y)) (Q:=(i,x)) xy.symm c h e.symm]
  omega

end Torus.Duplex.Ridge.Palette
