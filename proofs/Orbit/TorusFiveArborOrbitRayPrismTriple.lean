import TorusFiveArborOrbitRayPrismIndex
namespace Torus.Duplex.Reflection
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {q:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {a b d e f g h r s t u v w x y z:ZMod q}


variable {i j k:Root}

theorem third_direction (M:i≠j) (N:i≠k) (O:j≠k):i.1≠j.1 ∨ i.1≠k.1:=by
  exact (by decide:∀i j k:Root,i≠j→i≠k→j≠k→i.1≠j.1 ∨ i.1≠k.1) i j k M N O

theorem triple (M:i≠j) (N:i≠k) (O:j≠k) (R:r≠0) (S:s≠0) (T:t≠0)
    (E:blend r s (center q i) (center q j)=scale t (center q k)):False:=by
  have U:=third_direction M N O
  have G (b:Bool):sign q b≠0:=by cases b <;> simp [sign]
  simp only [blend,scale,center] at E
  split_ifs at E <;> simp only [Prod.mk.injEq,mul_zero,zero_add,add_zero] at E <;>
    first | exact (mul_ne_zero R (G _)) E.2.1
          | exact (mul_ne_zero R (G _)) E.2.2
          | exact (mul_ne_zero S (G _)) E.2.1
          | exact (mul_ne_zero S (G _)) E.2.2
          | exact (mul_ne_zero T (G _)) E.2.1.symm
          | exact (mul_ne_zero T (G _)) E.2.2.symm
          | grind

end
end Torus.Duplex.Reflection
