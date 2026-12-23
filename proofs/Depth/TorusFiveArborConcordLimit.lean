import TorusFiveArborNineTimes
import TorusFiveArborSeedHeight
import TorusFiveArborConcordPrefix
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p

theorem length_limit {c K:ℕ} (H:Feasible 3 (a+2) (2*(a+2)+c) z)
    (M:Active (root 3 z)) (pos:0<K) (small:K≤a+1)
    (bound:∀t:ℕ,K≤t → t≤a+1 → 2*t+c≤heightIndex 3 t):
    3+2*(a+1)<4*3^(3*(K-1+c)+4):=by
  obtain ⟨i,l,D,E⟩:=H.duplicate (by decide)
  have L:=equal_prefix (b:=a+2-K) (by decide) H M D E (by omega)
    (fun t S T=>bound t (by omega) T)
  rw [show a+2-K+1=a+1-K+2 by omega] at L
  have Q:=no_second H.lip H.free M i
  have G:=L.nextGraph_prefix H.lip Q
  rw [show 2*(a+2)+c=2*(a+1)+c+2 by omega] at H
  have T:=(Torus.Chain.Canopy.Last.Three.Digit.prefix_bound (H.compress i Q) G).2
  rwa [show a+c-(a+1-K)=K-1+c by omega] at T

theorem repeated_three {i l:ZMod 3} (H:Feasible 3 (a+2) (2*(a+2)+2) z)
    (M:Active (root 3 z)) (li:l≠i) (E:root 3 z l=root 3 z i) (A:3≤a):
    Match 3 (a+1) (a-2+1) z i l:=by
  exact equal_prefix (by decide) H M li E (by omega)
    (fun t S _=>Torus.Pencil.Fuse.Arbor.ternaryLower (by omega))

theorem width729_repeated {i l:ZMod 3} (H:Feasible 3 6 14 z) (M:Active (root 3 z))
    (li:l≠i) (E:root 3 z l=root 3 z i) (x y:ℕ) (X:x<243) (Y:y<243) :
    (27:ℤ)∣z (put l y)-z (put i x):=
  repeated_three (a:=4) H M li E (by decide) x X y Y

theorem no_first_change {A:ℕ} (L:2324522934≤A) (H:Feasible 3 A (2*A+2) z):
    ¬Active (root 3 z):=by
  obtain ⟨a,E⟩:=Nat.exists_eq_add_of_le (show 2≤A by omega)
  rw [add_comm] at E
  subst A
  intro M
  have :=length_limit (K:=4) H M (by decide) (by omega)
    (fun t S _=>Torus.Pencil.Fuse.Arbor.ternaryLower S)
  norm_num at this
  omega
end Torus.Pencil.Arbor.Depth
