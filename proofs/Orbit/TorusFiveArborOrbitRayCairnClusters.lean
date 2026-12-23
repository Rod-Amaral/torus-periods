import TorusFiveArborOrbitRayCairnMany
namespace Torus.Duplex.Ridge.Cairn
open Halo (blocked)
open Digits Ovals Finset Extension Near Tall Palette Torus.High
variable {a b d m n k p q t j r l R h s K M N:ℕ} [Fact q.Prime]

variable {x y g z e f:ℕ}



theorem clusters (P:0<r) (Q:Mist.floorQ (2*r)≤q) (N:ℕ):
    ∃a b:ℕ,∃S:Finset ℕ,S.card=N ∧
      ∀p∈S,N<p ∧ SeamData q p a b ∧
        blocked q (rate q r) (p+1) (2^(a+1)+N) (q^b) ∧
        (q-1)*(q*(p+1)+N)+(rate q r-2)*(q^b-(p+1))<
          (q-1)*(2^(a+1)+(q+1)*(q^b-(p+1))) ∧
        exactFormula (2*q*p)=p^2*(2^(a+2)*q^(b+2)):=by
  have G:=budget P Q
  have L:=G.big
  have :=Nat.div_le_self q r
  have H:rate q r-2+2=rate q r:=by unfold rate;omega
  have E:=many (e:=rate q r-2) (q:=q) (by rwa [H]) (by rw [H];exact Nat.sub_le _ _) N
  rwa [H] at E

end Torus.Duplex.Ridge.Cairn
