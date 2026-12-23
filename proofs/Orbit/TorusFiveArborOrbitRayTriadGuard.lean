import TorusFiveArborOrbitRayTriadNode
namespace Torus.Duplex.Triad
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node q c r}


def shade : Tone q c r→Option B
  | .calm ..=>some 1
  | .solid ..=>none
  | _=>some 0

def area:Site q c r→Option (Fin c)
  | .inside e _=>some e
  | _=>none

structure Guard (i j k:Node q c r):Prop where
  ne:i≠j
  slot:site i=site j → i.2.2≠j.2.2 → site i=site k
  stem:∀e:Fin c,area (site i)=some e → area (site j)=some e →
    i.2.2≠j.2.2 → area (site k)=some e
  fine:site i=site j → site i=site k →
    (j.2.2-i.2.2)*(value k-value i)=(value j-value i)*(k.2.2-i.2.2)
  mono:i.2.1≠j.2.1 → tone i=tone j → tone i=tone k
  align:∀e:Fin c,∀x y:C,i.2.1≠j.2.1 → i.2.1=k.2.1 →
    tone i=(.focus e x) → tone j=(.focus e y) → ∃z:C,tone k=(.focus e z) ∧
      x.val%2=z.val%2 ∧ (y=0 → x≠3 → z≠3 → x=z)
  spin:i.2.1=j.2.1 → i.2.1≠k.2.1 → shade (tone i)=some 1 → shade (tone j)≠some 0

structure Game (i j k:Node q c r) :Prop extends Guard i j k where
  g₁:Guard j k i
  g₂:Guard k i j
  g₃:Guard j i k
  g₄:Guard i k j
  g₅:Guard k j i

theorem Game.turn (L:Game i j k):Game j k i:=
  ⟨L.g₁,L.g₂,L.toGuard,L.g₅,L.g₃,L.g₄⟩

theorem Game.swap (L:Game i j k):Game j i k:=
  ⟨L.g₃,L.g₄,L.g₅,L.toGuard,L.g₁,L.g₂⟩

theorem Game.stay (L:Game i j k) (s:site i=site j) (d:i.2.2≠j.2.2)
    (U:value i=i.2.2^2) (V:value j=j.2.2^2) (W:value k=k.2.2^2):
    k.2.2=i.2.2 ∨ k.2.2=j.2.2:=by
  apply regular _ _ _ d
  rw [←U,←V,←W]
  exact L.fine s (L.slot s d)

end Torus.Duplex.Triad
